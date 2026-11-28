// Native C++17 9-point Gauss-Hermite quadrature kernels for Program B:
//   1. Smooth Log-Sum-Exp Margin-Aware lookahead: H^{(kappa)} = -kappa * log(mean_z exp(-h_z / kappa))
//      (supports both uncapped H^{(kappa)} and capped Psi(H^{(kappa)}) = min(1, H^{(kappa)} / beta))
//   2. Linearized cubic-deficit Margin-Aware lookahead (LMA-CD-Joint)
//
// Receives exact (nodes, wts) from Python so C++17 and NumPy agree to < 1e-14.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <vector>

extern "C" {

void smooth_ma_quadrature(
    int C,
    int W,
    int Q,
    int n_gh,
    const double* d_zw,   // (C, W)
    const double* s2_zw,  // (C, W)
    const double* v_c,    // (C, Q)
    const double* v_w,    // (W, Q)
    const double* nodes,  // (n_gh,)
    const double* wts,    // (n_gh,)
    double beta,
    double kappa,
    int use_cap,
    double* out_expected  // (Q,)
) {
    const double inv_beta = 1.0 / std::max(1e-12, beta);
    const double inv_kappa = 1.0 / std::max(1e-9, kappa);
    const double inv_C = 1.0 / std::max(1, C);
    const double cap_hi = (use_cap != 0) ? beta : (1e6 * beta);
    const double neg_inf_val = -1e6 * beta;

    std::vector<double> hz_buf(static_cast<size_t>(std::max(1, C)));

    for (int q = 0; q < Q; ++q) {
        double acc = 0.0;
        for (int k = 0; k < n_gh; ++k) {
            const double xi = nodes[k];
            double h_min = std::numeric_limits<double>::infinity();
            for (int z = 0; z < C; ++z) {
                const double vc = v_c[z * Q + q];
                const double* d_row = d_zw + z * W;
                const double* s2_row = s2_zw + z * W;
                double max_h = -std::numeric_limits<double>::infinity();
                for (int w = 0; w < W; ++w) {
                    const double q_g = vc - v_w[w * Q + q];
                    const double s2_post = s2_row[w] - q_g * q_g;
                    const double num = d_row[w] - xi * q_g;
                    double h;
                    if (s2_post <= 1e-18) {
                        h = (num >= -1e-12) ? cap_hi : neg_inf_val;
                    } else {
                        h = num / std::sqrt(s2_post);
                    }
                    if (h > max_h) max_h = h;
                }
                hz_buf[static_cast<size_t>(z)] = max_h;
                if (max_h < h_min) h_min = max_h;
            }
            double sum_exp = 0.0;
            for (int z = 0; z < C; ++z) {
                const double diff = (hz_buf[static_cast<size_t>(z)] - h_min) * inv_kappa;
                if (diff < 700.0) {
                    sum_exp += std::exp(-diff);
                }
            }
            const double h_smooth = h_min - kappa * std::log(std::max(1e-300, inv_C * sum_exp));
            if (use_cap != 0) {
                double psi = h_smooth * inv_beta;
                if (psi > 1.0) psi = 1.0;
                acc += wts[k] * psi;
            } else {
                acc += wts[k] * h_smooth;
            }
        }
        out_expected[q] = acc;
    }
}

void lma_quadrature_v18(
    int C,
    int W,
    int Q,
    int n_gh,
    const double* w_chall,  // (C,)
    const double* d_zw,     // (C, W)
    const double* s2_zw,    // (C, W)
    const double* v_c,      // (C, Q)
    const double* v_w,      // (W, Q)
    const double* nodes,    // (n_gh,)
    const double* wts,      // (n_gh,)
    double beta,
    double* out_expected    // (Q,)
) {
    const double neg_inf_val = -1e6 * beta;
    const double pos_cap_val = 1e6 * beta;
    for (int q = 0; q < Q; ++q) {
        double acc = 0.0;
        for (int k = 0; k < n_gh; ++k) {
            const double xi = nodes[k];
            double weighted_h = 0.0;
            for (int z = 0; z < C; ++z) {
                const double wz = w_chall[z];
                if (wz <= 0.0) continue;
                const double vc = v_c[z * Q + q];
                const double* d_row = d_zw + z * W;
                const double* s2_row = s2_zw + z * W;
                double max_h = -std::numeric_limits<double>::infinity();
                for (int w = 0; w < W; ++w) {
                    const double q_g = vc - v_w[w * Q + q];
                    const double s2_post = s2_row[w] - q_g * q_g;
                    const double num = d_row[w] - xi * q_g;
                    double h;
                    if (s2_post <= 1e-18) {
                        h = (num >= -1e-12) ? pos_cap_val : neg_inf_val;
                    } else {
                        h = num / std::sqrt(s2_post);
                    }
                    if (h > max_h) max_h = h;
                }
                weighted_h += wz * max_h;
            }
            acc += wts[k] * weighted_h;
        }
        out_expected[q] = acc;
    }
}

}  // extern "C"
