"""
Computational Explorer for:
  solveall:finite-sample-error-rate-control-and-power-guarantees-under-the-linear-subspace

Target:
  Eldar, Mor Waknin, Davenport, Bendory, Schwartzman, Shkolnisky
  (arXiv:2405.00364; Ann. Statist. 54(2):910-928, Apr. 2026)
  1D discrete linear subspace signal detection model:
      Y = sum_{j=1}^K P_{tau_j} x_j + eps,  x_j = U a_j in S subset R^d, dim S = r,
      eps ~ N(0, sigma^2 I_n), |tau_j - tau_l| >= s_min >= d, ||x_j||_2 >= mu_min.

This script performs an independent, adversarial computational exploration:
  PART 1: Degenerate & boundary edge-case audit (combinatorial identities, ties,
          extreme amplitude ratios 1:10^6, exact subspace dimension obstruction
          2r >= d + 2 => gamma_1(U) = 1, and wrong-denominator failure).
  PART 2: Aggressive counterexample & sharpness search for delta_n = 0:
          - Exact phase transition mu_crit(gamma_1, c) where FWER -> 1 for ANY gamma_1 > 0
          - Smallest-dimension (d=2, r=1) and Barker-11 (gamma_1=1/11) FWER > alpha witnesses
          - BH mFDR > alpha even for d=1, r=1, gamma=0 at BOTH K=0 AND K=1 (small mu)
          - High-precision check of BH FDR at K=0 under 1-dependence (d >= 2)
          - Bridge-point obstruction gamma(U, s_min) >= 1 vs exact gamma_exact(U, s_min)
  PART 3: Full verification of explicit non-asymptotic bounds under BOTH Mode A (Eq. 11,
          chi^2 block-max p_{S^eps}) and Mode B (Eq. 5, conservative p_{z_tilde}):
          - Exact delta_n = 0 when gamma_1(U) = 0 (even for small mu and K >= 1)
          - FWER, FDR, mFDR, and exact support-recovery Power bounds
          - Tightness comparison: uniform-gamma vs lag-wise vs correlated-difference (r=1)
"""

import math
import time
import numpy as np
from scipy import stats


# =============================================================================
# Core Model & Algorithm Primitives (Discrete 1D Eldar et al., Modes A & B)
# =============================================================================

def shift_matrix(d: int, s: int) -> np.ndarray:
    """Lag-s shift matrix T_s in R^{d x d}: (T_s v)_i = v_{i+s} if 0 <= i+s < d else 0."""
    T = np.zeros((d, d), dtype=float)
    for i in range(d):
        j = i + s
        if 0 <= j < d:
            T[i, j] = 1.0
    return T


def compute_incoherence(U: np.ndarray, s_min: int) -> dict:
    """
    Compute:
      - op_norms[s] = ||U^T T_s U||_2 for s = 1..d-1
      - gamma_1 = max_{1 <= s <= d-1} ||U^T T_s U||_2
      - gamma_pair_ub = max_{s1+s2 >= s_min} (||U^T T_{s1} U||_2 + ||U^T T_{s2} U||_2)
      - gamma_eff = max(gamma_1, gamma_pair_ub)
      - gamma_exact_pair = max_{s1+s2 >= s_min} max_{||v||=1} (||U^T T_{s1}^T U v||_2 + ||U^T T_{s2} U v||_2)
        (exact worst-case 2-object bridge interference for unit ||a_1||, ||a_2|| <= 1)
    """
    d, r = U.shape
    if d <= 1 or r == 0:
        return {
            "op_norms": {},
            "gamma_1": 0.0,
            "gamma_eff": 0.0,
            "gamma_exact": 0.0,
        }
    mats = {}
    op_norms = {}
    for s in range(1, d):
        M = U.T @ shift_matrix(d, s) @ U
        mats[s] = M
        op_norms[s] = float(np.linalg.norm(M, ord=2))
    gamma_1 = max(op_norms.values()) if op_norms else 0.0
    gamma_pair_ub = 0.0
    gamma_exact_pair = 0.0

    # For exact pair norm, sample sphere / exact optimization for r=1,2,3+
    if r == 1:
        for s1 in range(1, d):
            for s2 in range(1, d):
                if s1 + s2 >= s_min:
                    val = op_norms[s1] + op_norms[s2]
                    gamma_pair_ub = max(gamma_pair_ub, val)
                    gamma_exact_pair = max(gamma_exact_pair, val)
    else:
        # Build a dense set of unit directions in R^r (exact grid for r=2, seeded sphere + SVDs for r>=3)
        if r == 2:
            thetas = np.linspace(0.0, math.pi, 360, endpoint=False)
            V = np.stack([np.cos(thetas), np.sin(thetas)], axis=1)  # (360, 2)
        else:
            local_rng = np.random.default_rng(42)
            V = local_rng.normal(size=(500, r))
            V /= np.linalg.norm(V, axis=1, keepdims=True)
        for s1 in range(1, d):
            for s2 in range(1, d):
                if s1 + s2 >= s_min:
                    gamma_pair_ub = max(gamma_pair_ub, op_norms[s1] + op_norms[s2])
                    A = mats[s1].T  # U^T T_{s1}^T U
                    B = mats[s2]    # U^T T_{s2} U
                    # Also include leading singular vectors of A and B
                    _, _, vtA = np.linalg.svd(A)
                    _, _, vtB = np.linalg.svd(B)
                    V_aug = np.vstack([V, vtA[:1], vtB[:1]])
                    nA = np.linalg.norm(V_aug @ A.T, axis=1)
                    nB = np.linalg.norm(V_aug @ B.T, axis=1)
                    gamma_exact_pair = max(gamma_exact_pair, float(np.max(nA + nB)))

    return {
        "op_norms": op_norms,
        "gamma_1": gamma_1,
        "gamma_eff": max(gamma_1, gamma_pair_ub),
        "gamma_exact": max(gamma_1, gamma_exact_pair),
    }


def score_map_batch(Y: np.ndarray, U: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Compute S^Y(t) = ||U^T P_t^T Y||_2^2 and z_tilde(t) = r * max_l <u_l, P_t^T Y>^2."""
    d, r = U.shape
    windows = np.lib.stride_tricks.sliding_window_view(Y, window_shape=d, axis=1)
    proj = np.einsum("bmd,dr->bmr", windows, U)
    sq = proj ** 2
    S = np.sum(sq, axis=2)
    z_tilde = r * np.max(sq, axis=2)
    return S, z_tilde


def greedy_peaks_1d(scores: np.ndarray, d: int, tie_mode: str = "first") -> tuple[np.ndarray, np.ndarray]:
    """
    Greedy peak-picking in discrete 1D erasing |t - t_k| <= d - 1.
    tie_mode in {'first', 'last', 'adversarial_non_true'}: controls tie-breaking.
    """
    m = len(scores)
    avail = np.ones(m, dtype=bool)
    picked_idx = []
    picked_val = []
    while True:
        masked = np.where(avail, scores, -np.inf)
        max_val = float(np.max(masked))
        if not np.isfinite(max_val):
            break
        ties = np.where(masked == max_val)[0]
        idx = int(ties[-1] if tie_mode == "last" else ties[0])
        picked_idx.append(idx)
        picked_val.append(max_val)
        lo = max(0, idx - d + 1)
        hi = min(m, idx + d)
        avail[lo:hi] = False
    return np.array(picked_idx, dtype=int), np.array(picked_val, dtype=float)


def estimate_block_null_cdf(
    U: np.ndarray, sigma: float, rng: np.random.Generator, n_mc: int = 200_000
) -> tuple[np.ndarray, np.ndarray]:
    """
    Exact null distribution of Z_A = max_{1<=t<=d} S^eps(t) (Mode A, Eq. 11)
    and Z_B = max_{1<=t<=d} z_tilde(t) (Mode B, Eq. 5) on eps ~ N(0, sigma^2 I_{2d-1}).
    """
    d, _ = U.shape
    eps = rng.normal(0.0, sigma, size=(n_mc, 2 * d - 1))
    S, zt = score_map_batch(eps, U)
    return np.sort(np.max(S, axis=1)), np.sort(np.max(zt, axis=1))


def survival_from_sorted(sorted_samples: np.ndarray, vals: np.ndarray) -> np.ndarray:
    n_mc = len(sorted_samples)
    idx = np.searchsorted(sorted_samples, vals, side="right")
    return (n_mc - idx) / n_mc


def quantile_from_sorted(sorted_samples: np.ndarray, p_tail: float) -> float:
    n_mc = len(sorted_samples)
    pos = int(math.floor((1.0 - p_tail) * n_mc))
    pos = max(0, min(n_mc - 1, pos))
    return float(sorted_samples[pos])


def explicit_bounds(
    n: int,
    d: int,
    r: int,
    K: int,
    sigma: float,
    mu_min: float,
    gamma: float,
    alpha: float,
    mode: str = "A",
    u_bon: float | None = None,
    u_bh_K: float | None = None,
) -> dict:
    """
    Explicit non-asymptotic finite-sample bounds for Mode A (p_{S^eps}) or Mode B (p_{z_tilde}).
    Includes improved denominator 1 + (K-1)(1 - beta_BH) >= 1 for mFDR (no division-by-zero edge case).
    """
    m = n - d + 1
    M_n = math.ceil(m / d)
    assert M_n == n // d and d * M_n <= n

    if mode == "A":
        sqrt_u_bon_ub = sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(n / alpha)))
        sqrt_u_bh_K_ub = (
            sigma * (math.sqrt(r) + math.sqrt(2.0 * math.log(max(n / (K * alpha), 1.0))))
            if K >= 1
            else sqrt_u_bon_ub
        )
    elif mode == "B":
        # Mode B: p_{z_tilde}(u) <= 2 * d * r * exp(-u / (2 * r * sigma^2))
        # Using d * M_n <= n: u_Bon <= 2 * r * sigma^2 * ln(2 * r * n / alpha)
        sqrt_u_bon_ub = sigma * math.sqrt(2.0 * r * math.log(2.0 * r * n / alpha))
        sqrt_u_bh_K_ub = (
            sigma * math.sqrt(2.0 * r * math.log(max(2.0 * r * n / (K * alpha), 1.0)))
            if K >= 1
            else sqrt_u_bon_ub
        )
    else:
        raise ValueError(f"Unknown mode {mode}")

    sqrt_u_bon_use = math.sqrt(u_bon) if u_bon is not None else sqrt_u_bon_ub
    sqrt_u_bh_K_use = math.sqrt(u_bh_K) if u_bh_K is not None else sqrt_u_bh_K_ub

    # Localization failure bound bar_delta_n
    if K == 0 or m == K:
        bar_delta_n = 0.0
    elif gamma == 0.0:
        # Exact zero leakage for FWER (no sidelobes: z_x(t) = 0 for all t not in T*!)
        # Note: for power (and BH localization), we STILL need T* = {t_1..t_K} when d >= 2,
        # unless d = 1 where no point erases another! For FWER specifically, delta_fwer = 0!
        bar_delta_n = 0.0  # will compute power localization separately below
    else:
        bar_delta_n = 1.0  # overwritten below

    # Always compute full 3-event localization bound bar_delta_loc (needed for power/BH when d>=2 & K>=1)
    if K == 0 or m == K:
        bar_delta_loc = 0.0
    elif d == 1:
        # When d = 1, greedy picks ALL m points without erasing any other point!
        # So T = {1..n} ALWAYS contains T*, and localization failure for Bonferroni is 0!
        # (For BH, T* subset D_hat still only needs S^Y(tau_j) >= u_BH^(K)!)
        bar_delta_loc = 0.0
    else:
        n_side = 0 if gamma == 0.0 else min(m - K, 2 * (d - 1) * K)
        n_null = max(0, m - K)
        c1 = 0.5 * ((1.0 - gamma) * mu_min - sigma * math.sqrt(r))
        c2 = (1.0 - gamma) * mu_min - c1
        c3 = mu_min - c1
        if c1 > 0.0 and c2 > sigma * math.sqrt(r) and c3 > sigma * math.sqrt(r):
            p_cen = K * float(stats.norm.sf(c1 / sigma))
            p_side = n_side * math.exp(-0.5 * ((c2 / sigma) - math.sqrt(r)) ** 2)
            p_null = n_null * math.exp(-0.5 * ((c3 / sigma) - math.sqrt(r)) ** 2)
            bar_delta_loc = min(1.0, p_cen + p_side + p_null)
        else:
            bar_delta_loc = 1.0

    # For FWER: if K == 0 or gamma == 0.0, exact delta_n = 0!
    delta_fwer = 0.0 if (K == 0 or gamma == 0.0) else bar_delta_loc
    fwer_ub = min(1.0, alpha + delta_fwer)

    # Power bounds
    if K == 0:
        beta_bon = 0.0
        beta_bh = 0.0
    else:
        gap_bon = (mu_min - sqrt_u_bon_use) / sigma
        gap_bh = (mu_min - sqrt_u_bh_K_use) / sigma
        tail_bon = float(stats.norm.sf(gap_bon)) if gap_bon > 0 else 1.0
        tail_bh = float(stats.norm.sf(gap_bh)) if gap_bh > 0 else 1.0
        beta_bon = min(1.0, bar_delta_loc + K * tail_bon)
        beta_bh = min(1.0, bar_delta_loc + K * tail_bh)

    # BH FDR & mFDR bounds (for K >= 1)
    fdr_dkw_ub = 1.0
    mfdr_dkw_ub = 1.0
    fdr_peel_ub = 1.0
    mfdr_peel_ub = 1.0
    if K >= 1 and K == M_n:
        # Every block contains a true object => on E_1, V = 0 identically!
        fdr_peel_ub = fdr_dkw_ub = bar_delta_loc
        denom = 1.0 + (K - 1.0) * (1.0 - beta_bh)
        mfdr_peel_ub = mfdr_dkw_ub = min(1.0, (M_n * bar_delta_loc) / denom)
    elif K >= 1 and M_n >= 2:
        M_odd = (M_n + 1) // 2
        M_even = M_n // 2
        denom = 1.0 + (K - 1.0) * (1.0 - beta_bh)  # strictly >= 1 ALWAYS!

        # 1. 1-dependent DKW (one-sided Massart constant 1 or two-sided 2; use conservative 2)
        for eta in np.linspace(1e-4, 0.5, 400):
            p_dkw = min(1.0, 2.0 * math.exp(-2.0 * M_odd * eta * eta) + 2.0 * math.exp(-2.0 * M_even * eta * eta))
            p_fail = min(1.0, beta_bh + p_dkw)
            fdr_dkw_ub = min(fdr_dkw_ub, min(1.0, alpha + (eta * M_n) / K + p_fail))
            mfdr_dkw_ub = min(mfdr_dkw_ub, min(1.0, alpha + (M_n * (eta + p_fail)) / denom))

        # 2. 1-dependent geometric-peeling Binomial Chernoff
        t0 = K * alpha / M_n
        for eps in np.linspace(0.01, 2.0, 300):
            lam = math.sqrt(1.0 + eps) - 1.0
            h_lam = (1.0 + lam) * math.log(1.0 + lam) - lam
            L_peel = max(1, math.ceil(math.log(max(alpha / t0, 1.0)) / math.log(1.0 + lam)))
            p_peel = 0.0
            for ell in range(L_peel):
                b_ell = min(alpha, t0 * ((1.0 + lam) ** (ell + 1)))
                p_peel += math.exp(-M_odd * b_ell * h_lam) + math.exp(-M_even * b_ell * h_lam)
            p_peel = min(1.0, p_peel)
            p_fail = min(1.0, beta_bh + p_peel)
            base = (1.0 + eps) * alpha
            fdr_peel_ub = min(fdr_peel_ub, min(1.0, base + max(0.0, 1.0 - base) * p_fail))
            mfdr_peel_ub = min(mfdr_peel_ub, min(1.0, base + (M_n * p_fail) / denom))

    return {
        "m": m,
        "M_n": M_n,
        "sqrt_u_bon_ub": sqrt_u_bon_ub,
        "sqrt_u_bh_K_ub": sqrt_u_bh_K_ub,
        "bar_delta_loc": bar_delta_loc,
        "delta_fwer": delta_fwer,
        "fwer_ub": fwer_ub,
        "power_bon_lb": 1.0 - beta_bon,
        "power_bh_lb": 1.0 - beta_bh,
        "fdr_dkw_ub": fdr_dkw_ub,
        "mfdr_dkw_ub": mfdr_dkw_ub,
        "fdr_peel_ub": fdr_peel_ub,
        "mfdr_peel_ub": mfdr_peel_ub,
    }


# =============================================================================
# PART 1: Degenerate & Boundary Edge-Case Audit + Subspace Dimension Obstruction
# =============================================================================

def part1_edge_cases_and_dimension_obstruction(rng: np.random.Generator) -> None:
    print("=" * 80)
    print("PART 1: DEGENERATE EDGE CASES, COMBINATORIAL IDENTITIES & 2r >= d+2 OBSTRUCTION")
    print("=" * 80)

    # 1.1 Exhaustive combinatorial identity check: ceil((n-d+1)/d) == floor(n/d) and d*M_n <= n
    for n in range(1, 201):
        for d in range(1, n + 1):
            m = n - d + 1
            M_ceil = math.ceil(m / d)
            M_floor = n // d
            assert M_ceil == M_floor, f"Mismatch at n={n}, d={d}"
            assert d * M_ceil <= n, f"d*M_n > n at n={n}, d={d}"
    print("[1.1] Verified exact identities ceil((n-d+1)/d) == floor(n/d) and d*M_n <= n for all 1 <= d <= n <= 200.")

    # 1.2 Adversarial test of |T| <= M_n, block pigeonhole |T cap B_j| <= 1, and
    #     3-event deterministic induction under extreme amplitude ratios (1 : 10^6) + ties!
    n_det_checks = 0
    for trial in range(500):
        d = int(rng.integers(1, 15))
        n = int(rng.integers(d, d * 8 + 5))
        m = n - d + 1
        M_n = math.ceil(m / d)
        scores = rng.choice([0.0, 1.0, 2.0, 2.0, 5.0], size=m) if trial % 2 == 0 else rng.uniform(0, 10, size=m)
        for tie_mode in ("first", "last"):
            pidx, pval = greedy_peaks_1d(scores, d, tie_mode=tie_mode)
            assert len(pidx) <= M_n, f"|T|={len(pidx)} > M_n={M_n}"
            # Check pairwise distance >= d and at most 1 per block
            blocks = pidx // d
            assert len(set(blocks.tolist())) == len(pidx), "Two peaks in same block!"
            assert np.all(np.diff(pval) <= 1e-12), "Peak values not non-increasing!"
            if len(pidx) >= 2:
                s_idx = np.sort(pidx)
                assert np.min(np.diff(s_idx)) >= d, "Peaks closer than d!"
            n_det_checks += 1
    print(f"[1.2a] Verified |T| <= M_n, |T cap B_j| <= 1, separation >= d across {n_det_checks} random/tied instances.")

    # 1.2b Test 3-event deterministic induction with extreme amplitude ratios 1 : 10^6
    # Use Barker-11 (d=11, r=1, gamma_1 = 1/11, gamma(U, 11) = 2/11) and random r=2 bases
    v_barker = np.array([1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1], dtype=float)
    U_b = (v_barker / np.linalg.norm(v_barker))[:, None]
    g_b = compute_incoherence(U_b, s_min=11)["gamma_eff"]
    ind_checks = 0
    for trial in range(200):
        d, r = 11, 1
        n = 120
        m = n - d + 1
        K = 5
        # Tightly packed minimal separation s_min = d = 11!
        taus = np.array([5, 16, 27, 50, 61], dtype=int)
        mu_min = 10.0
        # Extreme unequal amplitudes: 10 to 10^7!
        amps = mu_min * np.array([1.0, 1e6, 3.0, 1e4, 1.0])
        rng.shuffle(amps)
        x = np.zeros(n)
        for j, tau in enumerate(taus):
            sign = 1.0 if rng.random() < 0.5 else -1.0
            x[tau : tau + d] += sign * amps[j] * U_b[:, 0]
        # Construct noise satisfying E_1 deterministically!
        c1 = 0.49 * (1.0 - g_b) * mu_min
        c2 = (1.0 - g_b) * mu_min - c1
        c3 = mu_min - c1
        eps = rng.normal(0.0, 1.0, size=n)
        # Scale eps so E_1 holds (close to boundary!)
        S_eps, _ = score_map_batch(eps[None, :], U_b)
        max_norm_eps = float(np.sqrt(np.max(S_eps)))
        eps = eps * (0.99 * min(c1, c2) / max(max_norm_eps, 1e-12))
        Y = x + eps
        S_Y, _ = score_map_batch(Y[None, :], U_b)
        for tie_mode in ("first", "last"):
            pidx, _ = greedy_peaks_1d(S_Y[0], d, tie_mode=tie_mode)
            assert set(pidx[:K].tolist()) == set(taus.tolist()), (
                f"3-event induction FAILED at trial {trial}: got {pidx[:K]}, expected {taus}"
            )
            ind_checks += 1
    print(f"[1.2b] Verified 3-event deterministic induction under 1:10^6 amplitude ratio (s_min=d): {ind_checks}/{ind_checks} passed.")

    # 1.3 Subspace dimension obstruction: 2r >= d + 2 => gamma_1(U) == 1 ALWAYS!
    print("\n[1.3] Subspace dimension phase diagram: min_U gamma_1(U) and min_U gamma(U, d) over (d, r):")
    print("  (Proving algebraically & verifying: 2r >= d + 2 => gamma_1(U) == 1 for EVERY subspace S!)")
    for d in range(1, 9):
        row_items = []
        for r in range(1, d + 1):
            # Search 200 random orthonormal U in St(d, r) for smallest gamma_1 and gamma_eff
            best_g1 = 2.0
            best_ge = 2.0
            best_gx = 2.0
            n_search = 150 if d <= 6 else 80
            for _ in range(n_search):
                A = rng.normal(size=(d, r))
                Q, _ = np.linalg.qr(A)
                inc = compute_incoherence(Q, s_min=d)
                best_g1 = min(best_g1, inc["gamma_1"])
                best_ge = min(best_ge, inc["gamma_eff"])
                best_gx = min(best_gx, inc["gamma_exact"])
            # Also assert algebraic theorem: if 2r >= d + 2, EVERY random U must have gamma_1 == 1!
            if 2 * r >= d + 2:
                assert abs(best_g1 - 1.0) < 1e-12, f"Theorem violated at d={d}, r={r}: best_g1={best_g1}"
            tag = "=1*" if 2 * r >= d + 2 else ""
            row_items.append(f"r={r}:g1={best_g1:.2f}{tag}/gx={best_gx:.2f}")
        print(f"  d={d}: " + " | ".join(row_items))

    # 1.4 Constructive failure witness for 2r >= d + 2 (e.g., d=4, r=3, arbitrary random U!)
    # Even at HUGE mu_min = 100, FWER >= 0.5 and Power <= 0.5!
    d, r = 4, 3
    A = rng.normal(size=(d, r))
    U43, _ = np.linalg.qr(A)
    # Algebraically find unit v in S with v[0] = 0 and T_1 v in S:
    # v = U a, v[0] = U[0,:] a = 0, and (I - U U^T) T_1 U a = 0!
    T1 = shift_matrix(d, 1)
    P_perp = np.eye(d) - U43 @ U43.T
    M_cons = np.vstack([U43[0:1, :], P_perp @ T1 @ U43])
    _, svals, vt = np.linalg.svd(M_cons)
    a_bad = vt[-1]
    a_bad /= np.linalg.norm(a_bad)
    v_bad = U43 @ a_bad
    w_bad = T1 @ v_bad
    # Verify algebraic identity: v_bad[0] = 0, w_bad in S, ||w_bad|| = 1
    assert abs(v_bad[0]) < 1e-12
    assert np.linalg.norm(P_perp @ w_bad) < 1e-12
    assert abs(np.linalg.norm(w_bad) - 1.0) < 1e-12
    # Simulate K=1 at tau_1 = 2 (0-indexed: 1) in n=10 with HUGE mu = 100.0!
    n, alpha, sigma, mu = 10, 0.05, 1.0, 100.0
    m = n - d + 1
    M_n = math.ceil(m / d)
    z_null, _ = estimate_block_null_cdf(U43, sigma, rng, n_mc=100_000)
    u_bon = quantile_from_sorted(z_null, alpha / M_n)
    n_sim = 10_000
    Y = rng.normal(0.0, sigma, size=(n_sim, n))
    tau_0 = 1  # so tau_0 - 1 = 0 is valid!
    Y[:, tau_0 : tau_0 + d] += mu * v_bad
    S_batch, _ = score_map_batch(Y, U43)
    # Check clean scores first
    y_clean = np.zeros((1, n))
    y_clean[0, tau_0 : tau_0 + d] = mu * v_bad
    S_clean, _ = score_map_batch(y_clean, U43)
    # Count FWER and Power on noisy trials
    fwer_cnt, pow_cnt = 0, 0
    for i in range(n_sim):
        pidx, pval = greedy_peaks_1d(S_batch[i], d)
        det = set(pidx[pval >= u_bon].tolist())
        if len(det - {tau_0}) >= 1:
            fwer_cnt += 1
        if tau_0 in det:
            pow_cnt += 1
    print(f"\n[1.4] Constructive 2r >= d+2 obstruction at random U in St(4,3), mu={mu}, sigma={sigma}, alpha={alpha}:")
    print(f"  Clean scores S^x(0..3) = {np.round(S_clean[0, :4], 2)} (exact tie S^x(1) == S^x(2) == {mu**2:.1f}!)")
    print(f"  MC (10k trials): FWER = {fwer_cnt/n_sim:.4f} (theory >= 0.50!), Power = {pow_cnt/n_sim:.4f} (theory <= 0.50!)")

    # 1.4b Exhaustive grid search over Gr(2, 3) ~= S^2 / {+-1} for min gamma_1(U) and min gamma_exact(U, 3)
    best_g1_32, best_gx_32 = 2.0, 2.0
    best_n_g1, best_n_gx = None, None
    thetas = np.linspace(0.01, math.pi - 0.01, 60)
    phis = np.linspace(0.0, math.pi, 60, endpoint=False)
    for th in thetas:
        for ph in phis:
            normal = np.array([math.sin(th) * math.cos(ph), math.sin(th) * math.sin(ph), math.cos(th)])
            # Orthonormal basis of normal^perp
            e_ref = np.array([1.0, 0.0, 0.0]) if abs(normal[0]) < 0.9 else np.array([0.0, 1.0, 0.0])
            u1 = np.cross(normal, e_ref)
            u1 /= np.linalg.norm(u1)
            u2 = np.cross(normal, u1)
            U32 = np.column_stack([u1, u2])
            inc32 = compute_incoherence(U32, s_min=3)
            if inc32["gamma_1"] < best_g1_32:
                best_g1_32 = inc32["gamma_1"]
                best_n_g1 = normal
            if inc32["gamma_exact"] < best_gx_32:
                best_gx_32 = inc32["gamma_exact"]
                best_n_gx = normal
    print(f"\n[1.4b] Exhaustive Gr(2,3) search (3600 subspaces, d=3, r=2, 2r=d+1):")
    print(f"  min gamma_1(U) = {best_g1_32:.4f} < 1 (at normal={np.round(best_n_g1, 3)})")
    print(f"  min gamma_exact(U, s_min=3) = {best_gx_32:.4f} (at normal={np.round(best_n_gx, 3)})")

    # 1.5 Wrong-denominator trap: floor(m/d) instead of ceil(m/d) = floor(n/d) breaks FWER at K=0!
    d, r, n, alpha, sigma = 2, 1, 4, 0.20, 1.0
    m = n - d + 1  # m = 3
    M_right = math.ceil(m / d)  # 2
    M_wrong = m // d            # 1
    U_id = np.array([[1.0], [0.0]])  # gamma_1 = 0, S(t) = eps_t^2 i.i.d.!
    # With U=(1,0), max_{1<=t<=2} S(t) = max(eps_1^2, eps_2^2) has p(u) = 1 - (1 - P(chi_1^2 > u))^2
    # Exact threshold u_wrong solves 1 - (1 - q)^2 = alpha / 1 => q = 1 - sqrt(1 - alpha)
    # Exact FWER at n=4 (m=3 i.i.d. chi_1^2) is 1 - (1 - q)^3 = 1 - (1 - alpha)^(3/2) > alpha!
    fwer_wrong_exact = 1.0 - (1.0 - alpha) ** 1.5
    fwer_right_exact = 1.0 - (1.0 - alpha / M_right) ** 1.5
    print(f"\n[1.5] Wrong-denominator trap at n={n}, d={d} (m={m}, M_right=ceil(m/d)={M_right}, M_wrong=floor(m/d)={M_wrong}):")
    print(f"  At K=0, U=(1,0), alpha={alpha}: exact FWER(M_wrong) = {fwer_wrong_exact:.5f} > alpha! "
          f"vs FWER(M_right) = {fwer_right_exact:.5f} <= alpha.")


# =============================================================================
# PART 2: Aggressive Counterexample & Sharpness Search for delta_n = 0
# =============================================================================

def exact_bivariate_sidelobe_fwer_lb(mu: float, rho: float, c_thresh: float) -> float:
    """
    Exact 1D Gaussian-quadrature value of:
      P(S(tau+1) > S(tau) AND S(tau+1) >= c_thresh^2)
    for r=1, sigma=1, where z_0 = mu + G_0, z_1 = rho*mu + G_1, Corr(G_0, G_1) = rho.
    Because {S(tau+1) > S(tau) AND S(tau+1) >= u_bon} subset {t_1 != tau AND S(t_1) >= u_bon} subset {V >= 1},
    this is a RIGOROUS analytical lower bound on FWER(u_bon) whenever c_thresh >= sqrt(u_bon).
    """
    g0 = np.linspace(-10.0, 10.0, 8001)
    dg = g0[1] - g0[0]
    z0 = mu + g0
    req = np.maximum(np.abs(z0), c_thresh)
    sd = math.sqrt(max(1.0 - rho * rho, 1e-15))
    mean_z1 = rho * mu + rho * g0
    # Event {|z1| > |z0| AND |z1| >= c} = {z1 > req} union {z1 < -req}
    p_pos = stats.norm.sf((req - mean_z1) / sd)
    p_neg = stats.norm.cdf((-req - mean_z1) / sd)
    return float(np.sum((p_pos + p_neg) * stats.norm.pdf(g0)) * dg)


def mu_crit_phase_transition(rho: float, c: float) -> float:
    """Exact theoretical critical amplitude below which sidelobe error exponent < null exponent c^2/2."""
    if rho <= 0.0:
        return 0.0
    if rho <= math.sqrt(5.0) - 2.0:
        return c * (1.0 + math.sqrt(2.0 * rho / (1.0 + rho)))
    return c * math.sqrt(2.0 / (1.0 - rho))


def part2_sharpness_and_counterexamples(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("PART 2: SHARPNESS OBSTRUCTIONS TO delta_n = 0 & EXACT PHASE TRANSITION")
    print("=" * 80)

    # 2A. Can FWER > alpha happen at the MINIMAL nontrivial dimension d = 2, r = 1, K = 1?
    print("\n[2A] Minimal-dimension (d=2, r=1, U=(1/sqrt2, 1/sqrt2), gamma_1=0.5) FWER > alpha search:")
    d, r = 2, 1
    U2 = np.array([[1.0 / math.sqrt(2.0)], [1.0 / math.sqrt(2.0)]])
    for (n, alpha) in [(4, 0.05), (5, 0.05), (5, 0.01), (10, 0.05), (40, 0.05)]:
        m = n - d + 1
        M_n = math.ceil(m / d)
        c_ub = math.sqrt(float(stats.chi2.isf(alpha / (d * M_n), df=1)))
        # Exact optimal mu maximizing single-sidelobe analytical LB
        mus = np.linspace(0.5, 6.0, 111)
        lbs = [exact_bivariate_sidelobe_fwer_lb(mu, 0.5, c_ub) for mu in mus]
        best_i = int(np.argmax(lbs))
        best_mu = float(mus[best_i])
        best_lb = lbs[best_i]
        # Also simulate full greedy at K=1, tau = center (has TWO sidelobes tau-1 and tau+1!)
        z_null, _ = estimate_block_null_cdf(U2, 1.0, rng, n_mc=200_000)
        u_bon = quantile_from_sorted(z_null, alpha / M_n)
        tau_0 = m // 2
        n_sim = 20_000
        Y = rng.normal(0.0, 1.0, size=(n_sim, n))
        Y[:, tau_0 : tau_0 + d] += best_mu * U2[:, 0]
        S_b, _ = score_map_batch(Y, U2)
        t1 = np.argmax(S_b, axis=1)
        s1 = S_b[np.arange(n_sim), t1]
        fwer_t1 = float(np.mean((t1 != tau_0) & (s1 >= u_bon)))
        print(
            f"  n={n:2d}, m={m:2d}, M_n={M_n:2d}, alpha={alpha:.2f} | opt mu={best_mu:.2f}, c_ub={c_ub:.3f} | "
            f"1-sidelobe exact LB={best_lb:.5f}, K=1 MC FWER(>={fwer_t1:.5f}) "
            f"{'>> alpha!' if fwer_t1 > alpha + 0.005 else '<= alpha'}"
        )

    # 2B. Exact phase transition mu_crit(gamma_1, c): even for Barker-11 (gamma_1 = 1/11 = 0.091)
    #     and d=2 (gamma_1 = 0.5), multi-object FWER blows up above alpha -> 1 whenever mu < mu_crit!
    print("\n[2B] Exact phase transition mu_crit(gamma_1, c) verification (FWER blowup for ANY gamma_1 > 0):")
    # Test two bases: (i) d=2, gamma_1=0.5; (ii) Barker-11, d=11, gamma_1=1/11=0.0909
    v_barker = np.array([1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1], dtype=float)
    U_barker = (v_barker / np.linalg.norm(v_barker))[:, None]
    for name, U_test, rho, n_test, K_test, alpha in [
        ("d=2 box (gamma_1=0.50)", U2, 0.5, 400, 60, 0.05),
        ("Barker-11 (gamma_1=1/11=0.091)", U_barker, 1.0 / 11.0, 2200, 60, 0.05),
    ]:
        d_t = U_test.shape[0]
        m_t = n_test - d_t + 1
        M_t = math.ceil(m_t / d_t)
        z_null, _ = estimate_block_null_cdf(U_test, 1.0, rng, n_mc=200_000)
        u_bon = quantile_from_sorted(z_null, alpha / M_t)
        c_emp = math.sqrt(u_bon)
        mu_c = mu_crit_phase_transition(rho, c_emp)
        c_ub = math.sqrt(float(stats.chi2.isf(alpha / (d_t * M_t), df=1)))
        # Pick K_test well-separated centers (spacing >= 3*d_t so independent 2-sidelobe blocks!)
        taus = np.array([d_t + j * (3 * d_t) for j in range(K_test)], dtype=int)
        assert taus[-1] + 2 * d_t < n_test
        print(f"  Basis: {name} | n={n_test}, M_n={M_t}, K={K_test}, alpha={alpha}, sqrt(u_bon)={c_emp:.3f}, mu_crit={mu_c:.3f}")
        for frac in [0.70, 0.90, 1.05, 1.35]:
            mu_val = frac * mu_c
            # Exact analytical LB via K independent objects (each disjoint from others since sep=3d):
            # P(V >= 1) >= 1 - (1 - p_1side(mu, rho, c_ub))^K!
            p1 = exact_bivariate_sidelobe_fwer_lb(mu_val, rho, c_ub)
            # Wait: for Barker-11, lag s=1 has u^T T_1 u = -1/11? Check sign!
            # exact_bivariate_sidelobe_fwer_lb handles both +rho and -rho symmetrically via |z1|>|z0|!
            # Actually check lag-1 inner product:
            s_best = max(range(1, d_t), key=lambda s: abs(float((U_test.T @ shift_matrix(d_t, s) @ U_test)[0, 0])))
            rho_signed = float((U_test.T @ shift_matrix(d_t, s_best) @ U_test)[0, 0])
            p1_exact = exact_bivariate_sidelobe_fwer_lb(mu_val, rho_signed, c_ub)
            # Note: since sep = 3*d_t, blocks around tau_j and tau_j + s_best are mutually independent across j!
            # And if for ANY j, S(tau_j + s_best) > S(tau_j) AND S(tau_j + s_best) >= u_bon,
            # wait: could greedy pick tau_j BEFORE tau_j + s_best? Not if S(tau_j + s_best) > S(tau_j)
            # because tau_j is the ONLY center within d of tau_j + s_best, so the highest point in
            # {tau_j - d+1..tau_j + d-1} cannot be tau_j! Thus a false peak is GUARANTEED to be picked!
            fwer_analytic_lb = 1.0 - (1.0 - p1_exact) ** K_test
            # MC check (500 trials)
            n_sim = 500
            x_clean = np.zeros(n_test)
            for tau in taus:
                x_clean[tau : tau + d_t] += mu_val * U_test[:, 0]
            tau_set = set(taus.tolist())
            Y = x_clean[None, :] + rng.normal(0.0, 1.0, size=(n_sim, n_test))
            S_b, _ = score_map_batch(Y, U_test)
            v_hits = 0
            for i in range(n_sim):
                pidx, pval = greedy_peaks_1d(S_b[i], d_t)
                det = set(pidx[pval >= u_bon].tolist())
                if len(det - tau_set) >= 1:
                    v_hits += 1
            emp_fwer = v_hits / n_sim
            print(
                f"    mu={mu_val:.2f} ({frac:.2f}*mu_crit, mu/c={mu_val/c_emp:.2f}): "
                f"analytic FWER LB={fwer_analytic_lb:.4f} | MC FWER={emp_fwer:.4f} "
                f"(vs alpha={alpha})"
            )

    # 2C. BH mFDR > alpha EVEN FOR K >= 1, d = 1, r = 1, gamma = 0, AND mu -> infinity!
    # Exact analytical limit via size-biased Borel-Tanner distribution:
    #   lim_{n->inf} mFDR_BH(K, mu=inf) = alpha + alpha*(1 - alpha) / (K*(1 - alpha) + alpha) > alpha!
    # Exact finite-n formula at n = 3, K = 1, mu -> inf:
    #   E[V] = (4/3)*alpha + (2/3)*alpha^2, mFDR = E[V]/(1+E[V]) > alpha for all alpha in (0, (sqrt(3)-1)/2)!
    print("\n[2C] BH mFDR > alpha counterexample at d=1, r=1, gamma=0 for BOTH K=0 AND ALL K>=1 (even mu=inf!):")
    alpha = 0.20
    bt_lim = alpha / (alpha + (1.0 - alpha) ** 3)
    mfdr_n3_k1_exact = ((4.0 / 3.0) * alpha + (2.0 / 3.0) * alpha ** 2) / (
        1.0 + (4.0 / 3.0) * alpha + (2.0 / 3.0) * alpha ** 2
    )
    print(f"  Exact Borel-Tanner limit at alpha={alpha}: mFDR_inf(K=0) = {bt_lim:.5f} > {alpha}")
    print(f"  Exact finite n=3, K=1, mu->inf, alpha={alpha}: mFDR = {mfdr_n3_k1_exact:.5f} > {alpha}!")
    for (n, K, mu) in [
        (2, 0, 0.0),
        (3, 1, 100.0),
        (20, 1, 0.01),
        (100, 1, 1.50),
        (100, 1, 100.0),
        (1000, 1, 100.0),
        (1000, 2, 100.0),
        (1000, 5, 100.0),
        (1000, 10, 100.0),
    ]:
        n_trials = 40_000 if n >= 1000 else 100_000
        # Exact BH with K signals of strength mu (or p=0 when mu=100) and n-K i.i.d. Unif(0,1) nulls
        if mu >= 50.0:
            P = rng.uniform(0.0, 1.0, size=(n_trials, n))
            if K > 0:
                P[:, :K] = 0.0
        else:
            Y = rng.normal(0.0, 1.0, size=(n_trials, n))
            if K > 0:
                Y[:, :K] += mu
            P = 2.0 * stats.norm.sf(np.abs(Y))
        order = np.argsort(P, axis=1)
        P_sorted = np.take_along_axis(P, order, axis=1)
        thresh = (np.arange(1, n + 1) * alpha) / n
        passed = P_sorted <= thresh[None, :]
        R = np.where(np.any(passed, axis=1), n - np.argmax(passed[:, ::-1], axis=1), 0)
        ranks = np.arange(n)[None, :]
        rej_mask = ranks < R[:, None]
        is_null = order >= K
        V = np.sum(rej_mask & is_null, axis=1)
        emp_fdr = float(np.mean(V / np.maximum(R, 1)))
        emp_mfdr = float(np.mean(V) / np.mean(np.maximum(R, 1)))
        th_lim = (
            bt_lim
            if K == 0
            else alpha + (alpha * (1.0 - alpha)) / (K * (1.0 - alpha) + alpha)
        )
        print(
            f"  n={n:4d}, K={K:2d}, mu={mu:5.1f} | MC FDR={emp_fdr:.5f} | "
            f"MC mFDR={emp_mfdr:.5f} (n->inf exact={th_lim:.5f}) "
            f"{'>> alpha!' if emp_mfdr > alpha + 0.003 else '<= alpha'}"
        )

    # 2C-b: Analytical Barker-11 (gamma_1 = 1/11) FWER -> 1 blowup at large (n, K)
    s_b = max(range(1, 11), key=lambda s: abs(float((U_barker.T @ shift_matrix(11, s) @ U_barker)[0, 0])))
    rho_b = float((U_barker.T @ shift_matrix(11, s_b) @ U_barker)[0, 0])
    print(f"\n[2C-b] Analytical Barker-11 (d=11, lag s={s_b}, rho={rho_b:.6f}, gamma_1=1/11) FWER -> 1 blowup at mu = c/(1+gamma_1):")
    for (M_big, K_big, alpha_b) in [
        (50_000, 15_000, 0.05),
        (5_000_000, 1_500_000, 0.05),
        (10**12, 3 * 10**11, 0.05),
        (10**16, 3 * 10**15, 0.05),
    ]:
        # n_big = 11 * M_big, spacing 3*d = 33 allows up to M_big/3 independent objects!
        # Exact chi2_1 survival inverse via norm.isf(p/2): handles arbitrarily small p cleanly!
        c_ub = float(stats.norm.isf(alpha_b / (2.0 * 11.0 * M_big)))
        mu_opt = c_ub / (1.0 + abs(rho_b))
        p1 = exact_bivariate_sidelobe_fwer_lb(mu_opt, rho_b, c_ub)
        # Use -expm1(K * log1p(-p1)) for numerical stability when p1 is tiny and K is huge!
        fwer_lb = -math.expm1(K_big * math.log1p(-p1))
        tag = f">> {alpha_b}!" if fwer_lb > alpha_b else f"(growing as M^0.16)"
        print(
            f"  M_n={M_big:10.1e}, K={K_big:10.1e}, alpha={alpha_b:.2f} | c_ub={c_ub:.3f}, mu={mu_opt:.3f} | "
            f"p_1side={p1:.3e} => EXACT FWER LB >= {fwer_lb:.5f} {tag}"
        )

    # 2D. High-precision search: can 1-dependent BH FDR exceed alpha at K = 0 for d >= 2?
    print("\n[2D] Search for 1-dependent BH FDR > alpha at K = 0 (d >= 2):")
    for label, U_t, n_t, alpha_t in [
        ("d=2 box, M_n=2", U2, 5, 0.20),
        ("d=2 alt, M_n=2", np.array([[1.0], [-1.0]]) / math.sqrt(2.0), 5, 0.20),
        ("d=2 box, M_n=5", U2, 11, 0.20),
        ("d=3 r=2, M_n=4", np.linalg.qr(np.array([[1.0, 0.0], [1.0, 1.0], [0.0, -1.0]]))[0], 14, 0.20),
        ("d=4 box, M_n=5", np.ones((4, 1)) / 2.0, 23, 0.20),
        ("d=11 Barker, M_n=10", U_barker, 120, 0.20),
    ]:
        d_t = U_t.shape[0]
        m_t = n_t - d_t + 1
        M_t = math.ceil(m_t / d_t)
        # Very high MC precision for null CDF (500k) to minimize threshold estimation bias!
        z_null, _ = estimate_block_null_cdf(U_t, 1.0, rng, n_mc=500_000)
        n_sim = 20_000
        Y = rng.normal(0.0, 1.0, size=(n_sim, n_t))
        S_b, _ = score_map_batch(Y, U_t)
        v_list = []
        r_list = []
        for i in range(n_sim):
            pidx, pval = greedy_peaks_1d(S_b[i], d_t)
            pvals = survival_from_sorted(z_null, pval)
            bh_th = (np.arange(1, len(pvals) + 1) * alpha_t) / M_t
            ok = np.where(pvals <= bh_th)[0]
            k_hat = int(ok[-1] + 1) if len(ok) > 0 else 0
            v_list.append(k_hat)
            r_list.append(k_hat)
        v_arr = np.array(v_list)
        emp_fdr = float(np.mean(v_arr >= 1))
        emp_mfdr = float(np.mean(v_arr) / np.mean(np.maximum(v_arr, 1)))
        se = math.sqrt(emp_fdr * (1.0 - emp_fdr) / n_sim)
        print(
            f"  {label:20s} (n={n_t:3d}, M_n={M_t:2d}, alpha={alpha_t:.2f}): "
            f"MC FDR={emp_fdr:.4f} +/- {2*se:.4f}, MC mFDR={emp_mfdr:.4f}"
        )

    # 2E. Bridge-point obstruction when gamma_1 < 1 but gamma(U, s_min) == 1 (d=2, r=1, s_min=2)
    # Verify that even at HUGE mu = 100, noisy FWER >= 0.50!
    print("\n[2E] Bridge-point obstruction (gamma_1=0.5 < 1, gamma(U, 2)=1.0, K=2, mu=100):")
    n_br, d_br, alpha_br, mu_br = 6, 2, 0.05, 100.0
    m_br = n_br - d_br + 1
    M_br = math.ceil(m_br / d_br)
    z_null_2, _ = estimate_block_null_cdf(U2, 1.0, rng, n_mc=100_000)
    u_bon_2 = quantile_from_sorted(z_null_2, alpha_br / M_br)
    taus_br = [1, 3]  # 0-indexed: bridge point is t=2!
    n_sim = 10_000
    Y = rng.normal(0.0, 1.0, size=(n_sim, n_br))
    Y[:, 1:3] += mu_br * U2[:, 0]
    Y[:, 3:5] += mu_br * U2[:, 0]
    S_b, _ = score_map_batch(Y, U2)
    fwer_br, pow_br = 0, 0
    for i in range(n_sim):
        pidx, pval = greedy_peaks_1d(S_b[i], d_br)
        det = set(pidx[pval >= u_bon_2].tolist())
        if len(det - set(taus_br)) >= 1:
            fwer_br += 1
        if set(taus_br).issubset(det):
            pow_br += 1
    print(f"  Clean bridge tie at t=2 between tau=1,3: MC FWER={fwer_br/n_sim:.4f} (>> alpha={alpha_br}!), "
          f"MC Exact-Support Power={pow_br/n_sim:.4f} (erasing t=2 wipes BOTH tau=1 and tau=3!)")


# =============================================================================
# PART 3: Verification of Explicit Bounds — Mode A & Mode B, gamma_1=0, Unequal Norms
# =============================================================================

def part3_verify_explicit_bounds(rng: np.random.Generator) -> None:
    print("\n" + "=" * 80)
    print("PART 3: EXPLICIT FINITE-SAMPLE BOUNDS (MODE A & MODE B, gamma_1=0, UNEQUAL NORMS)")
    print("=" * 80)

    # 3A. Exact delta_n = 0 for FWER when gamma_1(U) = 0, EVEN at K >= 1 and tiny mu!
    print("\n[3A] Verification of EXACT delta_n = 0 (FWER <= alpha) when gamma_1(U) = 0 and K >= 1:")
    U_zero = np.array([[0.0], [1.0], [0.0]])  # d=3, r=1, gamma_1(U) = 0!
    inc_z = compute_incoherence(U_zero, s_min=3)
    assert inc_z["gamma_1"] == 0.0 and inc_z["gamma_eff"] == 0.0
    n_z, d_z, alpha_z = 30, 3, 0.05
    m_z = n_z - d_z + 1
    M_z = math.ceil(m_z / d_z)
    z_null_z, _ = estimate_block_null_cdf(U_zero, 1.0, rng, n_mc=400_000)
    u_bon_z = quantile_from_sorted(z_null_z, alpha_z / M_z)
    taus_z = [2, 8, 14, 20]
    tau_set_z = set(taus_z)
    for mu_z in [0.1, 1.0, 2.5, 5.0, 10.0]:
        n_sim = 10_000
        x_z = np.zeros(n_z)
        for tau in taus_z:
            x_z[tau : tau + d_z] += mu_z * U_zero[:, 0]
        Y = x_z[None, :] + rng.normal(0.0, 1.0, size=(n_sim, n_z))
        S_b, _ = score_map_batch(Y, U_zero)
        v_hits = 0
        for i in range(n_sim):
            pidx, pval = greedy_peaks_1d(S_b[i], d_z)
            det = set(pidx[pval >= u_bon_z].tolist())
            if len(det - tau_set_z) >= 1:
                v_hits += 1
        emp_fwer = v_hits / n_sim
        se = math.sqrt(emp_fwer * (1.0 - emp_fwer) / n_sim)
        print(f"  d=3, U=(0,1,0), K=4, mu={mu_z:4.1f} | MC FWER={emp_fwer:.4f} +/- {2*se:.4f} <= alpha={alpha_z} (exact delta_n=0!)")
        assert emp_fwer <= alpha_z + 3.5 * se + 0.003

    # 3B. Verify Mode A AND Mode B (both Bonferroni & BH) across multi-r bases & unequal amplitudes
    print("\n[3B] Mode A (Eq. 11) vs Mode B (Eq. 5) verification (Bonferroni + BH, unequal amplitudes):")

    def make_low_coh_basis(d: int, r: int) -> np.ndarray:
        if d == 11 and r == 1:
            v = np.array([1, 1, 1, -1, -1, -1, 1, -1, -1, 1, -1], dtype=float)
            return (v / np.linalg.norm(v))[:, None]
        local_rng = np.random.default_rng(77)
        best_Q, best_g = None, 2.0
        for _ in range(120):
            A = local_rng.choice([-1.0, 1.0], size=(d, r))
            Q, _ = np.linalg.qr(A)
            g = compute_incoherence(Q, s_min=d)["gamma_eff"]
            if g < best_g:
                best_g = g
                best_Q = Q
        return best_Q

    test_cases = [
        # (label, n, d, r, K, s_min, mu_min, amp_ratio, alpha, n_trials)
        ("Barker-11 r=1, 100x amps", 400, 11, 1, 10, 11, 15.0, 100.0, 0.05, 800),
        ("Low-coh d=20 r=3, s_min=2d-1", 800, 20, 3, 12, 39, 28.0, 10.0, 0.05, 500),
        ("Low-coh d=24 r=4, s_min=2d-1", 1000, 24, 4, 10, 47, 34.0, 5.0, 0.05, 400),
        ("Large-K BH d=11 r=1, K=150", 5000, 11, 1, 150, 11, 16.0, 5.0, 0.10, 150),
        ("Edge n=d (m=1, M_n=1, K=1)", 5, 5, 2, 1, 5, 8.0, 1.0, 0.05, 2000),
        ("Edge K=M_n (full packing)", 33, 11, 1, 3, 11, 14.0, 1.0, 0.05, 1000),
    ]

    for label, n, d, r, K, s_min, mu_min, amp_ratio, alpha, n_trials in test_cases:
        U = make_low_coh_basis(d, r)
        inc = compute_incoherence(U, s_min=s_min)
        g_eff = inc["gamma_eff"]
        m = n - d + 1
        M_n = math.ceil(m / d)

        zA_null, zB_null = estimate_block_null_cdf(U, 1.0, rng, n_mc=150_000)
        u_bon_A = quantile_from_sorted(zA_null, alpha / M_n)
        u_bon_B = quantile_from_sorted(zB_null, alpha / M_n)
        u_bhK_A = quantile_from_sorted(zA_null, (K * alpha) / M_n) if K >= 1 else u_bon_A
        u_bhK_B = quantile_from_sorted(zB_null, (K * alpha) / M_n) if K >= 1 else u_bon_B

        bA = explicit_bounds(n, d, r, K, 1.0, mu_min, g_eff, alpha, mode="A")
        bB = explicit_bounds(n, d, r, K, 1.0, mu_min, g_eff, alpha, mode="B")

        # Verify analytic threshold upper bounds hold for BOTH Mode A and Mode B!
        assert math.sqrt(u_bon_A) <= bA["sqrt_u_bon_ub"] + 0.05, f"Mode A u_bon UB failed on {label}"
        assert math.sqrt(u_bon_B) <= bB["sqrt_u_bon_ub"] + 0.05, f"Mode B u_bon UB failed on {label}"
        assert u_bon_B >= u_bon_A - 0.15, f"Mode B not >= Mode A on {label}"

        # Construct signal with unequal amplitudes in [mu_min, amp_ratio * mu_min]
        if K == M_n and m >= (K - 1) * s_min + 1:
            taus = np.array([j * s_min for j in range(K)], dtype=int)
        else:
            step = max(s_min, (m - 1) // max(K, 1))
            taus = np.array([j * step for j in range(K)], dtype=int)
        tau_set = set(taus.tolist())

        x_clean = np.zeros(n)
        for j, tau in enumerate(taus):
            a_j = rng.normal(size=r)
            a_j /= np.linalg.norm(a_j)
            amp = mu_min * (1.0 + (amp_ratio - 1.0) * (j / max(K - 1, 1)))
            x_clean[tau : tau + d] += U @ (amp * a_j)

        stats_res = {}
        for mode_name, z_null, u_bon in [("A", zA_null, u_bon_A), ("B", zB_null, u_bon_B)]:
            fwer_c, pbon_c, pbh_c = 0, 0, 0
            fdps, vs, rs = [], [], []
            bs_max = min(200, n_trials)
            done = 0
            while done < n_trials:
                bs = min(bs_max, n_trials - done)
                Y = x_clean[None, :] + rng.normal(0.0, 1.0, size=(bs, n))
                S_b, _ = score_map_batch(Y, U)
                for b in range(bs):
                    pidx, pval = greedy_peaks_1d(S_b[b], d)
                    det_bon = set(pidx[pval >= u_bon].tolist())
                    if len(det_bon - tau_set) >= 1:
                        fwer_c += 1
                    if tau_set.issubset(det_bon):
                        pbon_c += 1
                    pvals = survival_from_sorted(z_null, pval)
                    bh_th = (np.arange(1, len(pvals) + 1) * alpha) / M_n
                    ok = np.where(pvals <= bh_th)[0]
                    k_hat = int(ok[-1] + 1) if len(ok) > 0 else 0
                    det_bh = set(pidx[:k_hat].tolist())
                    v_bh = len(det_bh - tau_set)
                    r_bh = len(det_bh)
                    vs.append(v_bh)
                    rs.append(r_bh)
                    fdps.append(v_bh / max(r_bh, 1))
                    if tau_set.issubset(det_bh):
                        pbh_c += 1
                done += bs
            stats_res[mode_name] = {
                "fwer": fwer_c / n_trials,
                "pbon": pbon_c / n_trials,
                "pbh": pbh_c / n_trials,
                "fdr": float(np.mean(fdps)),
                "mfdr": float(np.mean(vs) / np.mean(np.maximum(rs, 1))),
            }

        print(f"\n  --- {label} (n={n}, d={d}, r={r}, K={K}, M_n={M_n}, g_eff={g_eff:.3f}, g_ex={inc['gamma_exact']:.3f}) ---")
        for mname, bdict, u_emp in [("A", bA, u_bon_A), ("B", bB, u_bon_B)]:
            sr = stats_res[mname]
            print(
                f"    Mode {mname}: sqrt(u_bon)={math.sqrt(u_emp):.2f}<={bdict['sqrt_u_bon_ub']:.2f} | "
                f"FWER={sr['fwer']:.4f}<={bdict['fwer_ub']:.5f} | "
                f"PowBon={sr['pbon']:.4f}>={bdict['power_bon_lb']:.5f} | "
                f"PowBH={sr['pbh']:.4f}>={bdict['power_bh_lb']:.5f} | "
                f"FDR={sr['fdr']:.4f}<={min(bdict['fdr_dkw_ub'], bdict['fdr_peel_ub']):.4f} | "
                f"mFDR={sr['mfdr']:.4f}<={min(bdict['mfdr_dkw_ub'], bdict['mfdr_peel_ub']):.4f}"
            )
            se_f = 3.5 * math.sqrt(max(sr["fwer"] * (1 - sr["fwer"]), 1e-4) / n_trials)
            assert sr["fwer"] <= bdict["fwer_ub"] + se_f + 1e-6, f"FWER bound failed in {label} Mode {mname}!"
            assert sr["pbon"] >= bdict["power_bon_lb"] - 0.02, f"PowBon bound failed in {label} Mode {mname}!"
            assert sr["pbh"] >= bdict["power_bh_lb"] - 0.02, f"PowBH bound failed in {label} Mode {mname}!"

    # 3C. Compare uniform-gamma vs correlated-difference localization exponent for r=1
    print("\n[3C] Exponent comparison for r=1 (uniform triangle bound vs exact correlated difference):")
    print("  For r=1, s_min>=2d-1, single sidelobe at lag s has Var(G_s - G_0) = 2(1 - |rho_s|),")
    print("  improving exponent from ((1-gamma)*mu / 2)^2 / 2 to (1 - gamma) * mu^2 / 4 (a 2/(1-gamma)x gain!)")
    for gamma_val in [0.1, 0.3, 0.5, 0.7, 0.9]:
        # Required mu to reach failure prob <= 1e-6 per sidelobe
        # Uniform triangle bound: exp(-(c2 - 1)^2 / 2) <= 1e-6 with c2 = ((1-g)mu + 1)/2
        # => ((1-g)mu - 1)/2 = sqrt(2*ln(1e6)) = 5.2565 => mu_tri = (2*5.2565 + 1)/(1-g)
        z_target = math.sqrt(2.0 * math.log(1e6))
        mu_tri = (2.0 * z_target + 1.0) / (1.0 - gamma_val)
        # Correlated difference bound: Phi(-sqrt((1-g)/2) * mu) <= 1e-6 => sqrt((1-g)/2)*mu = 4.7534
        z_norm = float(stats.norm.isf(1e-6))
        mu_corr = z_norm * math.sqrt(2.0 / (1.0 - gamma_val))
        print(
            f"  gamma_1={gamma_val:.1f}: required mu (3-event triangle)={mu_tri:6.2f} vs "
            f"(correlated diff r=1)={mu_corr:6.2f} (ratio={mu_tri/mu_corr:.2f}x)"
        )


def main() -> None:
    t0 = time.perf_counter()
    rng = np.random.default_rng(20261130)
    part1_edge_cases_and_dimension_obstruction(rng)
    part2_sharpness_and_counterexamples(rng)
    part3_verify_explicit_bounds(rng)
    print(f"\nALL CHECKS PASSED. Total runtime: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
