import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

noncomputable section
namespace Corollaries.CoreArithmeticNs3564
open Real Complex Filter Topology Set

namespace CombinatoricsGraphNs1050

def coeff_mem_of_poly_card_lem (n m i : ℕ) (t : ℂ) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))

def submoduleDef_200 (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range n, φ (i / n) * coeff_mem_of_poly_card_lem n m i t

theorem diff_eq_lem_26 (φ : ℂ → ℂ) (n m : ℕ) : Differentiable ℂ (submoduleDef_200 φ n m) := by
  unfold submoduleDef_200 coeff_mem_of_poly_card_lem
  fun_prop

theorem combinatorics_graph_eq_lem_5834 (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : submoduleDef_200 φ n m (t + 1) = submoduleDef_200 φ n m t := by
  unfold submoduleDef_200 coeff_mem_of_poly_card_lem
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : 2 * π * I * ((k : ℂ) - m) * (t + 1 - i / n) =
      2 * π * I * ((k : ℂ) - m) * (t - i / n) + (((k : ℤ) - m : ℤ) : ℂ) * (2 * π * I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem combinatorics_graph_eq_lem_2006 (n m i j : ℕ) (hi : i < n) (hj : j < n) :
    coeff_mem_of_poly_card_lem n m i (j / n) = if j = i then 1 else 0 := by
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold coeff_mem_of_poly_card_lem
  split_ifs with hij
  · subst hij
    simp [hn]
  · set d : ℤ := (j : ℤ) - i with hd
    set w : ℂ := cexp (2 * π * I * d / n) with hw
    have h_abs_hyp_36 : ∀ k : ℕ, cexp (2 * π * I * ((k : ℂ) - m) * ((j : ℂ) / n - i / n)) =
        w ^ k * cexp (-(2 * π * I * m * d / n)) := by
      intro k
      rw [hw, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      rw [hd]; push_cast; field_simp; ring
    have hwn : w ^ n = 1 := by
      rw [hw, ← Complex.exp_nat_mul]
      have : (n : ℂ) * (2 * π * I * d / n) = d * (2 * π * I) := by field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hw1 : w ≠ 1 := by
      intro h1
      obtain ⟨N, hN⟩ := Complex.exp_eq_one_iff.1 h1
      have hpi : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
      have h_le_hyp_7720 : (d : ℂ) = N * n := by
        field_simp at hN
        linear_combination hN
      have h_le_hyp_13176 : d = N * n := by exact_mod_cast h_le_hyp_7720
      have core_arithmetic_exists_lem_828 : d = 0 := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left N h_le_hyp_13176.symm)
        (by rw [hd, abs_lt]; constructor <;> omega)
      omega
    have hsum : ∑ k ∈ Finset.range n, w ^ k = 0 := by
      rw [geom_sum_eq hw1, hwn, sub_self, zero_div]
    simp_rw [h_abs_hyp_36, ← Finset.sum_mul, hsum, zero_mul, mul_zero]

theorem norm_abs_le_lem_14 (n m i : ℕ) (hn : n = 2 * m + 1) (t : ℂ) :
    ‖coeff_mem_of_poly_card_lem n m i t‖ ≤ rexp (2 * π * m * |t.im|) := by
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h_abs_hyp_36 : ∀ k ∈ Finset.range n,
      ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ ≤ rexp (2 * π * m * |t.im|) := by
    intro k hk
    have hk' : (k : ℝ) ≤ 2 * m := by
      have := Finset.mem_range.1 hk
      exact_mod_cast (show k ≤ 2 * m by omega)
    have artin_galois_eq_lem_8704 : |(k : ℝ) - m| ≤ m := by
      rw [abs_le]; constructor <;> linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [Complex.norm_exp, Real.exp_le_exp]
    have core_arithmetic_eq_of_has_deriv_lem_2 : (2 * π * I * ((k : ℂ) - m) * (t - i / n)).re = -(2 * π * ((k : ℝ) - m) * t.im) := by
      have h1 : ((i : ℂ) / n) = ((i / n : ℝ) : ℂ) := by push_cast; ring
      rw [h1]
      simp [Complex.mul_re, Complex.mul_im]
    rw [core_arithmetic_eq_of_has_deriv_lem_2]
    calc -(2 * π * ((k : ℝ) - m) * t.im) ≤ |2 * π * ((k : ℝ) - m) * t.im| := neg_le_abs _
      _ = 2 * π * |(k : ℝ) - m| * |t.im| := by
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      _ ≤ 2 * π * m * |t.im| := by gcongr
  unfold coeff_mem_of_poly_card_lem
  calc ‖(n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖
      ≤ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, ‖cexp (2 * π * I * ((k : ℂ) - m) * (t - i / n))‖ := by
        rw [norm_mul, norm_inv, Complex.norm_natCast]
        gcongr
        exact norm_sum_le _ _
    _ ≤ (n : ℝ)⁻¹ * ∑ _k ∈ Finset.range n, rexp (2 * π * m * |t.im|) := by
        gcongr with k hk
        exact h_abs_hyp_36 k hk
    _ = rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem norm_abs_le_lem_124 (φ : ℂ → ℂ) (n m : ℕ) (hn : n = 2 * m + 1) (ε : ℝ)
    (hφ : ∀ i < n, ‖φ ((i : ℕ) / n)‖ ≤ ε) (t : ℂ) :
    ‖submoduleDef_200 φ n m t‖ ≤ n * ε * rexp (2 * π * m * |t.im|) := by
  unfold submoduleDef_200
  calc ‖∑ i ∈ Finset.range n, φ (i / n) * coeff_mem_of_poly_card_lem n m i t‖
      ≤ ∑ i ∈ Finset.range n, ‖φ (i / n) * coeff_mem_of_poly_card_lem n m i t‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range n, ε * rexp (2 * π * m * |t.im|) := by
        gcongr with i hi
        rw [norm_mul]
        exact mul_le_mul (hφ i (Finset.mem_range.1 hi)) (norm_abs_le_lem_14 n m i hn t) (norm_nonneg _)
          ((norm_nonneg _).trans (hφ i (Finset.mem_range.1 hi)))
    _ = n * ε * rexp (2 * π * m * |t.im|) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

theorem abs_le_lem_2024 (φ : ℂ → ℂ) (n m j : ℕ) (hj : j < n) : submoduleDef_200 φ n m (j / n) = φ (j / n) := by
  unfold submoduleDef_200
  rw [Finset.sum_eq_single j]
  · simp [combinatorics_graph_eq_lem_2006 n m j j hj hj]
  · intro b hb hbj
    simp [combinatorics_graph_eq_lem_2006 n m b j (Finset.mem_range.1 hb) hj, Ne.symm hbj]
  · intro h
    exact absurd (Finset.mem_range.2 hj) h

theorem combinatorics_graph_eq_of_abs_lem_8 {f : ℂ → ℂ} {Y c : ℝ} (h : ∀ t : ℂ, |t.im| ≤ Y → f (t + c) = f t) (t : ℂ)
    (ht : |t.im| ≤ Y) (q : ℤ) : f (t + ((q * c : ℝ) : ℂ)) = f t := by
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 := h (t + ((((k : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← ih, ← h1]
    congr 1
    push_cast
    ring
  | pred k ih =>
    have h1 := h (t + ((((-(k : ℤ) - 1 : ℤ) : ℝ) * c : ℝ) : ℂ)) (by simpa using ht)
    rw [← h1, ← ih]
    congr 1
    push_cast
    ring

def wittSubspaceDef_12 (φ : ℂ → ℂ) (n m : ℕ) (t : ℂ) : ℂ := φ t - submoduleDef_200 φ n m t

theorem combinatorics_graph_eq_zero_of_abs_lem (φ : ℂ → ℂ) (n m : ℕ) (hn : 0 < n) (Y : ℝ) (hY : 0 ≤ Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) (k : ℤ) : wittSubspaceDef_12 φ n m (k / n) = 0 := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr0 : 0 ≤ k % n := Int.emod_nonneg k (by omega)
  have hrn : k % n < n := Int.emod_lt_of_pos k (by omega)
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = k % n := ⟨(k % n).toNat, Int.toNat_of_nonneg hr0⟩
  have h_finrank_hyp_52 : r < n := by omega
  have hk : (k : ℤ) = r + n * (k / n) := by rw [hr]; have := Int.emod_add_mul_ediv k n; linarith
  have det_ne_zero_fld : (k : ℂ) / n = (r : ℂ) / n + ((((k / n : ℤ) : ℝ) * 1 : ℝ) : ℂ) := by
    have : (k : ℂ) = r + n * ((k / n : ℤ) : ℂ) := by exact_mod_cast hk
    rw [this]
    push_cast
    field_simp
  have h_step_hyp_15188 : ∀ t : ℂ, |t.im| ≤ Y → wittSubspaceDef_12 φ n m (t + ((1 : ℝ) : ℂ)) = wittSubspaceDef_12 φ n m t := by
    intro t ht
    simp only [wittSubspaceDef_12, Complex.ofReal_one, hper t ht, combinatorics_graph_eq_lem_5834]
  rw [det_ne_zero_fld, combinatorics_graph_eq_of_abs_lem_8 h_step_hyp_15188 _ (by simpa using hY), wittSubspaceDef_12, abs_le_lem_2024 φ n m r h_finrank_hyp_52, sub_self]

def hasDerivDef_4 (n : ℕ) (t : ℂ) : ℂ := Complex.sin (π * n * t)

theorem has_deriv_eq_lem_34 (n : ℕ) (t : ℂ) : HasDerivAt (hasDerivDef_4 n) (Complex.cos (π * n * t) * (π * n)) t := by
  have h := ((hasDerivAt_id t).const_mul ((π : ℂ) * n)).csin
  simp only [id, mul_one] at h
  exact h

theorem combinatorics_graph_eq_lem_622 {n : ℕ} (hn : n ≠ 0) {t : ℂ} (h : hasDerivDef_4 n t = 0) : ∃ k : ℤ, t = k / n := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine ⟨k, ?_⟩
  rw [eq_div_iff hn']
  have h2 : (π : ℂ) * (t * n - k) = 0 := by linear_combination hk
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left hpi)

theorem norm_abs_le_lem_88 (w : ℂ) : ‖Complex.sin w‖ = ‖cexp (-w * I) - cexp (w * I)‖ / 2 := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one]
  simp

theorem norm_abs_le_lem_70 (w : ℂ) : (rexp |w.im| - rexp (-|w.im|)) / 2 ≤ ‖Complex.sin w‖ := by
  rw [norm_abs_le_lem_88]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h, ← h1, ← h2]
    exact norm_sub_norm_le _ _
  · rw [abs_of_nonpos h, neg_neg, ← h1, ← h2, norm_sub_rev]
    exact norm_sub_norm_le _ _

theorem norm_abs_le_lem_126 (w : ℂ) : ‖Complex.sin w‖ ≤ (rexp |w.im| + rexp (-|w.im|)) / 2 := by
  rw [norm_abs_le_lem_88]
  have h1 : ‖cexp (-w * I)‖ = rexp w.im := by rw [Complex.norm_exp]; simp
  have h2 : ‖cexp (w * I)‖ = rexp (-w.im) := by rw [Complex.norm_exp]; simp
  gcongr
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [h1, h2]
  rcases le_total 0 w.im with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, neg_neg, add_comm]

def coreArithmeticDef_68 (ψ : ℂ → ℂ) (n : ℕ) (t : ℂ) : ℂ :=
  if hasDerivDef_4 n t = 0 then deriv ψ t / (π * n * Complex.cos (π * n * t)) else ψ t / hasDerivDef_4 n t

theorem diff_prop_lem_40 {ψ : ℂ → ℂ} {n : ℕ} (hn : n ≠ 0) {t₀ : ℂ}
    (hψ : ∀ᶠ t in 𝓝 t₀, DifferentiableAt ℂ ψ t) (h0 : hasDerivDef_4 n t₀ = 0 → ψ t₀ = 0) :
    DifferentiableAt ℂ (coreArithmeticDef_68 ψ n) t₀ := by
  by_cases hz : hasDerivDef_4 n t₀ = 0
  · have h_ne_zero_hyp_1598 := h0 hz
    have hc : Complex.cos (π * n * t₀) ≠ 0 := by
      intro hc
      have := Complex.sin_sq_add_cos_sq (π * n * t₀)
      rw [show Complex.sin (π * n * t₀) = 0 from hz, hc] at this
      norm_num at this
    have hpn : (π : ℂ) * n ≠ 0 := mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by exact_mod_cast hn)
    have diff_deriv_eq_lem_12 : deriv (hasDerivDef_4 n) t₀ ≠ 0 := by
      rw [(has_deriv_eq_lem_34 n t₀).deriv]
      exact mul_ne_zero hc hpn
    have h_diff_hyp_88 : Differentiable ℂ (hasDerivDef_4 n) := fun t => (has_deriv_eq_lem_34 n t).differentiableAt
    have coeff_ne_zero_of_val_lem : ∀ᶠ t in 𝓝[≠] t₀, hasDerivDef_4 n t ≠ 0 := by
      rcases (h_diff_hyp_88.analyticAt t₀).eventually_eq_zero_or_eventually_ne_zero with h | h
      · exfalso
        apply diff_deriv_eq_lem_12
        rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)) h]
        simp
      · exact h
    have h1 : ∀ᶠ t in 𝓝[≠] t₀, coreArithmeticDef_68 ψ n t = dslope ψ t₀ t / dslope (hasDerivDef_4 n) t₀ t := by
      refine (coeff_ne_zero_of_val_lem.and self_mem_nhdsWithin).mono fun t ⟨ht, htne⟩ => ?_
      have hsub : t - t₀ ≠ 0 := sub_ne_zero.2 htne
      simp only [coreArithmeticDef_68, ht, ↓reduceIte]
      rw [dslope_of_ne _ htne, dslope_of_ne _ htne, slope_def_field, slope_def_field, h_ne_zero_hyp_1598, hz]
      field_simp
      ring
    have heq : coreArithmeticDef_68 ψ n =ᶠ[𝓝 t₀] fun t => dslope ψ t₀ t / dslope (hasDerivDef_4 n) t₀ t := by
      refine (eventually_nhdsWithin_iff.1 h1).mono fun t ht => ?_
      by_cases h_ne_hyp_304 : t = t₀
      · subst h_ne_hyp_304
        simp only [coreArithmeticDef_68, hz, ↓reduceIte]
        rw [dslope_same, dslope_same, (has_deriv_eq_lem_34 n t).deriv]
        ring
      · exact ht h_ne_hyp_304
    obtain ⟨U, prop_fld_1338, hUo, h_le_hyp_6554⟩ := eventually_nhds_iff.1 hψ
    have core_arithmetic_eq_lem_3242 : DifferentiableAt ℂ (dslope ψ t₀) t₀ :=
      ((Complex.differentiableOn_dslope (hUo.mem_nhds h_le_hyp_6554)).2
        (fun y hy => (prop_fld_1338 y hy).differentiableWithinAt)).differentiableAt (hUo.mem_nhds h_le_hyp_6554)
    have has_deriv_eq_lem_62 : DifferentiableAt ℂ (dslope (hasDerivDef_4 n) t₀) t₀ :=
      ((Complex.differentiableOn_dslope Filter.univ_mem).2 h_diff_hyp_88.differentiableOn).differentiableAt
        Filter.univ_mem
    have hden : dslope (hasDerivDef_4 n) t₀ t₀ ≠ 0 := by rw [dslope_same]; exact diff_deriv_eq_lem_12
    exact (core_arithmetic_eq_lem_3242.div has_deriv_eq_lem_62 hden).congr_of_eventuallyEq heq
  · have coeff_ne_zero_of_val_lem : ∀ᶠ t in 𝓝 t₀, hasDerivDef_4 n t ≠ 0 := (has_deriv_eq_lem_34 n t₀).continuousAt.eventually_ne hz
    have heq : coreArithmeticDef_68 ψ n =ᶠ[𝓝 t₀] fun t => ψ t / hasDerivDef_4 n t := coeff_ne_zero_of_val_lem.mono fun t ht => by simp only [coreArithmeticDef_68, ht, ↓reduceIte]
    exact (hψ.self_of_nhds.div (has_deriv_eq_lem_34 n t₀).differentiableAt hz).congr_of_eventuallyEq heq

theorem combinatorics_graph_eq_lem_2058 {ψ : ℂ → ℂ} {n : ℕ} {t : ℂ} (h0 : hasDerivDef_4 n t = 0 → ψ t = 0) :
    ψ t = coreArithmeticDef_68 ψ n t * hasDerivDef_4 n t := by
  by_cases hz : hasDerivDef_4 n t = 0
  · rw [h0 hz, hz, mul_zero]
  · simp only [coreArithmeticDef_68, hz, ↓reduceIte]
    rw [div_mul_cancel₀ _ hz]

theorem combinatorics_graph_eq_of_abs_lem_2 {ψ : ℂ → ℂ} {n : ℕ} {Y : ℝ} (hY : 0 < Y)
    (hper : ∀ t : ℂ, |t.im| ≤ Y → ψ (t + 1) = ψ t) (t : ℂ) (ht : |t.im| ≤ Y)
    (h_eq_hyp_6764 : hasDerivDef_4 n t = 0 → t.im = 0) : coreArithmeticDef_68 ψ n (t + ((2 : ℝ) : ℂ)) = coreArithmeticDef_68 ψ n t := by
  have h2 : ((2 : ℝ) : ℂ) = 2 := by norm_num
  rw [h2]
  have hs : hasDerivDef_4 n (t + 2) = hasDerivDef_4 n t := by
    unfold hasDerivDef_4
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.sin_add_nat_mul_two_pi _ _
  have hc : Complex.cos (π * n * (t + 2)) = Complex.cos (π * n * t) := by
    rw [show (π : ℂ) * n * (t + 2) = π * n * t + n * (2 * π) by ring]
    exact Complex.cos_add_nat_mul_two_pi _ _
  have h_step_hyp_6334 : ∀ s : ℂ, |s.im| ≤ Y → ψ (s + 2) = ψ s := fun s hs => by
    rw [show s + 2 = s + 1 + 1 by ring, hper _ (by simpa using hs), hper s hs]
  unfold coreArithmeticDef_68
  rw [hs, hc]
  split_ifs with hz
  · congr 1
    have core_arithmetic_eq_of_has_deriv_lem : |t.im| < Y := by rw [h_eq_hyp_6764 hz, abs_zero]; exact hY
    have hopen : IsOpen {s : ℂ | |s.im| < Y} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    have hU : (fun s => ψ (s + 2)) =ᶠ[𝓝 t] ψ := by
      filter_upwards [hopen.mem_nhds core_arithmetic_eq_of_has_deriv_lem] with s hs using h_step_hyp_6334 s (le_of_lt hs)
    rw [← deriv_comp_add_const]
    exact hU.deriv_eq
  · rw [h_step_hyp_6334 t ht]

theorem norm_abs_le_of_cont_lem {f : ℂ → ℂ} {Y : ℝ} (hc : ∀ t : ℂ, |t.im| ≤ Y → ContinuousAt f t)
    (hp : ∀ t : ℂ, |t.im| ≤ Y → f (t + ((2 : ℝ) : ℂ)) = f t) :
    ∃ C, ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C := by
  set K := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Icc 0 2 ×ˢ Icc (-Y) Y) with h_step_hyp_26958
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKs : ∀ z ∈ K, |z.im| ≤ Y := by
    rintro _ ⟨p, ⟨_, hp2⟩, rfl⟩
    simpa using abs_le.2 hp2
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn fun z hz => (hc z (hKs z hz)).continuousWithinAt
  refine ⟨C, fun t ht => ?_⟩
  set q : ℤ := -⌊t.re / 2⌋
  have hfl := Int.floor_le (t.re / 2)
  have h_eq_hyp_7252 := Int.lt_floor_add_one (t.re / 2)
  have hmem : t + ((q * 2 : ℝ) : ℂ) ∈ K := by
    refine ⟨((t + ((q * 2 : ℝ) : ℂ)).re, (t + ((q * 2 : ℝ) : ℂ)).im), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simp only [Complex.add_re, Complex.ofReal_re, q, Int.cast_neg]; linarith
    · simpa using abs_le.1 ht
    · exact Complex.re_add_im (t + ((q * 2 : ℝ) : ℂ))
  rw [← combinatorics_graph_eq_of_abs_lem_8 hp t ht q]
  exact hC _ hmem

theorem norm_le_of_diff_lem_10 {f : ℂ → ℂ} {Y C C₀ : ℝ} (hY : 0 < Y) (hd : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ f t)
    (hb : ∀ t : ℂ, |t.im| ≤ Y → ‖f t‖ ≤ C₀) (h_step_hyp_6826 : ∀ t : ℂ, |t.im| = Y → ‖f t‖ ≤ C) (t : ℂ)
    (ht : |t.im| ≤ Y) : ‖f t‖ ≤ C := by
  have polynomial_rings_eq_lem_148 : closure (Complex.im ⁻¹' Ioo (-Y) Y) = Complex.im ⁻¹' Icc (-Y) Y := by
    rw [Complex.closure_preimage_im, closure_Ioo (by linarith)]
  refine PhragmenLindelof.horizontal_strip (a := -Y) (b := Y) ?_ ?_ ?_ ?_ (abs_le.1 ht).1 (abs_le.1 ht).2
  · apply DifferentiableOn.diffContOnCl
    rw [polynomial_rings_eq_lem_148]
    intro z hz
    exact (hd z (abs_le.2 ⟨hz.1, hz.2⟩)).differentiableWithinAt
  · refine ⟨0, div_pos Real.pi_pos (by linarith), 0, ?_⟩
    refine Asymptotics.IsBigO.of_bound C₀ ?_
    filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with z hz
    simpa using hb z (abs_le.2 ⟨hz.1.le, hz.2.le⟩)
  · intro z hz
    exact h_step_hyp_6826 z (by rw [hz, abs_neg, abs_of_pos hY])
  · intro z hz
    exact h_step_hyp_6826 z (by rw [hz, abs_of_pos hY])

theorem exp_le_lem_298 : rexp π ≤ 25 := by
  have h1 : rexp π ≤ rexp 3.15 := Real.exp_le_exp.2 Real.pi_lt_d2.le
  have h2 : rexp 3.15 = rexp 1 ^ 3 * rexp 0.15 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    norm_num
  have h3 := Real.add_one_le_exp (-0.15)
  have h4 : rexp 0.15 * rexp (-0.15) = 1 := by rw [← Real.exp_add]; norm_num
  have h5 : rexp 0.15 ≤ 1 / 0.85 := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [Real.exp_pos 0.15]
  have core_arithmetic_eq_lem_23628 : rexp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
  calc rexp π ≤ rexp 1 ^ 3 * rexp 0.15 := h2 ▸ h1
    _ ≤ 2.7182818286 ^ 3 * (1 / 0.85) := mul_le_mul core_arithmetic_eq_lem_23628 h5 (Real.exp_pos _).le (by norm_num)
    _ ≤ 25 := by norm_num

theorem combinatorics_graph_le_lem_1326 {a A B E M x : ℝ} (ha4 : 4 ≤ a) (ha : a ≤ 25) (hA : a ≤ A) (hB : a ≤ B) (h_step_hyp_4904 : 0 ≤ E)
    (hE : E * B = A) (hM : 0 ≤ M) (hx : 0 ≤ x) :
    x * a + (M + x * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) ≤ 60 * x + 30 * M * A⁻¹ := by
  have h_ne_zero_hyp_1368 : 0 < A := by linarith
  set u := A⁻¹ with hu
  have h_not_hyp_8 : A * u = 1 := mul_inv_cancel₀ h_ne_zero_hyp_1368.ne'
  have hu0 : 0 < u := inv_pos.2 h_ne_zero_hyp_1368
  have h_lt_hyp_562 : u ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left (ha4.trans hA) hu0.le]
  have hD : 0 < (A - u) / 2 := by linarith
  have h1 : E * a ≤ A := by nlinarith [mul_le_mul_of_nonneg_left hB h_step_hyp_4904]
  have h2 : 4 * E ≤ A := by nlinarith [mul_le_mul_of_nonneg_left ha4 h_step_hyp_4904]
  have h_step_hyp_48696 : M * u * A = M := by rw [mul_assoc, mul_comm u A, h_not_hyp_8, mul_one]
  have h_le_hyp_2532 : M * u * u ≤ M * (1 / 4) * (1 / 4) := by
    have := mul_le_mul h_lt_hyp_562 h_lt_hyp_562 hu0.le (by norm_num)
    nlinarith [mul_le_mul_of_nonneg_left this hM]
  have hxu : x * u ≤ x * (A / 16) := by
    apply mul_le_mul_of_nonneg_left _ hx
    nlinarith [mul_le_mul_of_nonneg_right h_lt_hyp_562 h_ne_zero_hyp_1368.le]
  have key : (M + x * E) / ((A - u) / 2) * ((a + 1) / 2) ≤ 30 * M * u + 2 * x := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left ha hM, mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hx]
  nlinarith [mul_le_mul_of_nonneg_left ha hx]

theorem combinatorics_graph_eq_zero_lem_426 (k : ℤ) (n : ℕ) : ((k : ℂ) / n).im = 0 := by
  rw [show (k : ℂ) / n = ((k / n : ℝ) : ℂ) by push_cast; ring]
  exact Complex.ofReal_im _

theorem combinatorics_graph_eq_lem_1910 (n : ℕ) (t : ℂ) : ((π : ℂ) * n * t).im = π * n * t.im := by simp

end CombinatoricsGraphNs1050

open CombinatoricsGraphNs1050 in
theorem combinatorics_graph_eq_lem_3406 : CombinatoricsGraphNs1050 := by
  intro φ Y M ε n hodd hY hφ hper zmodDef_48 t ht
  obtain ⟨m, hm⟩ := hodd
  have core_arithmetic_le_lem_1142 : 0 < n := by omega
  have hn : n ≠ 0 := core_arithmetic_le_lem_1142.ne'
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_mem_hyp_2608 : 0 < Y := by linarith
  have hM : 0 ≤ M := (norm_nonneg _).trans (hper 0 (by simp; linarith)).2
  have hε : 0 ≤ ε := (norm_nonneg _).trans (zmodDef_48 0 core_arithmetic_le_lem_1142)
  have h_step_hyp_29892 : ∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t := fun t ht => (hper t ht).1
  have witt_subspace_eq_zero_lem_174 : ∀ t, hasDerivDef_4 n t = 0 → wittSubspaceDef_12 φ n m t = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := combinatorics_graph_eq_lem_622 hn h
    exact combinatorics_graph_eq_zero_of_abs_lem φ n m core_arithmetic_le_lem_1142 Y h_mem_hyp_2608.le h_step_hyp_29892 k
  have h_eq_hyp_6764 : ∀ t, hasDerivDef_4 n t = 0 → t.im = 0 := fun t h => by
    obtain ⟨k, rfl⟩ := combinatorics_graph_eq_lem_622 hn h
    exact combinatorics_graph_eq_zero_lem_426 k n
  have hdψ : ∀ t : ℂ, |t.im| ≤ Y → ∀ᶠ s in 𝓝 t, DifferentiableAt ℂ (wittSubspaceDef_12 φ n m) s := fun t ht =>
    (hφ t ht).eventually_analyticAt.mono fun s hs => hs.differentiableAt.sub (diff_eq_lem_26 φ n m s)
  have h_diff_hyp_96 : ∀ t : ℂ, |t.im| ≤ Y → DifferentiableAt ℂ (coreArithmeticDef_68 (wittSubspaceDef_12 φ n m) n) t := fun t ht =>
    diff_prop_lem_40 hn (hdψ t ht) (witt_subspace_eq_zero_lem_174 t)
  have h_step_hyp_8072 : ∀ t : ℂ, |t.im| ≤ Y → wittSubspaceDef_12 φ n m (t + 1) = wittSubspaceDef_12 φ n m t := fun t ht => by
    simp only [wittSubspaceDef_12, h_step_hyp_29892 t ht, combinatorics_graph_eq_lem_5834]
  obtain ⟨C₀, hC₀⟩ := norm_abs_le_of_cont_lem (fun t ht => (h_diff_hyp_96 t ht).continuousAt)
    (fun t ht => combinatorics_graph_eq_of_abs_lem_2 h_mem_hyp_2608 h_step_hyp_8072 t ht (h_eq_hyp_6764 t))
  set a := rexp π with h_step_hyp_7092
  set A := rexp (π * n * Y) with h_step_hyp_56000
  set B := rexp (π * Y) with h_step_hyp_36818
  set E := rexp (2 * π * m * Y) with h_step_hyp_57566
  have ha4 : 4 ≤ a := by linarith [Real.add_one_le_exp π, Real.pi_gt_three]
  have hpi := Real.pi_pos
  have hA : a ≤ A := Real.exp_le_exp.2 (by nlinarith [mul_le_mul hnR hY zero_le_one (by linarith)])
  have hB : a ≤ B := Real.exp_le_exp.2 (by nlinarith)
  have h_eq_hyp_3718 : E * B = A := by
    rw [h_step_hyp_57566, h_step_hyp_36818, h_step_hyp_56000, ← Real.exp_add]
    congr 1
    rw [hm]; push_cast; ring
  have hA1 : 1 < A := by linarith
  have hD : 0 < (A - A⁻¹) / 2 := by
    have : A⁻¹ < 1 := inv_lt_one_of_one_lt₀ hA1
    linarith
  have h_step_hyp_6826 : ∀ z : ℂ, |z.im| = Y → ‖coreArithmeticDef_68 (wittSubspaceDef_12 φ n m) n z‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) := by
    intro z hz
    have h_lt_hyp_340 : |z.im| ≤ Y := hz.le
    have hs : hasDerivDef_4 n z ≠ 0 := fun h => by
      have := h_eq_hyp_6764 z h
      rw [this, abs_zero] at hz
      linarith
    simp only [coreArithmeticDef_68, hs, ↓reduceIte]
    rw [norm_div]
    have hnum : ‖wittSubspaceDef_12 φ n m z‖ ≤ M + n * ε * E := by
      calc ‖wittSubspaceDef_12 φ n m z‖ ≤ ‖φ z‖ + ‖submoduleDef_200 φ n m z‖ := norm_sub_le _ _
        _ ≤ M + n * ε * E := by
          gcongr
          · exact (hper z h_lt_hyp_340).2
          · have := norm_abs_le_lem_124 φ n m hm ε zmodDef_48 z
            rwa [hz] at this
    have hden : (A - A⁻¹) / 2 ≤ ‖hasDerivDef_4 n z‖ := by
      have := norm_abs_le_lem_70 ((π : ℂ) * n * z)
      rw [combinatorics_graph_eq_lem_1910, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast, hz] at this
      rw [h_step_hyp_56000, ← Real.exp_neg]
      exact this
    exact div_le_div₀ (by positivity) hnum hD hden
  have hq : ‖coreArithmeticDef_68 (wittSubspaceDef_12 φ n m) n t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) :=
    norm_le_of_diff_lem_10 h_mem_hyp_2608 h_diff_hyp_96 hC₀ h_step_hyp_6826 t (ht.trans (by
      rw [div_le_iff₀ (by linarith)]; nlinarith))
  have hnt : (n : ℝ) * |t.im| ≤ 1 := by
    rw [le_div_iff₀ (by linarith)] at ht
    linarith
  have hmt : 2 * π * m * |t.im| ≤ π := by
    have h_le_hyp_4158 : (2 * m : ℝ) ≤ n := by rw [hm]; push_cast; linarith
    have h1 : (2 * m : ℝ) * |t.im| ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right h_le_hyp_4158 (abs_nonneg t.im)]
    calc 2 * π * m * |t.im| = π * ((2 * m : ℝ) * |t.im|) := by ring
      _ ≤ π * 1 := mul_le_mul_of_nonneg_left h1 hpi.le
      _ = π := mul_one π
  have hint : ‖submoduleDef_200 φ n m t‖ ≤ n * ε * a := by
    exact (norm_abs_le_lem_124 φ n m hm ε zmodDef_48 t).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmt) (mul_nonneg (Nat.cast_nonneg n) hε))
  have h_mem_hyp_3698 : ‖hasDerivDef_4 n t‖ ≤ (a + 1) / 2 := by
    refine (norm_abs_le_lem_126 _).trans ?_
    rw [combinatorics_graph_eq_lem_1910, abs_mul, abs_mul, abs_of_pos hpi, Nat.abs_cast]
    have h1 : rexp (π * n * |t.im|) ≤ a := Real.exp_le_exp.2 (by nlinarith)
    have h2 : rexp (-(π * n * |t.im|)) ≤ 1 := Real.exp_le_one_iff.2 (by
      have := abs_nonneg t.im; have := mul_nonneg hpi.le (Nat.cast_nonneg n (α := ℝ)); nlinarith)
    linarith
  have h_step_hyp_2088 : ‖wittSubspaceDef_12 φ n m t‖ ≤ (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := by
    rw [combinatorics_graph_eq_lem_2058 (witt_subspace_eq_zero_lem_174 t), norm_mul]
    exact mul_le_mul hq h_mem_hyp_3698 (norm_nonneg _) (div_nonneg (by positivity) hD.le)
  have hsplit : φ t = submoduleDef_200 φ n m t + wittSubspaceDef_12 φ n m t := by simp [wittSubspaceDef_12]
  have matrix_linear_eq_lem_5150 : rexp (-π * n * Y) = A⁻¹ := by rw [h_step_hyp_56000, ← Real.exp_neg]; congr 1; ring
  have hfin := combinatorics_graph_le_lem_1326 ha4 exp_le_lem_298 hA hB (Real.exp_pos _).le h_eq_hyp_3718 hM
    (mul_nonneg (Nat.cast_nonneg n) hε)
  rw [hsplit, matrix_linear_eq_lem_5150]
  calc ‖submoduleDef_200 φ n m t + wittSubspaceDef_12 φ n m t‖ ≤ ‖submoduleDef_200 φ n m t‖ + ‖wittSubspaceDef_12 φ n m t‖ := norm_add_le _ _
    _ ≤ n * ε * a + (M + n * ε * E) / ((A - A⁻¹) / 2) * ((a + 1) / 2) := add_le_add hint h_step_hyp_2088
    _ ≤ 60 * n * ε + 30 * M * A⁻¹ := by linarith

end Corollaries.CoreArithmeticNs3564
