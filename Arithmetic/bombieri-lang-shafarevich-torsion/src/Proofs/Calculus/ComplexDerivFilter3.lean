import Mathlib
import Proofs.Calculus.ComplexDerivEventually6
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs6891

open Complex Set Filter Topology Metric

noncomputable def aux_sym_94 (n : ℕ) : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ))

noncomputable def complexExpDef_16 (r : ℝ) (n j : ℕ) : ℂ :=
  (r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ))

noncomputable def auxDef_4459 (r : ℝ) (n j : ℕ) (s : ℂ) : ℂ :=
  (1 / (n : ℂ)) * ∑ m ∈ Finset.range n, (s / complexExpDef_16 r n j) ^ m

noncomputable def aux_sym_8893 (φ : ℂ → ℂ) (r : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ∑ j ∈ Finset.range n, φ (complexExpDef_16 r n j) * auxDef_4459 r n j s

theorem complex_eq_lem_341 (r : ℝ) (n j : ℕ) : complexExpDef_16 r n j = (r : ℂ) * aux_sym_94 n ^ j := by
  rw [complexExpDef_16, aux_sym_94, ← Complex.exp_nat_mul]; congr 2; ring

theorem aux_lem_8503 {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (aux_sym_94 n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'

theorem norm_eq_lem_55 {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖aux_sym_94 n ^ j‖ = 1 := by
  rw [norm_pow, (aux_lem_8503 hn).norm'_eq_one hn.ne', one_pow]

theorem norm_eq_lem_26 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) : ‖complexExpDef_16 r n j‖ = r := by
  rw [complex_eq_lem_341, norm_mul, norm_eq_lem_55 hn, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hr]

theorem aux_eq_lem_9422 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {j k : ℕ} (hj : j < n) (hk : k < n) :
    auxDef_4459 r n j (complexExpDef_16 r n k) = if j = k then 1 else 0 := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hω := aux_lem_8503 hn
  have h_step_2164 : aux_sym_94 n ≠ 0 := hω.ne_zero hn.ne'
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [auxDef_4459, complex_eq_lem_341, complex_eq_lem_341]
  have hq : (r : ℂ) * aux_sym_94 n ^ k / ((r : ℂ) * aux_sym_94 n ^ j) = aux_sym_94 n ^ k / aux_sym_94 n ^ j := by
    field_simp
  rw [hq]
  split_ifs with hjk
  · subst hjk
    have : aux_sym_94 n ^ j / aux_sym_94 n ^ j = 1 := div_self (pow_ne_zero _ h_step_2164)
    rw [this]; simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    field_simp
  · have aux_sym_8036 : aux_sym_94 n ^ k / aux_sym_94 n ^ j ≠ 1 := by
      intro h
      rw [div_eq_one_iff_eq (pow_ne_zero _ h_step_2164)] at h
      exact hjk (hω.pow_inj hk hj h).symm
    rw [geom_sum_eq aux_sym_8036]
    have aux_sym_5406 : (aux_sym_94 n ^ k / aux_sym_94 n ^ j) ^ n = 1 := by
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        one_pow, one_pow, div_one]
    rw [aux_sym_5406]; simp

theorem eq_of_complex_lem_407 (φ : ℂ → ℂ) {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n) :
    aux_sym_8893 φ r n (complexExpDef_16 r n k) = φ (complexExpDef_16 r n k) := by
  rw [aux_sym_8893, Finset.sum_eq_single k]
  · rw [aux_eq_lem_9422 hr hn hk hk, if_pos rfl, mul_one]
  · intro j hj hjk
    rw [aux_eq_lem_9422 hr hn (Finset.mem_range.1 hj) hk, if_neg hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_range.2 hk) h

theorem norm_le_of_complex_lem_29 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) (j : ℕ) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B) : ‖auxDef_4459 r n j s‖ ≤ B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [auxDef_4459, norm_mul]
  have h1 : ‖∑ m ∈ Finset.range n, (s / complexExpDef_16 r n j) ^ m‖ ≤ n * B := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ m ∈ Finset.range n, ‖(s / complexExpDef_16 r n j) ^ m‖ ≤ B := by
      intro m hm
      rw [norm_pow, norm_div, norm_eq_lem_26 hr hn]; exact hB m (Finset.mem_range.1 hm)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have h2 : ‖(1 : ℂ) / (n : ℂ)‖ = 1 / (n : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h2]
  calc 1 / (n : ℝ) * ‖∑ m ∈ Finset.range n, (s / complexExpDef_16 r n j) ^ m‖ ≤ 1 / (n : ℝ) * (n * B) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = B := by field_simp

theorem norm_le_of_complex_lem_28 (φ : ℂ → ℂ) {r ε : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {s : ℂ} {B : ℝ}
    (hB : ∀ m : ℕ, m < n → (‖s‖ / r) ^ m ≤ B)
    (aux_sym_10268 : ∀ j : ℕ, j < n → ‖φ (complexExpDef_16 r n j)‖ ≤ ε) : ‖aux_sym_8893 φ r n s‖ ≤ n * ε * B := by
  have hB0 : 0 ≤ B := le_trans (by positivity) (hB 0 hn)
  rw [aux_sym_8893]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j ∈ Finset.range n, ‖φ (complexExpDef_16 r n j) * auxDef_4459 r n j s‖ ≤ ε * B := by
    intro j hj
    rw [norm_mul]
    exact mul_le_mul (aux_sym_10268 j (Finset.mem_range.1 hj)) (norm_le_of_complex_lem_29 hr hn j hB)
      (norm_nonneg _) (le_trans (norm_nonneg _) (aux_sym_10268 j (Finset.mem_range.1 hj)))
  refine (Finset.sum_le_sum this).trans ?_
  simp [mul_assoc]

end aux_sym_8266.aux_sym_6392.AuxNs6891

namespace aux_sym_8266.aux_sym_6392.AuxNs6891

open Complex Set Filter Topology Metric

theorem aux_lem_8307 {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : z ^ n - (r : ℂ) ^ n = 0) :
    ∃ i < n, complexExpDef_16 r n i = z := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have h1 : (z / r) ^ n = 1 := by
    rw [div_pow, sub_eq_zero.1 hz, div_self (pow_ne_zero _ hr')]
  obtain ⟨i, hi, hω⟩ := (aux_lem_8503 hn).eq_pow_of_pow_eq_one h1
  refine ⟨i, hi, ?_⟩
  rw [complex_eq_lem_341, hω]; field_simp

theorem aux_lem_26821 : aux_sym_8266.aux_sym_6392.A.complexDerivDistDef_5 := by
  intro φ M ε r n hn hr aux_sym_4352 hε hd hM aux_sym_10268 s hs
  have h_step_21853 : ∀ j : ℕ, j < n → ‖φ (complexExpDef_16 r n j)‖ ≤ ε := aux_sym_10268
  have aux_sym_7333 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr1 : r ≤ 1 := by linarith
  have hrn : r ^ n ≤ r := pow_le_of_le_one hr.le hr1 hn.ne'
  set P : ℂ → ℂ := aux_sym_8893 φ r n with hP
  set sf : ℂ → ℂ := fun w => w ^ n - (r : ℂ) ^ n with aux_sym_9274
  set g : ℂ → ℂ := fun w => φ w - P w with hg
  have h_step_28935 : Differentiable ℂ P := by
    rw [hP]; unfold aux_sym_8893 auxDef_4459; fun_prop
  have aux_sym_4289 : Differentiable ℂ sf := by rw [aux_sym_9274]; fun_prop
  have aux_sym_446 : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 one_ne_zero
  have hfr : frontier (ball (0 : ℂ) 1) = sphere 0 1 := frontier_ball 0 one_ne_zero
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    (hd.mono ball_subset_closedBall).sub h_step_28935.differentiableOn
  have aux_sym_8786 : ContinuousOn g (closure (ball (0 : ℂ) 1)) := by
    rw [aux_sym_446]; exact hd.continuousOn.sub h_step_28935.continuous.continuousOn
  have h_step_28963 : ∀ z, sf z = 0 → g z = 0 := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := aux_lem_8307 hr hn hz
    simp only [hg, hP, eq_of_complex_lem_407 φ hr hn hi, sub_self]
  have aux_sym_6647 : ∀ z ∈ ball (0 : ℂ) 1, sf z = 0 → g z = 0 ∧ deriv sf z ≠ 0 := by
    intro z _ hz
    refine ⟨h_step_28963 z hz, ?_⟩
    have aux_sym_2511 : HasDerivAt sf ((n : ℂ) * z ^ (n - 1)) z := by
      rw [aux_sym_9274]; exact (hasDerivAt_pow n z).sub_const _
    rw [aux_sym_2511.deriv]
    have h_step_18726 : z ≠ 0 := by
      rintro rfl
      have : (r : ℂ) ^ n = 0 := by simpa [aux_sym_9274, zero_pow hn.ne'] using hz
      exact pow_ne_zero n (by exact_mod_cast hr.ne' : (r : ℂ) ≠ 0) this
    exact mul_ne_zero (by exact_mod_cast hn.ne') (pow_ne_zero _ h_step_18726)
  have h_step_46513 : ∀ z : ℂ, ‖z‖ = 1 → 1 / 2 ≤ ‖sf z‖ := by
    intro z hz
    have h1 : ‖z ^ n‖ - ‖(r : ℂ) ^ n‖ ≤ ‖sf z‖ := norm_sub_norm_le _ _
    rw [norm_pow, hz, one_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    linarith
  have hout : ∀ z ∈ closure (ball (0 : ℂ) 1), z ∉ ball (0 : ℂ) 1 → sf z ≠ 0 := by
    intro z hz hz'
    rw [aux_sym_446, mem_closedBall, dist_zero_right] at hz
    rw [mem_ball, dist_zero_right, not_lt] at hz'
    have := h_step_46513 z (le_antisymm hz hz')
    intro h0; rw [h0, norm_zero] at this; linarith
  have h_step_7549 := complex_of_deriv_continuous_lem isOpen_ball hgd aux_sym_4289 aux_sym_8786 aux_sym_6647 hout
  set C : ℝ := 2 * (M + n * ε * (1 / r) ^ (n - 1)) with hC
  have h_step_49444 : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ m : ℕ, m < n → (‖z‖ / r) ^ m ≤ (1 / r) ^ (n - 1) := by
    intro z hz m hm
    have h1r : 1 ≤ 1 / r := by rw [le_div_iff₀ hr]; linarith
    calc (‖z‖ / r) ^ m ≤ (1 / r) ^ m :=
          pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hz hr.le) m
      _ ≤ (1 / r) ^ (n - 1) := pow_le_pow_right₀ h1r (by omega)
  have aux_sym_7917 : ∀ z ∈ frontier (ball (0 : ℂ) 1), ‖aux_sym_10745 g sf z‖ ≤ C := by
    intro z hz
    rw [hfr, mem_sphere, dist_zero_right] at hz
    have hs0 : sf z ≠ 0 := by
      have := h_step_46513 z hz; intro h0; rw [h0, norm_zero] at this; linarith
    rw [eq_of_complex_lem_848 hs0, norm_div]
    have h_step_5611 : ‖g z‖ ≤ M + n * ε * (1 / r) ^ (n - 1) := by
      have h1 : ‖g z‖ ≤ ‖φ z‖ + ‖P z‖ := norm_sub_le _ _
      have h2 := hM z hz.le
      have h3 : ‖P z‖ ≤ n * ε * (1 / r) ^ (n - 1) :=
        norm_le_of_complex_lem_28 φ hr hn (h_step_49444 z hz.le) h_step_21853
      linarith
    have aux_sym_2965 := h_step_46513 z hz
    rw [div_le_iff₀ (by linarith), hC]
    nlinarith [norm_nonneg (g z)]
  have h_step_47494 : s ∈ closure (ball (0 : ℂ) 1) := by
    rw [aux_sym_446, mem_closedBall, dist_zero_right]; linarith
  have hq := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h_step_7549 aux_sym_7917 h_step_47494
  have h_step_24246 : φ s = P s + sf s * aux_sym_10745 g sf s := by
    rw [eq_of_complex_lem_631 (h_step_28963 s)]; simp [hg]
  have hPs : ‖P s‖ ≤ n * ε * 1 := by
    refine norm_le_of_complex_lem_28 φ hr hn (fun m _ => ?_) h_step_21853
    exact pow_le_one₀ (by positivity) (by rw [div_le_one hr]; exact hs)
  have h_step_50951 : ‖sf s‖ ≤ 2 * r ^ n := by
    have h1 : ‖sf s‖ ≤ ‖s ^ n‖ + ‖(r : ℂ) ^ n‖ := norm_sub_le _ _
    rw [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    have : ‖s‖ ^ n ≤ r ^ n := pow_le_pow_left₀ (norm_nonneg _) hs n
    linarith
  have h_step_2030 : r ^ n * (1 / r) ^ (n - 1) = r := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, pow_succ, mul_comm (r ^ k) r, mul_assoc, ← mul_pow,
      mul_one_div_cancel hr.ne', one_pow, mul_one]
  have aux_sym_8200 : ‖sf s * aux_sym_10745 g sf s‖ ≤ 2 * r ^ n * C := by
    rw [norm_mul]; exact mul_le_mul h_step_50951 hq (norm_nonneg _) (by positivity)
  have aux_sym_4200 : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * r := by
    have : 2 * r ^ n * C = 4 * M * r ^ n + 4 * n * ε * (r ^ n * (1 / r) ^ (n - 1)) := by
      rw [hC]; ring
    rw [this, h_step_2030]
  rw [h_step_24246]
  have hfin : (n : ℝ) * ε + (4 * M * r ^ n + 4 * n * ε * r) ≤ 5 * n * ε + 4 * M * r ^ n := by
    have : 4 * (n : ℝ) * ε * r ≤ 4 * n * ε := by
      have h0 : 0 ≤ 4 * (n : ℝ) * ε := by positivity
      nlinarith
    linarith
  calc ‖P s + sf s * aux_sym_10745 g sf s‖ ≤ ‖P s‖ + ‖sf s * aux_sym_10745 g sf s‖ := norm_add_le _ _
    _ ≤ n * ε * 1 + 2 * r ^ n * C := add_le_add hPs aux_sym_8200
    _ ≤ 5 * n * ε + 4 * M * r ^ n := by rw [aux_sym_4200, mul_one]; exact hfin

end aux_sym_8266.aux_sym_6392.AuxNs6891

namespace aux_sym_8266.aux_sym_6392

theorem aux_lem_10881 : aux_sym_8266.aux_sym_6392.A.complexDerivDistDef_5 := aux_sym_8266.aux_sym_6392.AuxNs6891.aux_lem_26821

end aux_sym_8266.aux_sym_6392
