import Proofs.ArtinGalois.MatrixLinearNs748ArtinGaloisNs2550
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.ConvexMeasureNs2008
open Matrix Complex OptimalSubvarieties.MatrixLinearNs1842 OptimalSubvarieties.MatrixLinearNs748

theorem log_height_abs_eq_lem_4 {k : AlgClosureLoc10} [NumberField k] (x : k) (t : ℤ) :
    Height.logHeight₁ (x ^ t) = |(t : ℝ)| * Height.logHeight₁ x := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Height.logHeight₁_pow]; simp
  · rw [_root_.zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow]; simp

theorem log_height_eq_zero_lem_18 {k : AlgClosureLoc10} [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem log_height_finrank_le_lem_68 (h0 : CardStruct) {k : AlgClosureLoc10} [NumberField k] (b : k) (X : ℝ) (hb : absDef_560 ![1, (b : ℂ)] ≤ X) :
    Height.logHeight₁ b ≤ 4 * X * Module.finrank ℚ k := by
  let complexAnalyticDef_38 : Fin 2 → k := ![1, b]
  let v2 : Fin 2 → ℂ := ![1, (b : ℂ)]
  have hw : ∀ q, ((complexAnalyticDef_38 q : k) : ℂ) = v2 q := fun q => by fin_cases q <;> simp [complexAnalyticDef_38, v2]
  let y : Fin 2 × Fin 2 → k := fun p => complexAnalyticDef_38 p.1 / complexAnalyticDef_38 p.2
  have matrix_linear_eq_lem_4296 : v2 ≠ 0 := fun h => by simpa [v2] using congrFun h 0
  have hy : ∀ p, ((y p : k) : ℂ) = IsMvpolyPolyCoeffNeZeroPred v2 p := fun p => by
    have := map_div₀ k.val (complexAnalyticDef_38 p.1) (complexAnalyticDef_38 p.2)
    simp only [IntermediateField.coe_val] at this
    simp only [y, IsMvpolyPolyCoeffNeZeroPred, this, hw]
  have h2 := ((h0.1 (Fin 2) v2).2.2.2 k y matrix_linear_eq_lem_4296 hy).2
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hs : Height.logHeight₁ b ≤ ∑ p, Height.logHeight₁ (y p) := by
    have e : y (1, 0) = b := by simp [y, complexAnalyticDef_38]
    rw [← e]
    exact Finset.single_le_sum (f := fun p => Height.logHeight₁ (y p))
      (fun p _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ _)
  have h3 : ∑ p, Height.logHeight₁ (y p) ≤ 4 * absDef_560 v2 * Module.finrank ℚ k := by
    have e : ht y * Module.finrank ℚ k = ∑ p, Height.logHeight₁ (y p) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [← e]
    have : ht y ≤ 4 * absDef_560 v2 := by
      have h5 := h2
      simp only [Fintype.card_fin] at h5
      norm_num at h5
      linarith
    exact mul_le_mul_of_nonneg_right this hd.le
  have h4 : 4 * absDef_560 v2 * Module.finrank ℚ k ≤ 4 * X * Module.finrank ℚ k :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

theorem artin_galois_eq_lem_7702 : CardStruct → MvpolyPolyStruct108 → IsLogHeightFinrankExistsPred10 → IsFinrankMatrixExistsPred4 := by
  intro h0 h_step_hyp_28308 h_step_hyp_60302 r
  obtain ⟨matrixDef_284, hR⟩ := h_step_hyp_28308 r
  obtain ⟨cont_deriv_norm_eq_lem_4, hD⟩ := h_step_hyp_60302
  refine ⟨(5 + cont_deriv_norm_eq_lem_4) * matrixDef_284 + cont_deriv_norm_eq_lem_4, ?_⟩
  intro k _ X z hX hz
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := core_arithmetic_eq_lem_3242.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨MatrixLinearNs2372.ex (z j), (hz j).1⟩
  have h_ne_zero_hyp_1696 : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have h_ne_zero_hyp_398 : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h_ne_zero_hyp_1696 j)
  have h_lt_hyp_468 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have h_step_hyp_11012 : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, MatrixLinearNs2372.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [MatrixLinearNs2372.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← h_step_hyp_11012 b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + cont_deriv_norm_eq_lem_4) with hX'
  have h_le_hyp_1198 : 1 ≤ X' := one_le_pow₀ hX2
  have h_step_hyp_4246 : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (h_ne_zero_hyp_1696 j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [h_step_hyp_4246]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, log_height_abs_eq_lem_4]
  have h_step_hyp_33510 : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := log_height_finrank_le_lem_68 h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have h_step_hyp_19662 : ((Module.finrank ℚ k : ℝ) + 2) ^ cont_deriv_norm_eq_lem_4 ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) cont_deriv_norm_eq_lem_4).trans (pow_le_pow_right₀ hX2 (by omega))
  have val_fld_2332 : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (h_ne_zero_hyp_398 a) (by
      have := mul_le_mul_of_nonneg_left h_step_hyp_19662 (h_lt_hyp_468 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact log_height_eq_zero_lem_18 he0.ne' he
  have h_le_hyp_11368 : (X' + 1) ^ matrixDef_284 ≤ (X + 2) ^ ((5 + cont_deriv_norm_eq_lem_4) * matrixDef_284 + cont_deriv_norm_eq_lem_4) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + cont_deriv_norm_eq_lem_4) := by
      have : (X + 2) ^ (5 + cont_deriv_norm_eq_lem_4) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ matrixDef_284 ≤ ((X + 2) ^ (5 + cont_deriv_norm_eq_lem_4)) ^ matrixDef_284 := pow_le_pow_left₀ (by linarith) a1 matrixDef_284
      _ = (X + 2) ^ ((5 + cont_deriv_norm_eq_lem_4) * matrixDef_284) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have core_arithmetic_le_lem_1142 : ν n = 0 := by
    obtain ⟨e, a, he, h_dvd_hyp_70⟩ := hn
    have h1 := congrFun h_dvd_hyp_70 ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact log_height_eq_zero_lem_18 he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' h_le_hyp_1198 hsub hhom h_step_hyp_33510 val_fld_2332 n core_arithmetic_le_lem_1142
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨polynomial_rings_eq_lem_496, h_ne_zero_hyp_1932⟩
  refine ⟨fun j => (h_ne_zero_hyp_1932 j).trans h_le_hyp_11368, ?_⟩
  obtain ⟨e, he0, h_step_hyp_48370, he⟩ := hD k (pr b) (h_ne_zero_hyp_398 b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from polynomial_rings_eq_lem_496, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ cont_deriv_norm_eq_lem_4 := by exact_mod_cast h_step_hyp_48370
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     cont_deriv_norm_eq_lem_4).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm

end OptimalSubvarieties.ConvexMeasureNs2008
