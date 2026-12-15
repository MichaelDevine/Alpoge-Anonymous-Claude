import Proofs.CoreArithmetic.HeightMatrixLinearIff

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86 CoreArithmeticNs778
open scoped NNReal Classical

theorem abelian_heights_le_lem_782 : MatrixLinearNs1966 := by
  intro hC hA hB h_eq_hyp_8192 hL L Ω F _ _ _ _ _ _ t ht hg C x h hh E hE
  obtain ⟨μ, hμ, h_step_hyp_52034, rfl⟩ := hh
  have hM := hA.mean L Ω t ht
  have h_eq_hyp_986 := hA.degree L Ω t ht F F F
  have hg2 : (2 : ℤ) ≤ genus Ω F := by exact_mod_cast hg
  have h_step_hyp_10822 : 0 ≤ E x := Finsupp.le_def.mp hE x
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 + E.deg_ne_lem.natAbs + 2 * genus Ω F := ⟨_, rfl⟩
  have IsPolyCoeffNatDegLePred6 : ∀ m ≥ N, 2 * (genus Ω F : ℤ) ≤ (m • C.X.K + -E).deg_ne_lem := by
    intro m hm
    rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, SchemesCurvesNs8.matrix_linear_eq_lem_5160, hC.val_fld_2456 Ω F C.X]
    have : E.deg_ne_lem ≤ (E.deg_ne_lem.natAbs : ℤ) := Int.le_natAbs
    nlinarith
  choose u hu hl using fun r : ℕ => core_arithmetic_exists_lem_1164 hC h_eq_hyp_8192 C.X x (N + r) E (IsPolyCoeffNatDegLePred6 _ (by omega))
  refine ⟨∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (μ b)) - submoduleDef_186 (C.ν (N + r)) (u r)|,
    N, fun n hn => ?_⟩
  obtain ⟨r, j, hr, rfl⟩ : ∃ r j : ℕ, r < 3 ∧ n = N + r + 3 * j :=
    ⟨((n - N) % 3).toNat, ((n - N) / 3).toNat, by omega, by omega⟩
  have hc : ((N + r : ℤ) : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (μ b)) - submoduleDef_186 (C.ν (N + r)) (u r) ≤
      ∑ r ∈ Finset.range 3, |((N + r : ℤ) : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (μ b)) - submoduleDef_186 (C.ν (N + r)) (u r)| :=
    (le_abs_self _).trans (Finset.single_le_sum
      (f := fun r : ℕ => |((N + r : ℤ) : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (μ b)) - submoduleDef_186 (C.ν (N + r)) (u r)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr hr))
  have complex_analytic_ne_zero_lem_68 := hu r
  have matrix_linear_eq_zero_lem_1486 := hl r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, m = N + r := ⟨_, rfl⟩
  rw [← hm] at hc complex_analytic_ne_zero_lem_68 matrix_linear_eq_zero_lem_1486 ⊢
  obtain ⟨a, ha⟩ : ∃ a, a = coeff_eq_lem_6 C.X m x.polynomial_rings_exists_lem_18 x (E x) (u r) := ⟨_, rfl⟩
  rw [← ha] at matrix_linear_eq_zero_lem_1486
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have hu0 : u r ∈ C.X.R m 0 := core_arithmetic_le_lem_5626 hC C.X m hE complex_analytic_ne_zero_lem_68
  obtain ⟨lm, hlm⟩ := core_arithmetic_eq_lem_3018 hC h_eq_hyp_8192 C.X x m (E x)
  have h_ne_zero_hyp_446 : u r ≠ 0 := fun h0 => matrix_linear_eq_zero_lem_1486 (by rw [ha, ← hlm, h0, map_zero])
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, hs⟩ := (hμ b).unit
    rw [hb] at hs
    simp at hs
  have hba : ∀ b : ArtinGaloisDefsNs6 L t, b.1 a ≠ 0 := fun b => (map_ne_zero b.1).mpr matrix_linear_eq_zero_lem_1486
  have h_lt_hyp_468 : ∀ b, C.ν m b (u r) ≠ 0 := by
    intro b h0
    have mvpoly_poly_ideal_exists_lem_42 := (hμ b).upper m (by omega) (E x).toNat (u r) hu0 (by
      rw [Int.toNat_of_nonneg h_step_hyp_10822]
      exact (core_arithmetic_iff_lem_1052 (by simp; ring)).mp (((matrix_linear_iff_lem_1026 hC C.X m (-E) (u r)).mp complex_analytic_ne_zero_lem_68) x))
    rw [Int.toNat_of_nonneg h_step_hyp_10822, ← ha] at mvpoly_poly_ideal_exists_lem_42
    change _ ≤ C.ν m b (u r) at mvpoly_poly_ideal_exists_lem_42
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero] at mvpoly_poly_ideal_exists_lem_42
    rcases mvpoly_poly_ideal_exists_lem_42 with h1 | h1
    · exact hba b h1
    · exact zpow_ne_zero _ (hμ0 b) h1
  obtain ⟨φ, hφ⟩ : ∃ φ : ArtinGaloisDefsNs6 L t → ℝ≥0, φ = fun b => C.ν m b (u r) * (μ b ^ 3) ^ j * (b.1 a)⁻¹ :=
    ⟨_, rfl⟩
  have h_ne_zero_hyp_34 : ∀ b, φ b ≠ 0 := fun b => by
    rw [hφ]
    exact mul_ne_zero (mul_ne_zero (h_lt_hyp_468 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b))
  have h_eq_hyp_5706 : (fun b => matrixLinearDef_900 (φ b)) =
      fun b => matrixLinearDef_900 (C.ν m b (u r)) + (3 * j : ℝ) * matrixLinearDef_900 (μ b) + (-1) * matrixLinearDef_900 (b.1 a) := by
    funext b
    rw [hφ, artin_galois_le_lem_1172 (mul_ne_zero (h_lt_hyp_468 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b)))) (inv_ne_zero (hba b)),
      artin_galois_le_lem_1172 (h_lt_hyp_468 b) (pow_ne_zero _ (pow_ne_zero _ (hμ0 b))), card_eq_lem_550, card_eq_lem_550, log_le_lem_40]
    push_cast
    ring
  have coreArithmeticDef_2880 : ConvexMeasureNs18 fun b => matrixLinearDef_900 (C.ν m b (u r)) :=
    (h_eq_hyp_986.line (C.ν m) (C.X.R m 0) (u r) (hB L Ω F t ht hg C m matrix_linear_eq_zero_lem_508).1 hu0 h_ne_zero_hyp_446).1
  have artin_galois_le_lem_508 := (hM.product a matrix_linear_eq_zero_lem_1486).1
  have sM : ConvexMeasureNs18 ((3 * j : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (μ b)) :=
    hM.map₂ (fun p _ => (3 * j : ℝ) * p) _ _ (by simp) h_step_hyp_52034 h_step_hyp_52034
  have h_step_hyp_24746 : ConvexMeasureNs18 ((-1 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a)) :=
    hM.map₂ (fun p _ => (-1) * p) _ _ (by simp) artin_galois_le_lem_508 artin_galois_le_lem_508
  have h_step_hyp_19044 : ConvexMeasureNs18 ((fun b => matrixLinearDef_900 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (μ b)) :=
    hM.map₂ (· + ·) _ _ (by simp) coreArithmeticDef_2880 sM
  have h_step_hyp_38766 : (fun b => matrixLinearDef_900 (φ b)) = ((fun b => matrixLinearDef_900 (C.ν m b (u r))) + (3 * j : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (μ b)) +
      (-1 : ℝ) • fun b : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 (b.1 a) := by
    rw [h_eq_hyp_5706]
    funext b
    simp [smul_eq_mul]
  have h_mem_hyp_3732 : ConvexMeasureNs18 fun b => matrixLinearDef_900 (φ b) := by
    rw [h_step_hyp_38766]
    exact hM.map₂ (· + ·) _ _ (by simp) h_step_hyp_19044 h_step_hyp_24746
  have h_eq_hyp_8354 : integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (φ b)) = submoduleDef_186 (C.ν m) (u r) + (3 * j : ℝ) * integrable_integral_eq_of_tendsto_lem (fun b => matrixLinearDef_900 (μ b)) := by
    rw [h_step_hyp_38766, hM.val_fld_2324.add _ _ h_step_hyp_19044 h_step_hyp_24746, hM.val_fld_2324.add _ _ coreArithmeticDef_2880 sM, hM.val_fld_2324.smul _ _ h_step_hyp_52034,
      hM.val_fld_2324.smul _ _ artin_galois_le_lem_508, (hM.product a matrix_linear_eq_zero_lem_1486).2]
    simp [submoduleDef_186]
  obtain ⟨l, hlq⟩ := core_arithmetic_eq_lem_3018 hC h_eq_hyp_8192 C.X x (m + 3 * j) (E x)
  have h_step_hyp_14672 : ∀ b : ArtinGaloisDefsNs6 L t, ∀ n ≥ (2 : ℤ), ∀ q ∈ C.X.R n 0, ∀ q' ∈ C.X.R 3 0,
      C.ν (n + 3) b (q * q') ≤ C.ν n b q * C.ν 3 b q' := fun b n hn q hq q' hq' =>
    ((hB L Ω F t ht hg C n hn).2.2.2.2 3 (by norm_num) b q hq q' hq').1
  have hwit : ∀ b : ArtinGaloisDefsNs6 L t, ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 ∧
      C.ν (m + 3 * j) b v ≤ b.1 (l v) * φ b := by
    intro b
    obtain ⟨s, hs, hs1, hsμ⟩ := (hμ b).unit
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := coeff_eq_zero_lem_296 hC h_eq_hyp_8192 C.X x (fun n q => C.ν n b q) (h_step_hyp_14672 b) matrix_linear_eq_zero_lem_508 hE complex_analytic_ne_zero_lem_68 hs j
    rw [← ha] at linear_recurrence_eq_lem_500
    have hcs : b.1 (coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s) ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hsμ
      exact zero_ne_one hsμ
    refine ⟨u r * s ^ j, linear_recurrence_eq_lem_486, ?_, ?_⟩
    · rw [hlq, linear_recurrence_eq_lem_500]
      exact mul_ne_zero matrix_linear_eq_zero_lem_1486 (pow_ne_zero _ fun h0 => hcs (by rw [h0, map_zero]))
    · rw [hlq, linear_recurrence_eq_lem_500]
      have e1 : b.1 a * (b.1 a)⁻¹ = 1 := mul_inv_cancel₀ (hba b)
      calc C.ν (m + 3 * j) b (u r * s ^ j) ≤ C.ν m b (u r) * C.ν 3 b s ^ j := linear_recurrence_eq_lem_320
        _ ≤ C.ν m b (u r) := mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le hs1)
        _ = C.ν m b (u r) * (b.1 (coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s) * μ b ^ 3) ^ j * (b.1 a * (b.1 a)⁻¹) := by
          rw [hsμ, one_pow, mul_one, e1, mul_one]
        _ = b.1 (a * coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s ^ j) * φ b := by
          rw [hφ, map_mul, map_pow]
          ring
  have h_eq_hyp_3388 := h_eq_hyp_986.sub (C.ν (m + 3 * j)) _ _ (hB L Ω F t ht hg C (m + 3 * j) (by omega)).1 (core_arithmetic_le_lem_5626 hC C.X _ hE)
  have hex : ∃ v ∈ C.X.R (m + 3 * j) (-E), l v ≠ 0 := by
    obtain ⟨v, core_arithmetic_eq_lem_15176, hv'⟩ := core_arithmetic_exists_lem_1164 hC h_eq_hyp_8192 C.X x (m + 3 * j) E (IsPolyCoeffNatDegLePred6 _ (by omega))
    exact ⟨v, core_arithmetic_eq_lem_15176, by rw [hlq]; exact hv'⟩
  have key := ((hL L Ω t ht F (C.ν (m + 3 * j)) _ l φ h_eq_hyp_3388 hex h_ne_zero_hyp_34).2 h_mem_hyp_3732).2 hwit
  have det_exists_lem_30 : C.X.R (m + 3 * j) (-E) ⊓ LinearMap.ker l = C.X.R (m + 3 * j) (-(E + Finsupp.single x 1)) := by
    ext q
    rw [Submodule.mem_inf, LinearMap.mem_ker, hlq, core_arithmetic_iff_lem_252 hC h_eq_hyp_8192]
  rw [det_exists_lem_30, h_eq_hyp_8354] at key
  unfold matrix_linear_le_lem_12
  push_cast at hc ⊢
  linarith

end Arithmetic2.CoreArithmeticNs3662.Height
