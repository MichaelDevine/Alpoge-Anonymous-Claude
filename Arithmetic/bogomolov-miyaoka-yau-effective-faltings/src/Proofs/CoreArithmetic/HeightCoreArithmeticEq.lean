import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_18452 : IsMatrixLinearEqPred1406 := by
  intro cl al matrix_linear_le_lem_2338 bu co mvpoly_poly_ideal_eq_zero_lem_10 core_arithmetic_eq_lem_4108 matrix_linear_eq_lem_6526 L Ω F _ _ _ _ _ _ t ht hg C x
  choose S M hM hB _ using matrix_linear_le_lem_2338 L Ω F t ht hg C
  set μ : ArtinGaloisDefsNs6 L t → ℝ≥0 := fun b => diff_deriv_sum_eq_lem_2 (M b) C.X b.1 x
  have mvpoly_poly_ideal_exists_lem_42 : ∀ b : ArtinGaloisDefsNs6 L t, ∀ n ≥ (1 : ℤ), ∀ j : ℕ, ∀ q ∈ C.X.R n 0, x.suppSumProdDef (j - n * C.X.K x) q →
      b.1 (coeff_eq_lem_6 C.X n x.polynomial_rings_exists_lem_18 x j q) * μ b ^ (n + j) ≤ IsAbsExistsPred188 C.X n b.1 q := fun b =>
    mvpoly_poly_ideal_eq_zero_lem_10 L Ω F t ht hg C.X b (S b) (M b) (hM b) x
  have hunit : ∀ b : ArtinGaloisDefsNs6 L t, ∃ s ∈ C.X.R 3 0, IsAbsExistsPred188 C.X 3 b.1 s ≤ 1 ∧
      b.1 (coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s) * μ b ^ 3 = 1 := fun b =>
    core_arithmetic_eq_lem_4108 L Ω F t ht hg C.X b (S b) (M b) (hM b) (hB b) x
  refine ⟨integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (μ b), μ, fun b => ⟨mvpoly_poly_ideal_exists_lem_42 b, hunit b⟩, ?_, rfl⟩
  by_cases coeff_ne_zero_of_val_lem : Nonempty (ArtinGaloisDefsNs6 L t)
  swap
  · exact ⟨⟨⟨⊥, inferInstance⟩, fun b => (coeff_ne_zero_of_val_lem ⟨b⟩).elim⟩,
      ⟨1, one_ne_zero, fun b => (coeff_ne_zero_of_val_lem ⟨b⟩).elim⟩⟩
  obtain ⟨b₀⟩ := coeff_ne_zero_of_val_lem
  have coreArithmeticDef_1500 : x.nat_deg_exists_lem x.polynomial_rings_exists_lem_18 = 1 := x.matrix_linear_exists_lem_1188 cl.val_fld_3306
  obtain ⟨matrix_linear_le_lem_250, supp_deg_mem_lem, -⟩ := co Ω F C.X x x.polynomial_rings_exists_lem_18 coreArithmeticDef_1500
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 q
      map_add' := fun q q' => by simp only [coeff_eq_lem_6, add_div]; exact matrix_linear_le_lem_250 0 _ _
      map_smul' := fun c q => by simp only [coeff_eq_lem_6, smul_div_assoc, RingHom.id_apply, smul_eq_mul]; exact supp_deg_mem_lem 0 c _ }
  have h_step_hyp_11710 : ∀ b : ArtinGaloisDefsNs6 L t, ∀ s, b.1 (coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s) * μ b ^ 3 = 1 →
      coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s ≠ 0 ∧ μ b ^ 3 ≠ 0 := fun b s he =>
    ⟨fun h0 => by rw [h0, map_zero, zero_mul] at he; exact zero_ne_one he,
      fun h0 => by rw [h0, mul_zero] at he; exact zero_ne_one he⟩
  have h_step_hyp_55422 : ConvexMeasureNs18 fun b => matrixLinearDef_900 (μ b ^ 3) := by
    refine (matrix_linear_eq_lem_6526 L Ω t ht F (C.ν 3) (C.X.R 3 0) l (fun b => μ b ^ 3) (bu L Ω F t ht hg C 3 (by norm_num)).1
      ?_ ?_).1 fun b => ⟨fun v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
    · obtain ⟨s, hs, -, he⟩ := hunit b₀
      exact ⟨s, hs, (h_step_hyp_11710 b₀ s he).1⟩
    · intro b
      obtain ⟨s, -, -, he⟩ := hunit b
      exact (h_step_hyp_11710 b s he).2
    · have IsSumExistsPred28 : x.suppSumProdDef (((0 : ℕ) : ℤ) - 3 * C.X.K x) v := by
        have := (cl.val_fld_2362 Ω F (3 • C.X.K + 0) v).1 core_arithmetic_eq_lem_15176 x
        simpa using this
      have h := mvpoly_poly_ideal_exists_lem_42 b 3 (by norm_num) 0 v core_arithmetic_eq_lem_15176 IsSumExistsPred28
      simp only [Nat.cast_zero, add_zero, zpow_ofNat] at h
      exact h
    · obtain ⟨s, hs, hn, he⟩ := hunit b
      refine ⟨s, hs, (h_step_hyp_11710 b s he).1, ?_⟩
      show IsAbsExistsPred188 C.X 3 b.1 s ≤ b.1 (coeff_eq_lem_6 C.X 3 x.polynomial_rings_exists_lem_18 x 0 s) * μ b ^ 3
      rw [he]
      exact hn
  have h := (al.mean L Ω t ht).map₂ (fun u _ => u / 3) _ _ (zero_div 3) h_step_hyp_55422 h_step_hyp_55422
  convert h using 2 with b
  rw [card_eq_lem_550]
  push_cast
  ring

end Arithmetic2.CoreArithmeticNs3662.Height
