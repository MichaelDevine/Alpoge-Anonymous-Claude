module
public import Proofs.CoreArithmetic.CurveReductionPointCoreArithmeticLt
public import Proofs.WittSubspace.CurveReductionMatrixExistsLinPart2

@[expose] public section

noncomputable section

open Module NumberField IsDedekindDomain AbcStatement
open Arithmetic2.V.EffectiveForm

namespace Arithmetic2.CurveReduction

variable {G : ℕ → ℕ} {i b : ℕ} {F : Type} [Field F] [NumberField F] {J : ℝ}

theorem matrix_exists_of_lin_indep_lem_4 (hG : CoreArithmeticNs3170 G) {ι : Type} [Finite ι] {m : ℕ} {A : Matrix ι (Fin m) F}
    (hm : m ≤ G^[i] b) (hA : LinearIndependent F A.col) (hsize : ∀ e a, (coreArithmeticDef_1356 F J).size (A e a) ≤ G^[i] b) :
    ∃ (I : Fin m → ι) (M : Matrix (Fin m) (Fin m) F), M * A.submatrix I id = 1 ∧
      ∀ a c, (coreArithmeticDef_1356 F J).size (M a c) ≤ G^[i + 5] b := by
  classical
  obtain ⟨I, hI⟩ := matrix_det_ne_zero_of_sum_lem_12 A hA
  set B := A.submatrix I id
  have diff_det_eq_of_matrix_lem_6 : IsUnit B.det := isUnit_iff_ne_zero.2 hI
  have hcard : Nat.card (Fin m) ≤ G^[i] b := hG.card_le_lem_784 hm
  have hB : ∀ k l, (coreArithmeticDef_1356 F J).size (B k l) ≤ G^[i] b := fun k l => hsize _ _
  refine ⟨I, B⁻¹, B.nonsing_inv_mul diff_det_eq_of_matrix_lem_6, fun a c => ?_⟩
  have hM : B⁻¹ a c = B.adjugate a c / B.det := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [hM]
  refine (core_arithmetic_le_lem_986 _ _).trans (hG.up (hG.log_le_lem_14 ?_ ?_) (show i + 3 + 1 ≤ i + 5 by omega))
  · exact (coreArithmeticDef_1356 F J).combinatorics_graph_le_of_matrix_card_lem_2 hG hcard hB a c
  · exact (coreArithmeticDef_1356 F J).det_card_le_of_matrix_lem hG hcard hB

theorem prime_spectrum_inf_place_le_of_finrank_card_lem (hG : CoreArithmeticNs3170 G) {α : Type} [Finite α] (y : α → F) (hd : finrank ℚ F ≤ G^[i] b)
    (hα : Nat.card α ≤ G^[i] b) (hy : ∀ a, (coreArithmeticDef_1356 F J).size (y a) ≤ G^[i] b) :
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ (G^[i + 5] b : ℕ) * max 1 J ∧
      (∀ (l : HeightOneSpectrum (𝓞 F)) a, l.valuation F (N * y a) ≤ 1) ∧
      ∀ (v : InfinitePlace F) a, v (y a) ≤ N := by
  classical
  let := Fintype.ofFinite α
  have hs : (1 : ℝ) ≤ max 1 J := le_max_left _ _
  have hH : (0 : ℝ) ≤ (G^[i] b : ℕ) * max 1 J := by positivity
  obtain ⟨N, hN, diff_on_diff_exists_lem_8, zmodDef_48, hinf⟩ :=
    prime_spectrum_inf_place_finrank_le_lem y hH fun a => core_arithmetic_iff_lem_228.mp (hy a)
  refine ⟨N, hN, diff_on_diff_exists_lem_8.trans ?_, zmodDef_48, hinf⟩
  have hc : Fintype.card α + 1 ≤ G^[i + 1] b := hG.combinatorics_graph_le_lem_26 (by rwa [← Nat.card_eq_fintype_card])
  have h1 : finrank ℚ F * (Fintype.card α + 1) ≤ G^[i + 2] b := hG.tensor_liouville_le_lem_8 (hG.up hd (by omega)) hc
  have h2 : finrank ℚ F * (Fintype.card α + 1) * G^[i] b ≤ G^[i + 3] b :=
    hG.tensor_liouville_le_lem_8 h1 (hG.up le_rfl (by omega))
  have hK : ((finrank ℚ F * (Fintype.card α + 1) * G^[i] b + 1 : ℕ) : ℝ) ≤ (G^[i + 5] b : ℕ) := by
    exact_mod_cast hG.up (hG.combinatorics_graph_le_lem_26 h2) (by omega)
  push_cast at hK
  calc _ ≤ ((finrank ℚ F : ℝ) * (Fintype.card α + 1) * (G^[i] b : ℕ) + 1) * max 1 J := by nlinarith
    _ ≤ (G^[i + 5] b : ℕ) * max 1 J := mul_le_mul_of_nonneg_right hK (by linarith)

end Arithmetic2.CurveReduction
