module
public import Proofs.MatrixLinear.CurveReductionMatrixLinearLePart6
import all Proofs.MatrixLinear.CurveReductionFieldSumEqMatrix

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction
open Arithmetic2.V.EffectiveForm NumberField Matrix

variable {F : Type} [Field F] [NumberField F] {J : ℝ} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ}
  {m n : Type*} [Finite m] [Fintype n]
include hG

theorem submodule_iff_of_matrix_card_lem {A : Matrix m n F} (hn : Nat.card n ≤ G^[i] b)
    (hA : ∀ k l, (coreArithmeticDef_1356 F J).size (A k l) ≤ G^[i] b) :
    ∃ z : n → n → F, (∀ a l, (coreArithmeticDef_1356 F J).size (z a l) ≤ G^[i + 7] b) ∧
      ∀ c, A *ᵥ c = 0 ↔ c ∈ Submodule.span F (Set.range z) := by
  classical
  obtain ⟨t, hli, hcol⟩ := matrix_linear_eq_of_lin_indep_matrix_lem_12 A
  set B := A.submatrix id ((↑) : t → n)
  have ht : Nat.card t ≤ G^[i] b := by
    refine le_trans ?_ hn
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Finset.card_le_univ t
  have hB : ∀ k l, (coreArithmeticDef_1356 F J).size (B k l) ≤ G^[i] b := fun k l => hA k l
  choose y hy using hcol
  have h_step_hyp_47216 : ∀ a l, (coreArithmeticDef_1356 F J).size (y a l) ≤ G^[i + 5] b := fun a l =>
    matrix_linear_le_of_lin_indep_matrix_lem_2 hG ht hB (fun k => hA k a) hli (hy a) l
  refine ⟨fun a => Pi.single a 1 - IsWittSubspaceLtPred40 t (y a), fun a l => ?_, fun x => ?_⟩
  · have h1 : (coreArithmeticDef_1356 F J).size ((Pi.single a (1 : F) : n → F) l) ≤ G^[i + 5] b := by
      by_cases hl : l = a
      · subst hl
        simp
      · simp [hl]
    have h2 : (coreArithmeticDef_1356 F J).size (IsWittSubspaceLtPred40 t (y a) l) ≤ G^[i + 5] b := by
      by_cases hl : l ∈ t
      · simpa [IsWittSubspaceLtPred40, hl] using h_step_hyp_47216 a ⟨l, hl⟩
      · simp [IsWittSubspaceLtPred40, hl]
    exact hG.up ((coreArithmeticDef_1356 F J).combinatorics_graph_le_lem_32 hG h1 h2) (by omega)
  constructor
  · intro hx
    have h0 : ∑ a, x a • y a = 0 := mulVec_injective_iff.mpr hli (by
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero, ← hx, sum_eq_of_matrix_lem_178 A]
      simp [Matrix.mulVec_smul, hy])
    have he : ∑ a, x a • IsWittSubspaceLtPred40 t (y a) = 0 := by
      funext k
      by_cases hk : k ∈ t
      · simpa [IsWittSubspaceLtPred40, hk, Finset.sum_apply] using congr_fun h0 ⟨k, hk⟩
      · simp [IsWittSubspaceLtPred40, hk]
    have hx' : x = ∑ a, x a • (Pi.single a 1 - IsWittSubspaceLtPred40 t (y a)) := by
      simp only [smul_sub, Finset.sum_sub_distrib, he, sub_zero]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hx']
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · intro hx
    have hle : Submodule.span F (Set.range fun a => (Pi.single a 1 - IsWittSubspaceLtPred40 t (y a) : n → F)) ≤
        LinearMap.ker A.mulVecLin := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      simp [Matrix.mulVec_sub, matrix_linear_eq_of_matrix_lem_230, hy, B]
    simpa using hle hx

end Arithmetic2.CurveReduction
