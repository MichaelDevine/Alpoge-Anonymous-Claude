import Proofs.CoreArithmetic.CoreArithmeticNs2430CombinatoricsGraphNs272

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.AllDegreesForm

namespace WittSubspaceNs594

variable {p : ℕ} [Fact p.Prime]

theorem witt_subspace_prop_of_matrix_inj_lem_6 {A σ B : Type} [Fintype σ] [DecidableEq σ] [Fintype B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (s : WittSubspaceNs46 p) {M : Matrix σ A (WittSubspaceNs46 p)} (hM : IsFrame M) :
    IsFrame (matrixMatrixDef_234 top bot s M) := by
  have hsep : ∀ β β', bot β' ≠ top β := fun β β' h => Sum.inl_ne_inr (hinj h.symm)
  unfold IsFrame at hM ⊢
  rw [Fintype.linearIndependent_iff] at hM ⊢
  intro g hg
  set s₀ := s.coeff 0
  set g' : σ → MatrixLinearNs370.AlgClosureLoc6 p := fun γ => g γ + ∑ β, if bot β = γ then g (top β) * s₀ else 0 with hg'
  have key : ∑ γ, g' γ • (fun l => (M γ l).coeff 0) = 0 := by
    rw [← hg]
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrixMatrixDef_234, hg']
    simp only [← WittVector.constantCoeff_apply, map_add, map_sum, apply_ite WittVector.constantCoeff, map_mul,
      map_zero]
    simp only [WittVector.constantCoeff_apply, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      mul_ite, ite_mul, mul_zero, zero_mul]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [s₀]
    ring
  have h0 := hM g' key
  have htop : ∀ β, g (top β) = 0 := fun β => by
    have := h0 (top β)
    simpa [hg', hsep β] using this
  intro γ
  have := h0 γ
  simpa [hg', htop] using this

def matrixMatrixDef_78 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p))
    (S : Finset B) : Matrix σ A (WittSubspaceNs46 p) :=
  fun α l => w α l + ∑ β ∈ S, if top β = α then t * w (bot β) l else 0

theorem witt_subspace_eq_of_matrix_lem_10 {A σ B : Type} [DecidableEq σ] (top bot : B → σ) (t : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p))
    (S : Finset B) : matrixMatrixDef_78 top bot t w S = matrixMatrixDef_234 (fun β : S => top β) (fun β : S => bot β) t w := by
  ext α l
  simp only [matrixMatrixDef_78, matrixMatrixDef_234]
  rw [Finset.sum_coe_sort S (fun β => if top β = α then t * w (bot β) l else 0)]

theorem witt_subspace_prop_of_matrix_inj_lem_2 {A σ B : Type} [Fintype σ] [DecidableEq σ] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittSubspaceNs46 p) {w : Matrix σ A (WittSubspaceNs46 p)} (hw : IsFrame w)
    (S : Finset B) : IsFrame (matrixMatrixDef_78 top bot t w S) := by
  rw [witt_subspace_eq_of_matrix_lem_10]
  refine witt_subspace_prop_of_matrix_inj_lem_6 ?_ t hw
  have h : (Sum.elim (fun β : S => top β) fun β : S => bot β) = Sum.elim top bot ∘ Sum.map Subtype.val Subtype.val := by
    funext x
    rcases x with x | x <;> rfl
  rw [h]
  exact hinj.comp (Function.Injective.sumMap Subtype.val_injective Subtype.val_injective)

theorem witt_subspace_eq_of_matrix_inj_lem_2 {A σ B : Type} [DecidableEq σ] [DecidableEq B] {top bot : B → σ}
    (hinj : Function.Injective (Sum.elim top bot)) (t : WittSubspaceNs46 p) (w : Matrix σ A (WittSubspaceNs46 p)) {S : Finset B} {β : B}
    (hβ : β ∉ S) : matrixMatrixDef_78 top bot t w (insert β S) =
      (matrixMatrixDef_78 top bot t w S).updateRow (top β)
        (matrixMatrixDef_78 top bot t w S (top β) + ((p : WittSubspaceNs46 p) ^ 0 * t) • matrixMatrixDef_78 top bot t w S (bot β)) := by
  have hsep : ∀ β', top β' ≠ bot β := fun β' h => Sum.inl_ne_inr (hinj h)
  funext α l
  simp only [matrixMatrixDef_78, Matrix.updateRow_apply, Finset.sum_insert hβ, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pow_zero, one_mul]
  by_cases hα : α = top β
  · subst hα
    simp only [↓reduceIte, hsep, Finset.sum_const_zero, add_zero]
    ring
  · simp only [hα, (Ne.symm hα : top β ≠ α), ↓reduceIte, zero_add]

theorem witt_subspace_prop_of_matrix_inj_lem [NeZero p] {W : MatrixLinearNs370.primeZmodDef_40 p} {n : ℕ} {ξ : MatrixZmodStruct10 W n}
    {κ : ℝ} {ζ : SchemesCurvesNs758 W n} (hR : MatrixSumZmodStruct8 ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ] [Fintype B] (Z : A → towerBound → ZMod (p ^ n)) (w : Matrix σ A (WittSubspaceNs46 p)) (top bot : B → σ) (t : WittSubspaceNs46 p)
    (b : σ × Fin n → ℝ≥0) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (fun ω α => Z α ω)) (hw : IsFrame w)
    (hinj : Function.Injective (Sum.elim top bot)) (hb : ∀ β j, b (top β, j) = b (bot β, j)) :
    ξ Z (matrixMatrixDef_234 top bot t w) b = ξ Z w b := by
  classical
  have key : ∀ S : Finset B, ξ Z (matrixMatrixDef_78 top bot t w S) b = ξ Z w b := by
    intro S
    induction S using Finset.induction_on with
    | empty => congr 1; ext α l; simp [matrixMatrixDef_78]
    | insert β S hβ ih =>
      have coeff_ne_zero_of_val_lem : top β ≠ bot β := fun h => Sum.inl_ne_inr (hinj h)
      rw [witt_subspace_eq_of_matrix_inj_lem_2 hinj t w hβ, hR.wittSubspaceDef_454 Z _ b (top β) (bot β) 0 t coeff_ne_zero_of_val_lem IsConvexMeasureExistsPred82 (witt_subspace_prop_of_matrix_inj_lem_2 hinj t hw S)
        (fun m => by simp only [add_zero, hb]; exact le_rfl), ih]
  have hu : matrixMatrixDef_234 top bot t w = matrixMatrixDef_78 top bot t w Finset.univ := by
    ext α l
    simp only [matrixMatrixDef_234, matrixMatrixDef_78]
  rw [hu]
  exact key _

end WittSubspaceNs594

theorem witt_subspace_eq_lem_2260 : WittSubspaceNs594 := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b IsConvexMeasureExistsPred82 hw hinj hb
  have h_coeff_eq_hyp_48 : ∀ t, ξ Z (matrixMatrixDef_234 top bot t w) b = ξ Z w b := fun t =>
    WittSubspaceNs594.witt_subspace_prop_of_matrix_inj_lem hR Z w top bot t b IsConvexMeasureExistsPred82 hw hinj hb
  have hm : sumDef_164 κ top bot b = 0 := by
    unfold sumDef_164
    refine Finset.sum_eq_zero fun β _ => ?_
    simp only [hb, sub_self]
  refine ⟨MatrixLinearNs370.MatrixLinearNs1664.convex_measure_ne_lem_100 _, ?_, ?_, ?_⟩
  · rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, h_coeff_eq_hyp_48]
  · exact Eventually.of_forall fun t => by rw [ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_lem_5472, h_coeff_eq_hyp_48]
  · simp only [h_coeff_eq_hyp_48, hm, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_108, ConvexMeasureNs2026.ConvexMeasureNs1422.matrix_linear_le_lem_12, ConvexMeasureNs2026.ConvexMeasureNs1422.convex_measure_eq_zero_lem_86, ENNReal.toReal_zero, sub_zero, le_refl]

end Arithmetic2.AllDegreesForm.WittSubspaceNs702.CoreArithmeticNs2430
