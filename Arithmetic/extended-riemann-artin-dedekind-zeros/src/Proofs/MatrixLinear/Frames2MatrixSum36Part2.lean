module

public import Proofs.WittSubspace.Frames2WittSubspaceNs1136Part2
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmeticEqPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (PolynomialRingsNs74 MatrixLinearExpansionNs artin_galois_eq_lem_1890)
open PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearNs1134 convex_measure_prop_of_surj_lem_8)

namespace MatrixLinearNs1096

def matrixSumDef_36 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_eq_lem_1560 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixSumDef_36 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixSumDef_36]

theorem matrix_linear_eq_of_matrix_lem_1202 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixSumDef_36 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixSumDef_36]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixSumDef_36, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem matrix_linear_prop_of_matrix_lem_16 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (WittSubspaceNs46 p)} (hM : IsFrame M) : IsFrame (M * (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (MatrixLinearNs370.AlgClosureLoc6 p) (MatrixLinearNs370.AlgClosureLoc6 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, matrix_linear_eq_of_matrix_lem_1202]
  rw [h]
  exact hM

theorem witt_subspace_prop_of_matrix_det_lem_4 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (WittSubspaceNs46 p)} {w : Matrix σ A (WittSubspaceNs46 p)}
    (hL : IsFrame L) (hw : IsFrame w) : IsFrame (L * w) := by
  let f : WittSubspaceNs46 p →+* MatrixLinearNs370.AlgClosureLoc6 p := WittVector.constantCoeff
  have hw' : (w.map f).row = fun α l => (w α l).coeff 0 := by
    funext α l
    simp [Matrix.row, f, WittVector.constantCoeff_apply]
  have hinj : Function.Injective fun v => Matrix.vecMul v (w.map f) :=
    Matrix.vecMul_injective_iff.2 (by rw [hw']; exact hw)
  have := hL.map' (Matrix.vecMulLinear (w.map f)) (LinearMap.ker_eq_bot.2 hinj)
  have h : (Matrix.vecMulLinear (w.map f)) ∘ (fun γ α => (L γ α).coeff 0) = fun γ l => ((L * w) γ l).coeff 0 := by
    funext γ l
    simp [Matrix.vecMulLinear, Matrix.vecMul, dotProduct, Matrix.mul_apply, f, ← WittVector.constantCoeff_apply,
      map_sum]
  rw [h] at this
  exact this

end MatrixLinearNs1096

open MatrixLinearNs1096 in
theorem matrix_linear_eq_lem_12258 : MatrixLinearNs1096 := by
  intro linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p _ _ W n ζ ξ κ _ _ _ rule core_arithmetic_exists_lem_1016 A σ I τ _ _ _ _ _ _ Z w L a IsConvexMeasureExistsPred82 hw hL
  classical
  obtain ⟨i, g, diff_det_eq_of_matrix_lem_6, hg⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 p A σ w hw
  obtain ⟨V, h_step_hyp_16490, -, -⟩ := rule.core_arithmetic_eq_lem_5888 (B := Unit) Z Z IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (WittSubspaceNs46 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (WittSubspaceNs46 p) := (matrixSumDef_36 i).map (Int.cast : ℤ → WittSubspaceNs46 p)
  let Q : Matrix A (A ⊕ Unit) (WittSubspaceNs46 p) := (matrixSumDef_36 (Function.Embedding.refl A)).map (Int.cast : ℤ → WittSubspaceNs46 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, diff_det_eq_of_matrix_lem_6]
  have h_tot_deg_le_hyp_60 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, matrix_linear_eq_of_matrix_lem_1202]
      simp [g', e, P, Matrix.mul_apply, matrixSumDef_36, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixSumDef_36, (hg α).1]
  obtain ⟨-, h_cont_hyp_126⟩ := core_arithmetic_exists_lem_1016 g' hdet'
  obtain ⟨E, hE, h_step_hyp_47996⟩ := h_cont_hyp_126 (Sum.elim Z V) (fun j => L j * P) a h_step_hyp_16490 fun j => matrix_linear_prop_of_matrix_lem_16 i (hL j)
  have hsub : MatrixLinearNs1134 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_step_hyp_47996 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_exp_le_hyp_114 : (fun α ω => ∑ β, ((matrixSumDef_36 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact sum_eq_lem_1560 i (fun β => E β ω) α
  have h_step_hyp_398 : (fun ω α => ∑ β, ((matrixSumDef_36 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_eq_lem_1560 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixSumDef_36 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_eq_lem_1560 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_sum_zmod_eq_hyp : (fun ω l => ∑ β, ((matrixSumDef_36 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_eq_lem_1560 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixSumDef_36 i) (L j) (a j) hE (by rw [h_step_hyp_398]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixSumDef_36 (Function.Embedding.refl A)) (L j * w) (a j) h_step_hyp_16490
    (by rw [h_sum_zmod_eq_hyp]; exact IsConvexMeasureExistsPred82) (witt_subspace_prop_of_matrix_det_lem_4 (hL j) hw)
  rw [h_exp_le_hyp_114] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_tot_deg_le_hyp_60, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
