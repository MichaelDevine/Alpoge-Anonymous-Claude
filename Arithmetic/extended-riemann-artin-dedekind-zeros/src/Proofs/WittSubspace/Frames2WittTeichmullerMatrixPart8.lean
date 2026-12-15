module

public import Proofs.WittSubspace.Frames2WittSubspaceNs242Part2
public import Proofs.MatrixLinear.Frames2MatrixDet52Part2
public import Proofs.WittSubspace.Frames2WittSubspaceMatrixPart5
public import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart7
public import Proofs.WittSubspace.Frames2WittTeichmullerMatrixPart6
public import Proofs.ConvexMeasure.HeightsConvexMeasureNs1358Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs3666CoreArithmeticEqPart3
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120Part2
public import Proofs.MatrixLinear.MatrixLinearNs370AlgClosureLoc6
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2

open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 ArtinDedekindLSeries.WittSubspaceNs408
open PlacedTensorLiouville.MatrixLinearNs1650 (MatrixLinearExpansionNs convexMeasureDef_274 ConvexMeasureCellNs8)

namespace WittSubspaceNs242

variable {p : ℕ} [Fact p.Prime]

open MatrixLinearNs1256

theorem witt_teichmuller_matrix_ne_lem {σ : Type} [DecidableEq σ] (α γ : σ) : matrixDetDef_52 α γ (0 : WittSubspaceNs46 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk]

theorem witt_teichmuller_matrix_eq_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) :
    matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p))) *
        matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (t : MatrixLinearNs370.AlgClosureLoc6 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixDetDef_52, h, mul_comm]
    · simp [matrixDetDef_52, Pi.single_apply, hl, h]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem witt_subspace_eq_lem_1112 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixDetDef_52 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Pi.single_apply]
  · simp [matrixDetDef_52, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem sum_zmod_eq_lem_42 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → towerBound → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixDetDef_52 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixDetDef_52, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixDetDef_52, Matrix.one_apply, hk]

theorem witt_subspace_eq_of_zmod_lem_6 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → towerBound → ZMod q}
    (hE : MatrixLinearNs1134 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    MatrixLinearNs1134 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k => E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (MatrixLinearNs370.convex_measure_eq_lem_4216 f)

end WittSubspaceNs242

open WittSubspaceNs242 MatrixLinearNs1256 in
theorem witt_teichmuller_eq_lem_48 : WittSubspaceNs242 := by
  intro lim h_step_hyp_16080 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t coeff_ne_zero_of_val_lem hE h_step_hyp_24042
  show ξ E (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : WittSubspaceNs46 p, IsFrame (matrixDetDef_52 α γ c) := fun c =>
    WittSubspaceNs986.witt_subspace_prop_of_matrix_det_lem _ (by rw [det_eq_lem_156 coeff_ne_zero_of_val_lem]; exact isUnit_one)
  have hU := witt_subspace_eq_of_zmod_lem_6 hE coeff_ne_zero_of_val_lem ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := sum_zmod_eq_lem_42 (p := p) coeff_ne_zero_of_val_lem i E
  have int : ξ E (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → towerBound → ZMod (p ^ n) => MatrixLinearNs1134 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixDetDef_52 α γ ((p : ℤ) ^ i)) 1 a hE hU' (WittSubspaceNs986.witt_subspace_prop_of_matrix_det_lem 1 (by simp))
    have e : 1 * (matrixDetDef_52 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → WittSubspaceNs46 p) = matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i) := by
      rw [Matrix.one_mul, witt_subspace_eq_lem_1112]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.wittSubspaceDef_454 E a α γ i 1 coeff_ne_zero_of_val_lem hE h_step_hyp_24042)
  by_cases ht : t = 0
  · subst ht
    have e : matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, witt_teichmuller_matrix_ne_lem]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ := Units.mk0 t ht
  have core_arithmetic_eq_lem_19620 : WittVector.teichmuller p t = WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p) := rfl
  have diag : ∀ E' : σ → towerBound → ZMod (p ^ n), MatrixLinearNs1134 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p)))) a = ζ E' a := by
    intro E' h_exp_le_hyp_114
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) γ u) h_exp_le_hyp_114
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) γ u k : (MatrixLinearNs370.AlgClosureLoc6 p)ˣ) : MatrixLinearNs370.AlgClosureLoc6 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_step_hyp_16080 lim p W n ζ ξ κ hn hp hex hR hT _ a (WittSubspaceNs204.witt_teichmuller_matrix_prop_lem_2 γ u) diag E _ hE
    (frame ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p))) *
      matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i * WittVector.teichmuller p (u : MatrixLinearNs370.AlgClosureLoc6 p)) =
      wittTeichmullerMatrixDef_2 γ u (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) := by
    rw [← witt_teichmuller_matrix_eq_lem_6 coeff_ne_zero_of_val_lem i u, WittSubspaceNs204.witt_teichmuller_matrix_eq_lem_2]
  obtain ⟨N, keep, tor⟩ := hR.convexMeasureDef_208 E γ hE
  have h := tor (matrixDetDef_52 α γ ((p : WittSubspaceNs46 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [core_arithmetic_eq_lem_19620]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| WittSubspaceNs888.witt_subspace_eq_lem_2438 lim N (keep a) _ h

end ArtinDedekindLSeries.WittSubspaceNs408.WittSubspaceNs702.Frames2
