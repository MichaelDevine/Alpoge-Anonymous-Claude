module

public import Proofs.WittVector.WittMatrixZmod23
public import Proofs.Matrix.MatrixDetNnreal3
public import Proofs.WittVector.WittMatrixDet30
public import Proofs.WittVector.WittMatrixPrime3
public import Proofs.WittVector.WittMatrixDet21
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100

open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (aux_sym_7087 auxDef_4375 AuxNs5727)

namespace AuxNs1611

variable {p : ℕ} [Fact p.Prime]

open AuxNs3212

theorem aux_eq_lem_8817 {σ : Type} [DecidableEq σ] (α γ : σ) : matrixDef_228 α γ (0 : AuxNs265 p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [matrixDef_228, Matrix.updateRow_ne hk]

theorem witt_matrix_lem_5 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ)
    (t : (aux_sym_1256.aux_sym_7932 p)ˣ) :
    matrixDef_228 α γ ((p : AuxNs265 p) ^ i) * Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p))) *
        matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (t : aux_sym_1256.aux_sym_7932 p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [matrixDef_228, h, mul_comm]
    · simp [matrixDef_228, Pi.single_apply, hl, h]
  · simp [matrixDef_228, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem aux_lem_10725 {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (matrixDef_228 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_228 α γ ((p : AuxNs265 p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Pi.single_apply]
  · simp [matrixDef_228, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem zmod_sum_lem_4 {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → aux_sym_1797 → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((matrixDef_228 α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [matrixDef_228, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [matrixDef_228, Matrix.one_apply, hk]

theorem of_zmod_lem_71 {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q] {E : σ → aux_sym_1797 → ZMod q}
    (hE : AuxNs2909 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    AuxNs2909 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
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
  exact hE.comp (aux_sym_1256.aux_lem_18682 f)

end AuxNs1611

open AuxNs1611 AuxNs3212 in
theorem aux_lem_32700 : AuxNs1611 := by
  intro lim h_step_14193 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t aux_sym_8036 hE h_step_21305
  show ξ E (matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : AuxNs265 p, AuxNs564 (matrixDef_228 α γ c) := fun c =>
    AuxNs5594.of_matrix_det_lem_2 _ (by rw [det_eq_lem_25 aux_sym_8036]; exact isUnit_one)
  have hU := of_zmod_lem_71 hE aux_sym_8036 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := zmod_sum_lem_4 (p := p) aux_sym_8036 i E
  have int : ξ E (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → aux_sym_1797 → ZMod (p ^ n) => AuxNs2909 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (matrixDef_228 α γ ((p : ℤ) ^ i)) 1 a hE hU' (AuxNs5594.of_matrix_det_lem_2 1 (by simp))
    have e : 1 * (matrixDef_228 α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → AuxNs265 p) = matrixDef_228 α γ ((p : AuxNs265 p) ^ i) := by
      rw [Matrix.one_mul, aux_lem_10725]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans (hR.aux_sym_4519 E a α γ i 1 aux_sym_8036 hE h_step_21305)
  by_cases ht : t = 0
  · subst ht
    have e : matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, aux_eq_lem_8817]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (aux_sym_1256.aux_sym_7932 p)ˣ := Units.mk0 t ht
  have aux_sym_8463 : WittVector.teichmuller p t = WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p) := rfl
  have diag : ∀ E' : σ → aux_sym_1797 → ZMod (p ^ n), AuxNs2909 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p)))) a = ζ E' a := by
    intro E' h_step_42058
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a (Function.update (1 : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) γ u) h_step_42058
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) γ u k : (aux_sym_1256.aux_sym_7932 p)ˣ) : aux_sym_1256.aux_sym_7932 p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_step_14193 lim p W n ζ ξ κ hn hp hex hR hT _ a (AuxNs1313.witt_matrix_lem_6 γ u) diag E _ hE
    (frame ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p))) *
      matrixDef_228 α γ ((p : AuxNs265 p) ^ i * WittVector.teichmuller p (u : aux_sym_1256.aux_sym_7932 p)) =
      aux_sym_4969 γ u (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) := by
    rw [← witt_matrix_lem_5 aux_sym_8036 i u, AuxNs1313.witt_matrix_lem_4]
  obtain ⟨N, keep, tor⟩ := hR.aux_sym_2624 E γ hE
  have h := tor (matrixDef_228 α γ ((p : AuxNs265 p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [aux_sym_8463]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| AuxNs5140.aux_eq_lem_11285 lim N (keep a) _ h

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
