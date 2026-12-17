module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasurableMeasureIntegral75
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureAlgHomSubgroup2

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (aux_sym_7087 auxDef_4375 AuxNs5727)

namespace AuxNs5140

variable {p : ℕ} [Fact p.Prime]

def wittMatrixFinsetDef {σ : Type} [DecidableEq σ] (s : Finset σ) (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) : Matrix σ σ (AuxNs265 p) :=
  Matrix.diagonal fun α => if α ∈ s then WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p) else 1

theorem aux_eq_lem_474 {σ : Type} [DecidableEq σ] (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    wittMatrixFinsetDef ∅ t = 1 := by
  simp [wittMatrixFinsetDef]

theorem witt_matrix_eq_lem {σ : Type} [Fintype σ] [DecidableEq σ] (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    wittMatrixFinsetDef Finset.univ t = Matrix.diagonal fun α => WittVector.teichmuller p (t α : aux_sym_1256.aux_sym_7932 p) := by
  simp [wittMatrixFinsetDef]

theorem of_finset_lem_150 [NeZero p] {σ : Type} [DecidableEq σ] {s : Finset σ} {β : σ} (hβ : β ∉ s)
    (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) : wittMatrixFinsetDef (insert β s) t = aux_sym_4969 β (t β) (wittMatrixFinsetDef s t) := by
  ext α k
  by_cases hk : k = β
  · subst hk
    by_cases hα : α = k
    · subst hα
      simp [wittMatrixFinsetDef, aux_sym_4969, hβ]
    · simp [wittMatrixFinsetDef, aux_sym_4969, Matrix.diagonal_apply_ne _ hα]
  · simp [wittMatrixFinsetDef, aux_sym_4969, hk, Matrix.diagonal_apply]
    split_ifs <;> simp_all

theorem of_finset_lem_37 [NeZero p] {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ) (t : σ → (aux_sym_1256.aux_sym_7932 p)ˣ) :
    AuxNs564 (wittMatrixFinsetDef s t) := by
  let u : σ → (aux_sym_1256.aux_sym_7932 p)ˣ := fun α => if α ∈ s then t α else 1
  have e : (fun α l => (wittMatrixFinsetDef s t α l).coeff 0) = u • fun α => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ α := by
    funext α l
    by_cases hα : α = l
    · subst hα
      by_cases hs : α ∈ s <;> simp [wittMatrixFinsetDef, u, hs, Units.smul_def]
    · have hl : l ≠ α := Ne.symm hα
      simp [wittMatrixFinsetDef, u, Matrix.diagonal_apply_ne _ hα, hl]
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ).linearIndependent.units_smul u

theorem aux_eq_lem_11285 (lim : AuxNs3848) {M : aux_sym_3844.{0} (aux_sym_1256.aux_sym_7932 p)} (N : AuxNs5727 M) {y z : M.F} (hy : N.AuxNs5301 y)
    (s : ℕ → (aux_sym_1256.aux_sym_7932 p)ˣ) (h : eventuallyFilterDef_6 p (fun D => auxDef_4375 (N.tor p D (s D)) • y) z) : z = y := by
  have fix : (fun D => auxDef_4375 (N.tor p D (s D)) • y) = fun _ => y :=
    funext fun D => aux_sym_4249.AuxNs4096.aux_eq_lem_16080 fun a => AuxNs5727.aux_lem_17870 (hy a) _
  rw [fix] at h
  have const : eventuallyFilterDef_6 p (fun _ => y) y := ⟨0, .of_forall fun _ => aux_sym_7087.aux_sym_169 y (by simp)⟩
  exact (lim p M fun _ => y).2.1 z y h const

end AuxNs5140

open AuxNs5140 in
theorem aux_lem_13902 : AuxNs5140 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hR _ σ _ _ E a t hE
  have key : ∀ s : Finset σ, ξ E (wittMatrixFinsetDef s t) a = ζ E a := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [aux_eq_lem_474]; exact hR.base E a hE
    | insert β s hβ ih =>
      obtain ⟨N, h_step_1592, h_step_44887⟩ := hR.aux_sym_2624 E β hE
      have h := h_step_44887 (wittMatrixFinsetDef s t) a (t β) (of_finset_lem_37 s t)
      beta_reduce at h h_step_1592
      rw [ih, ← of_finset_lem_150 hβ] at h
      exact aux_eq_lem_11285 lim N (h_step_1592 a) _ h
  simpa [witt_matrix_eq_lem] using key Finset.univ

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
