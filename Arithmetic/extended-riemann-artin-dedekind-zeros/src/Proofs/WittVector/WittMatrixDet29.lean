module

public import Proofs.WittVector.WittMatrixDet28
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)
open aux_sym_4249.aux_sym_1256 (AuxNs2909 aux_lem_30302)

namespace AuxNs2820

def matrixDef_337 {σ A : Type} [DecidableEq A] (i : σ ↪ A) : Matrix σ (A ⊕ Unit) ℤ :=
  Matrix.of fun α x => if x = Sum.inl (i α) then 1 else 0

theorem sum_eq_lem_540 {σ A R : Type} [Fintype A] [DecidableEq A] [Ring R] (i : σ ↪ A) (x : A ⊕ Unit → R)
    (α : σ) : ∑ β, ((matrixDef_337 i α β : ℤ) : R) * x β = x (Sum.inl (i α)) := by
  simp [matrixDef_337]

theorem eq_of_matrix_lem_797 {τ σ A R : Type} [Fintype σ] [DecidableEq A] [Ring R] (i : σ ↪ A)
    (M : Matrix τ σ R) (γ : τ) (β : σ) :
    (M * (matrixDef_337 i).map (Int.cast : ℤ → R)) γ (Sum.inl (i β)) = M γ β := by
  rw [Matrix.mul_apply, Finset.sum_eq_single β]
  · simp [matrixDef_337]
  · intro b _ hb
    have : i β ≠ i b := fun h => hb (i.injective h).symm
    simp [matrixDef_337, this]
  · simp

variable {p : ℕ} [Fact p.Prime]

theorem of_matrix_lem_26 {τ σ A : Type} [Fintype σ] [DecidableEq A] (i : σ ↪ A)
    {M : Matrix τ σ (AuxNs265 p)} (hM : AuxNs564 M) : AuxNs564 (M * (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)) := by
  refine LinearIndependent.of_comp (LinearMap.funLeft (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p) fun β => Sum.inl (i β)) ?_
  have h : (LinearMap.funLeft (aux_sym_1256.aux_sym_7932 p) (aux_sym_1256.aux_sym_7932 p) fun β => Sum.inl (i β)) ∘
      (fun γ l => ((M * (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)) γ l).coeff 0) = fun γ β => (M γ β).coeff 0 := by
    funext γ β
    simp [LinearMap.funLeft_apply, eq_of_matrix_lem_797]
  rw [h]
  exact hM

theorem of_matrix_lem_45 {τ σ A : Type} [Fintype σ] {L : Matrix τ σ (AuxNs265 p)} {w : Matrix σ A (AuxNs265 p)}
    (hL : AuxNs564 L) (hw : AuxNs564 w) : AuxNs564 (L * w) := by
  let f : AuxNs265 p →+* aux_sym_1256.aux_sym_7932 p := WittVector.constantCoeff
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

end AuxNs2820

open AuxNs2820 in
theorem aux_lem_29034 : AuxNs2820 := by
  intro aux_sym_3081 p _ _ W n ζ ξ κ _ _ _ rule aux_sym_8187 A σ I τ _ _ _ _ _ _ Z w L a aux_sym_5944 hw hL
  classical
  obtain ⟨i, g, aux_sym_6395, hg⟩ := aux_sym_3081 p A σ w hw
  obtain ⟨V, h_step_14523, -, -⟩ := rule.aux_sym_2695 (B := Unit) Z Z aux_sym_5944 aux_sym_5944
  let e : A ⊕ Unit ≃ Option A := (Equiv.optionEquivSumPUnit A).symm
  let g' : Matrix (A ⊕ Unit) (A ⊕ Unit) (AuxNs265 p) := g.submatrix e e
  let P : Matrix σ (A ⊕ Unit) (AuxNs265 p) := (matrixDef_337 i).map (Int.cast : ℤ → AuxNs265 p)
  let Q : Matrix A (A ⊕ Unit) (AuxNs265 p) := (matrixDef_337 (Function.Embedding.refl A)).map (Int.cast : ℤ → AuxNs265 p)
  have hdet' : g'.det = 1 := by simp [g', Matrix.det_submatrix_equiv_self, aux_sym_6395]
  have h_step_38128 : P * g' = w * Q := by
    refine Matrix.ext fun α y => ?_
    rcases y with l | u
    · rw [show Sum.inl l = Sum.inl ((Function.Embedding.refl A) l) from rfl, eq_of_matrix_lem_797]
      simp [g', e, P, Matrix.mul_apply, matrixDef_337, (hg α).2 l]
    · simp [g', e, P, Q, Matrix.mul_apply, matrixDef_337, (hg α).1]
  obtain ⟨-, h_step_27897⟩ := aux_sym_8187 g' hdet'
  obtain ⟨E, hE, h_step_42453⟩ := h_step_27897 (Sum.elim Z V) (fun j => L j * P) a h_step_14523 fun j => of_matrix_lem_26 i (hL j)
  have hsub : AuxNs2909 fun ω α => E (Sum.inl (i α)) ω := by
    have hinj : Function.Injective fun α => (Sum.inl (i α) : A ⊕ Unit) :=
      Sum.inl_injective.comp i.injective
    exact hE.comp (aux_lem_30302 (AddMonoidHom.pi fun α => Pi.evalAddMonoidHom _ (Sum.inl (i α)))
      fun c => ⟨Function.extend _ c 0, funext fun α => hinj.extend_apply c 0 α⟩)
  refine ⟨fun α => E (Sum.inl (i α)), hsub, fun ε hε => ?_⟩
  obtain ⟨Φ, Ψ, hΦ, hΨ, hinv, hN⟩ := h_step_42453 ε hε
  refine ⟨Φ, Ψ, hΦ, hΨ, hinv, fun j => ?_⟩
  have h_step_42058 : (fun α ω => ∑ β, ((matrixDef_337 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun α => E (Sum.inl (i α)) := by
    funext α ω
    exact sum_eq_lem_540 i (fun β => E β ω) α
  have h_step_311 : (fun ω α => ∑ β, ((matrixDef_337 i α β : ℤ) : ZMod (p ^ n)) * E β ω) = fun ω α => E (Sum.inl (i α)) ω := by
    funext ω α
    exact sum_eq_lem_540 i (fun β => E β ω) α
  have hZ' : (fun l ω => ∑ β, ((matrixDef_337 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = Z := by
    funext l ω
    exact sum_eq_lem_540 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h_step_32611 : (fun ω l => ∑ β, ((matrixDef_337 (Function.Embedding.refl A) l β : ℤ) : ZMod (p ^ n)) *
      Sum.elim Z V β ω) = fun ω l => Z l ω := by
    funext ω l
    exact sum_eq_lem_540 (Function.Embedding.refl A) (fun β => Sum.elim Z V β ω) l
  have h1 := rule.pull E (matrixDef_337 i) (L j) (a j) hE (by rw [h_step_311]; exact hsub) (hL j)
  have h2 := rule.pull (Sum.elim Z V) (matrixDef_337 (Function.Embedding.refl A)) (L j * w) (a j) h_step_14523
    (by rw [h_step_32611]; exact aux_sym_5944) (of_matrix_lem_45 (hL j) hw)
  rw [h_step_42058] at h1
  rw [hZ'] at h2
  have h3 : L j * w * Q = L j * P * g' := by rw [Matrix.mul_assoc, ← h_step_38128, ← Matrix.mul_assoc]
  have hj := hN j
  beta_reduce at hj h1 h2 ⊢
  rw [h1, h2, h3]
  exact hj

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
