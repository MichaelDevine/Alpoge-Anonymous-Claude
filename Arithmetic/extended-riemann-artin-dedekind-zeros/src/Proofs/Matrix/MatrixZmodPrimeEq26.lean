module

public import Proofs.WittVector.WittMatrixDet22
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasurableMeasureIntegral75

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_10207.AuxNs2450
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

namespace AuxNs6850

variable {p : ℕ} [Fact p.Prime]

theorem aux_eq_lem_8815 {L : Type*} [aux_sym_7861 L] {x y : aux_sym_6440 L} (h : ∀ ε > 0, aux_sym_7087 x y ε) : x = y := by
  have le : ∀ {x y : aux_sym_6440 L}, (∀ ε > 0, aux_sym_7087 x y ε) → ∀ a, x.step a ≤ y.step a := fun {x y} h a => by
    rw [y.left a]
    exact le_iInf₂ fun b hb => by simpa [sub_sub_cancel] using (h (a - b) (sub_pos.2 hb)).1 a
  exact aux_sym_6440.ext (funext fun a => le_antisymm (le h a) (le (fun ε hε => (h ε hε).symm) a))

theorem of_zmod_lem_46 {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {q : ℕ} [NeZero q] {E : σ → aux_sym_1797 → ZMod q}
    (hE : AuxNs2909 fun ω α => E α ω) (i : τ ↪ σ) : AuxNs2909 fun ω k => E (i k) ω := by
  classical
  let f : (σ → ZMod q) →+ (τ → ZMod q) :=
    { toFun := fun g k => g (i k), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g =>
    ⟨Function.extend i g 0, funext fun k => i.injective.extend_apply g 0 k⟩
  exact hE.comp (aux_sym_1256.aux_lem_30302 f hf)

theorem of_matrix_coeff_lem {σ τ : Type} [Fintype σ] [DecidableEq σ] (i : τ ↪ σ) (M : Matrix τ σ (AuxNs265 p))
    (h : ∀ k α, (M k α).coeff 0 = if α = i k then 1 else 0) : AuxNs564 M := by
  have e : (fun k α => (M k α).coeff 0) = fun k => Pi.basisFun (aux_sym_1256.aux_sym_7932 p) σ (i k) := by
    funext k α
    rw [h, Pi.basisFun_apply, Pi.single_apply]
  unfold AuxNs564
  rw [e]
  exact (Pi.basisFun _ σ).linearIndependent.comp _ i.injective

end AuxNs6850

open AuxNs6850 in
theorem AuxNs2251 : AuxNs6850 := by
  intro _ p _ _ W n ζ ξ κ _ _ ex rule tr A σ τ _ _ _ _ Z w i a aux_sym_5944 hw ha
  classical
  obtain ⟨_, _, hζ⟩ := ex.zeta
  let S : Matrix τ σ ℤ := (1 : Matrix σ σ ℤ).submatrix i id
  let a' : τ × Fin n → ℝ≥0 := fun q => a (i q.1, q.2)
  let T : Bool → Type := fun b => cond b τ σ
  let aux_sym_3610 : ∀ b, Fintype (T b) := fun b => by cases b <;> (dsimp only [T, cond]; infer_instance)
  let L : ∀ b, Matrix (T b) σ (AuxNs265 p) := fun b => match b with
    | false => (1 : Matrix σ σ (AuxNs265 p))
    | true => S.map (Int.cast : ℤ → AuxNs265 p)
  let b : ∀ b, T b × Fin n → ℝ≥0 := fun b => match b with
    | false => a
    | true => a'
  have aux_sym_4856 : AuxNs564 (S.map (Int.cast : ℤ → AuxNs265 p)) := of_matrix_coeff_lem i _ fun k α => by
    by_cases h : α = i k <;> simp [S, Matrix.one_apply, h, eq_comm]
  have aux_sym_9669 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ], AuxNs564 (1 : Matrix ρ ρ (AuxNs265 p)) := fun {ρ} _ _ =>
    of_matrix_coeff_lem (Function.Embedding.refl ρ) _ fun k α => by
      by_cases h : α = k <;> simp [Matrix.one_apply, h, Ne.symm]
  obtain ⟨E, hE, aux_sym_3679⟩ := tr Z w L b aux_sym_5944 hw fun b => by cases b; exacts [aux_sym_9669, aux_sym_4856]
  have h_step_53596 : AuxNs2909 fun ω k => E (i k) ω := of_zmod_lem_46 hE i
  have aux_sym_425 : (fun k ω => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω) = fun k => E (i k) := by
    funext k ω
    simp [S, Matrix.one_apply]
  have hU : AuxNs2909 fun ω k => ∑ β, ((S k β : ℤ) : ZMod (p ^ n)) * E β ω := by
    convert h_step_53596 using 3 with ω k
    exact congrFun (congrFun aux_sym_425 k) ω
  have pulled := rule.pull E S (1 : Matrix τ τ (AuxNs265 p)) a' hE hU aux_sym_9669
  rw [aux_sym_425, rule.base _ a' h_step_53596, Matrix.one_mul] at pulled
  have base := rule.base E a hE
  have h_step_29763 : S.map (Int.cast : ℤ → AuxNs265 p) * w = w.submatrix i id := by
    ext k l
    simp [S, Matrix.mul_apply, Matrix.one_apply]
  have sub := hζ.sub E i a hE ha
  refine aux_eq_lem_8815 fun ε hε => ?_
  obtain ⟨Φ, Ψ, hΦ, hΨ, -, hn'⟩ := aux_sym_3679 (ε / 2) (half_pos hε)
  have h0 : aux_sym_7087 (aux_sym_2222 hΦ (ζ E a)) (ξ Z w a) (ε / 2) := by
    have := hn' false
    rw [← base]
    simpa [L, b, Matrix.one_mul] using this
  have h1 : aux_sym_7087 (aux_sym_2222 hΦ (ζ E a)) (ξ Z (w.submatrix i id) a') (ε / 2) := by
    have e : ζ E a = ξ E (S.map (Int.cast : ℤ → AuxNs265 p)) a' := sub.trans pulled
    rw [e, ← h_step_29763]
    simpa [L, b] using hn' true
  simpa [add_halves] using h0.symm.trans h1

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100
