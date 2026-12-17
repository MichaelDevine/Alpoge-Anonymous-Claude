module
public import Proofs.Measure.MeasureGaloisNumberField172
public import Proofs.Measure.MeasureGaloisNumberField135

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214.AuxNs3323

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem of_alg_hom_nnreal_lem_5 {w : AuxNs1686 L} {ω : AuxNs26} {S : ℝ} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hst : AuxNs2219 ω S n a) (hω : w.AuxStruct101 ω) {q : σ → ℕ}
    [∀ α, NeZero (q α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)} (hX : AuxNs2909 fun o α => X α o) {B e : ℝ}
    (h : w.AuxNs3528 ω S n a (auxDef_9001 w X) B e) : AuxNs6885 w ω S n a q B e := by
  intro X' hX'
  have h_step_28991 : AuxNs2909 fun o α => X' α o := by convert hX'
  obtain ⟨g, hg⟩ := AuxNs2909.conj hX h_step_28991
  have hV : ∀ α : σ × (L ≃ₐ[ℚ] L), Loc (auxDef_9001 w X α) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α.1
    exact ⟨I, fun o o' ho => by
      have h' : X α.1 o = X α.1 o' := hI ho
      show α.2 • aux_sym_1850 (w.aux_decl_33 1) (X α.1 o) = α.2 • aux_sym_1850 (w.aux_decl_33 1) (X α.1 o')
      rw [h']⟩
  have key := AuxNs1686.AuxNs3528.move hst hω hV h g
  have e : auxDef_9001 w X' = fun α => aux_decl_574 g (auxDef_9001 w X α) := by
    funext α
    have hx : X' α.1 = fun o => (aux_decl_574 g fun o α => X α o) o α.1 := by rw [hg]
    unfold auxDef_9001
    rw [hx]
    rfl
  rw [e]
  convert key

end aux_sym_10207.AuxNs214.AuxNs3323
