module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_alg_hom_nnreal_lem {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) {k : auxDef_4947} {aux_sym_6369 aux_sym_7144 : aux_sym_788}
    (hk : ∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) (h_step_4176 : ∀ α, aux_decl_574 k (W α) = W α)
    (hBX : aux_sym_6369.Is (fun o α => X (pos α) o)) (h_step_41714 : aux_sym_7144.Is (fun o α => W α o))
    (h_step_3508 : aux_sym_7144.auxDef_7216 (fun o γ => X γ o))
    (h_step_34770 : aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o))) (t : κ → ℝ≥0) (ht : ∀ α, t α ≤ 1) :
    0 ≤ aux_sym_6129 (aux_sym_7144.top (w.A.res p.1.P)) (nnrealDef_53 w p X pos t) := by
  have h_step_16836 : Indep (fun o γ => X γ o) (fun o α => W α o) := (aux_sym_3104.1 hG.fld_1969).2.2
  have h_step_12338 : ∀ α, aux_sym_6129 (aux_sym_7144.top (w.A.res p.1.P)) (t α • aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (X (pos α)))) = 0 := by
    intro α
    have hI : Indep (fun o α => W α o) (auxDef_7175 p (X (pos α))) := by
      refine h_step_16836.symm.mono (fun _ _ h => h) ?_
      intro o o' h
      have h1 : X (pos α) o = X (pos α) o' := congrFun h (pos α)
      simp only [auxDef_7175, AuxNs1686.algHomDef_175, h1]
    rw [h_step_41714.top, eq_of_nnreal_lem_359, (aux_sym_9780 hI).2, mul_zero]
  have hsum := sum_lem_175 (aux_sym_7144.top (w.A.res p.1.P)) Finset.univ
    (fun α => t α • aux_sym_9505 (w.A.res p.1.P) (auxDef_7175 p (X (pos α))))
  simp only [h_step_12338, Finset.sum_const_zero] at hsum
  simpa [nnrealDef_53, aux_sym_4646] using hsum

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs4082
