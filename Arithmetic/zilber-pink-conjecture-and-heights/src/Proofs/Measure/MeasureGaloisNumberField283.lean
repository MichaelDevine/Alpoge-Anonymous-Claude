module
public import Proofs.Measure.MeasureGaloisNumberFieldEq164
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs124
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c c₂ cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {σ : L ≃ₐ[ℚ] L} {κ : Type} [Fintype κ] [DecidableEq κ]
  {iA aux_sym_6470 : κ → ℕ} {S : κ → AuxNs38 g} {q : κ → ℕ} [∀ α, NeZero (q α)]
  {J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831)}
  {Θ : κ → Type} [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] {X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)}
  {V : ∀ α, aux_sym_1797 → Θ α} {Ps : Finset (aux_sym_360 L)}

theorem aux_lem_23814 {ι : Type} [Fintype ι] [DecidableEq ι] {C : ι → Type} [∀ γ, Fintype (C γ)]
    {aux_sym_899 : ∀ γ, aux_sym_1797 → C γ} (h : AuxNs2909 fun o γ => aux_sym_899 γ o) {f : κ → ι} (hf : Function.Injective f) :
    AuxNs2909 fun o α => aux_sym_899 (f α) o := by
  classical
  have h₀ := aux_sym_1069.aux_lem_17925 h (Equiv.piEquivPiSubtypeProd (fun γ => γ ∈ Set.range f) C)
  have h₁ := aux_sym_1069.aux_sym_9113 h₀
  exact aux_sym_1069.aux_lem_17925 h₁ (Equiv.piCongrLeft' (fun b : Set.range f => C b.1) (Equiv.ofInjective f hf).symm)

open Classical in
theorem aux_lem_20566 (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) :
    letI := U.lv.h_step_30265; AuxNs2909 (fun o γ => U.lv.aux_sym_1614 γ o) := by
  letI := U.lv.h_step_30265
  exact aux_sym_1069.aux_sym_9113 U.lv.fld_2415

open Classical in
theorem aux_lem_1595 (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) {f : κ → finsetDef_376 κ Ps sc.n}
    (hf : Function.Injective f) : letI := U.lv.h_step_30265; AuxNs2909 (fun o α => U.lv.aux_sym_1614 (f α) o) := by
  letI := U.lv.h_step_30265
  exact aux_lem_23814 (aux_sym_899 := fun γ => U.lv.aux_sym_1614 γ) (aux_lem_20566 U) hf

open Classical in
theorem aux_lem_31689 (U : AlgHomFinsetStruct w c c₂ cF sc g σ iA aux_sym_6470 S q J X V Ps) (ω : ℕ) [NeZero ω] :
    letI := U.lv.h_step_30265; ∃ W : κ → aux_sym_1797 → aux_sym_8728 w.D ω, AuxNs2909 (fun o => ((fun γ => U.lv.aux_sym_1614 γ o), (fun α => W α o))) := by
  letI := U.lv.h_step_30265
  obtain ⟨E, hE, hI⟩ := aux_sym_4249.aux_sym_1256.aux_lem_9289 (κ → aux_sym_8728 w.D ω) (aux_lem_20566 U).1
  exact ⟨fun α o => E o α, aux_sym_3104.2 ⟨aux_lem_20566 U, hE, hI.symm⟩⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs124
