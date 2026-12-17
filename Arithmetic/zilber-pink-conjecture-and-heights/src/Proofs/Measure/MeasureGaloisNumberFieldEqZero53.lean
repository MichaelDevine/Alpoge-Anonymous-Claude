module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
import Proofs.Measure.MeasureMatrixRingHom5
import Proofs.Measure.MeasureTendstoNhdsEqZero3
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureIntegralGalois19
import Proofs.Measure.MeasureGaloisNumberFieldEq137
import Proofs.Galois.GaloisNumberFieldDistEqZero6

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_nnreal_eq_zero_lem (hH : expNnrealDef_4 L) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    ∀ (k : auxDef_4947) (aux_sym_6369 aux_sym_7144 : aux_sym_788), (∀ γ, aux_decl_574 k (X γ) = auxDef_5517 w X pos W γ) → (∀ α, aux_decl_574 k (W α) = W α) →
      aux_sym_6369.Is (fun o α => X (pos α) o) → aux_sym_7144.Is (fun o α => W α o) → aux_sym_7144.auxDef_7216 (fun o γ => X γ o) →
      aux_sym_6369.auxDef_7216 (fun o => ((fun γ : {γ // γ ∉ Set.range pos} => X γ.1 o), fun α => W α o)) →
      aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (aux_sym_7144.top (w.A.res p.1.P)) = 0 := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 _ _ _ h_step_41714 h_step_3508 _
  haveI : w.W.IsDense := Ext.aux_lem_6289 _
  have hind : Indep (fun o γ => X γ o) (fun o α => W α o) := AuxNs1266.aux_lem_29603 hG.fld_1969
  have hfix : aux_sym_34 (fun o γ => X γ o) (Λ.aux_sym_283 X) := by
    intro g' hg
    unfold AuxNs1686.AuxStruct302.aux_sym_283
    rw [eq_of_finset_lem_52]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) ((aux_iff_lem_1763.1 hG.aux_sym_3607).1 γ)).mono (fun o o' h => congrFun h γ) g' hg
  have h0 : aux_sym_6129 (Λ.aux_sym_283 X) (aux_sym_7144.top w.W) = 0 := by
    rw [h_step_41714.top]
    exact (aux_eq_zero_lem_205 hind hfix).2
  have hk : aux_sym_6440.AuxNs5301 (aux_sym_7144.top w.W) (aux_sym_7144.aux_sym_191 w.W) (Λ.aux_sym_283 X) := aux_sym_788.aux_lem_1993 (aux_sym_34.aux_sym_90 hfix h_step_3508)
  have hu : AuxNs6591 w.toAuxStruct6 (aux_sym_7144.top w.W) := by
    rw [h_step_41714.top]
    exact aux_lem_23461 h_step_41714.aux_decl_367
  have hr : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_7144.top w.W)) (w.auxDef_6224 p (aux_sym_7144.aux_sym_191 w.W)) := by
    simpa using of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_7144 1
  have h_step_23599 := (aux_eq_lem_16120 w.toAuxStruct6 p hu (aux_lem_8548 aux_sym_7144) (aux_sym_788.aux_sym_2786 aux_sym_7144) (aux_sym_788.aux_sym_2786 aux_sym_7144) hk hr).2.1
  rw [← aux_eq_lem_7841 w.toAuxStruct6 p aux_sym_7144, h_step_23599, h0]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
