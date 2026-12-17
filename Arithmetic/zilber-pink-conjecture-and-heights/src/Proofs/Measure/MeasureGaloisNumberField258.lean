module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.Measure.MeasureFilterDist22
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.General.NnrealEq10
public import Proofs.Measure.MeasureIntegralGalois19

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

theorem of_finset_lem_326 {K : Type} [Field K] {W : AuxStruct53 K} {Ξ h_step_14826 : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  apply aux_sym_6440.aux_sym_9799.aux_lem_31647 h_step_53136
  have h₁ := sum_lem_175 Ξ s u
  have h₂ := sum_lem_175 h_step_14826 s u
  have h₀ : ∑ i ∈ s, (aux_sym_6129 Ξ (u i) + aux_sym_6129 h_step_14826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [aux_sym_876 Ξ, aux_sym_876 h_step_14826]; exact aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [aux_sym_876 (aux_sym_4518 s u) Ξ, aux_sym_876 (aux_sym_4518 s u) h_step_14826]
  linarith

theorem alg_hom_nnreal_le_lem_4 (hH : expNnrealDef_4 L) :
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
      aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) (w.auxDef_6224 p (Λ.aux_sym_283 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 _ _ hBX _ _ h_step_34770
  haveI : w.W.IsDense := w.aux_lem_6289
  have hU : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 hG.aux_sym_3607).1
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_6369.top w.W) (aux_sym_6369.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 aux_sym_6369
  have aux_sym_11019 : ∀ γ, aux_sym_6440.AuxNs5301 (aux_sym_6369.top w.W) (aux_sym_6369.aux_sym_191 w.W) (Λ.part γ (X γ)) := by
    intro γ
    by_cases hγ : γ ∈ Set.range pos
    · obtain ⟨α, rfl⟩ := hγ
      have hfix : aux_sym_1256.aux_sym_34 (fun o α' => X (pos α') o) (Λ.part (pos α) (X (pos α))) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun h α
      exact aux_lem_13546 w.toAuxStruct6 aux_sym_6369 (AuxNs2796.aux_lem_19688 hBX hfix)
    · have hfix : aux_sym_1256.aux_sym_34 (fun o => ((fun γ' : {γ // γ ∉ Set.range pos} => X γ'.1 o), fun α => W α o))
          (Λ.part γ (X γ)) :=
        (Λ.fix _ _ (hU _)).mono fun o o' h => congrFun (congrArg Prod.fst h) ⟨γ, hγ⟩
      exact (aux_lem_24048 w.toAuxStruct6 aux_sym_6369 (Λ.aux_sym_3123 _ _ (hU _)) (hfix.aux_sym_90 h_step_34770)).1
  have aux_sym_2202 : aux_sym_6440.AuxNs5301 (aux_sym_6369.top w.W) (aux_sym_6369.aux_sym_191 w.W) (Λ.aux_sym_283 X) :=
    of_finset_lem_326 h_step_19063 _ fun γ _ => aux_sym_11019 γ
  have htop : aux_sym_9505 w.W (fun o α => X (pos α) o) = aux_sym_6369.top w.W := by
    simp only [aux_sym_9505, aux_sym_788.top]
    rw [show Setoid.ker (fun o α => X (pos α) o) = aux_sym_6369.aux_sym_353 from hBX]
  have hpu : AuxNs6591 w.toAuxStruct6 (aux_sym_6369.top w.W) := htop ▸ aux_lem_23461 (h := w.toAuxStruct6) (aux_sym_788.Is.aux_decl_367 hBX)
  have hr := of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_6369 1
  simp only [one_smul] at hr
  have hk := (aux_eq_lem_16120 w.toAuxStruct6 p hpu (aux_lem_8548 aux_sym_6369) h_step_19063 h_step_19063 aux_sym_2202 hr).1
  rwa [aux_eq_lem_7841, aux_eq_lem_8801] at hk

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
