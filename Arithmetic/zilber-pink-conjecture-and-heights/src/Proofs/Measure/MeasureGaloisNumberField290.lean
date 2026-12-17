module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberField289
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
public import Proofs.General.NnrealEq10
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFinsetCard2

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

theorem of_finset_lem_110 {K : Type} [Field K] {W : AuxStruct53 K} {Ξ h_step_14826 : W.M.F} (h_step_53136 : aux_sym_6440.aux_sym_9799 Ξ h_step_14826) {ι : Type}
    (s : Finset ι) {u : ι → W.M.F} (h : ∀ i ∈ s, aux_sym_6440.AuxNs5301 Ξ h_step_14826 (u i)) : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (aux_sym_4518 s u) := by
  apply aux_sym_6440.aux_sym_9799.aux_lem_31647 h_step_53136
  have h₁ := sum_lem_175 Ξ s u
  have h₂ := sum_lem_175 h_step_14826 s u
  have h₀ : ∑ i ∈ s, (aux_sym_6129 Ξ (u i) + aux_sym_6129 h_step_14826 (u i)) = 0 :=
    Finset.sum_eq_zero fun i hi => by rw [aux_sym_876 Ξ, aux_sym_876 h_step_14826]; exact aux_sym_6440.aux_sym_9799.aux_sym_187 h_step_53136 (h i hi)
  rw [Finset.sum_add_distrib] at h₀
  rw [aux_sym_876 (aux_sym_4518 s u) Ξ, aux_sym_876 (aux_sym_4518 s u) h_step_14826]
  linarith

theorem alg_hom_nnreal_le_lem_2 (hH : expNnrealDef_4 L) :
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
      aux_sym_6440.AuxNs5301 (aux_sym_7144.top (w.A.res p.1.P)) (aux_sym_7144.aux_sym_191 (w.A.res p.1.P)) (w.auxDef_6224 p (Λ.aux_sym_283 X)) := by
  refine ⟨0, ?_⟩
  intro c _ cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 _ _ _ h_step_41714 h_step_3508 _
  haveI : w.W.IsDense := w.toAuxStruct6.aux_lem_6289
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_7144.top w.W) (aux_sym_7144.aux_sym_191 w.W) := aux_lem_32829 w.toAuxStruct6 aux_sym_7144
  have h_step_45997 : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.mp hG.aux_sym_3607).1
  have aux_sym_11019 : ∀ γ ∈ (Finset.univ : Finset ν),
      aux_sym_6440.AuxNs5301 (aux_sym_7144.top w.W) (aux_sym_7144.aux_sym_191 w.W) (Λ.part γ (X γ)) := by
    intro γ _
    have h_step_55675 : auxDef_10189 (X γ) (fun o γ' => X γ' o) := fun o o' h => congrFun h γ
    have hfix : aux_sym_34 (fun o γ' => X γ' o) (Λ.part γ (X γ)) := aux_sym_34.mono (Λ.fix γ (X γ) (h_step_45997 γ)) h_step_55675
    exact (aux_lem_24048 w.toAuxStruct6 aux_sym_7144 (Λ.aux_sym_3123 γ (X γ) (h_step_45997 γ)) (aux_sym_34.aux_sym_90 hfix h_step_3508)).1
  have hy : aux_sym_6440.AuxNs5301 (aux_sym_7144.top w.W) (aux_sym_7144.aux_sym_191 w.W) (Λ.aux_sym_283 X) := of_finset_lem_110 h_step_19063 Finset.univ aux_sym_11019
  have htop : aux_sym_7144.top w.W = aux_sym_9505 w.W (fun o α => W α o) := by
    have hB' : Setoid.ker (fun o α => W α o) = aux_sym_7144.aux_sym_353 := h_step_41714
    unfold aux_sym_9505 aux_sym_788.top
    rw [hB']
  have hu : AuxNs6591 w.toAuxStruct6 (aux_sym_7144.top w.W) := by
    rw [htop]
    exact aux_lem_23461 h_step_41714.aux_decl_367
  have hu' : AuxNs6591 w.toAuxStruct6 (aux_sym_7144.aux_sym_191 w.W) := aux_lem_8548 aux_sym_7144
  have hr : aux_sym_6440.aux_sym_9799 (w.auxDef_6224 p (aux_sym_7144.top w.W)) (w.auxDef_6224 p (aux_sym_7144.aux_sym_191 w.W)) := by
    simpa only [one_smul] using of_nnreal_lem_53 w.toAuxStruct6 p aux_sym_7144 1
  have hk := (aux_eq_lem_16120 w.toAuxStruct6 p hu hu' h_step_19063 h_step_19063 hy hr).1
  rwa [aux_eq_lem_7841 w.toAuxStruct6 p aux_sym_7144, aux_eq_lem_8801 w.toAuxStruct6 p aux_sym_7144] at hk

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
