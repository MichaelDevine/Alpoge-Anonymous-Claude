module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldLe357
public import Proofs.Measure.MeasureGaloisNumberFieldNe10
public import Proofs.Measure.MeasureGaloisNumberFieldLe415
public import Proofs.Measure.MeasureGaloisNumberFieldLe337
public import Proofs.Measure.MeasureGaloisNumberField291
public import Proofs.Measure.MeasureGaloisNumberFieldEq167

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

theorem alg_hom_dist_le_lem_3 (hH : expNnrealDef_4 L) :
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
      dist (k • (w.auxDef_6224 p (Λ.aux_sym_283 X) ⊞₂ aux_sym_7144.top (w.A.res p.1.P))) (w.auxDef_6224 p (Λ.aux_sym_283 X) ⊞₂ aux_sym_7144.top (w.A.res p.1.P)) ≤ 50 * sc.e := by
  obtain ⟨c1, h1⟩ := AuxNs1370.alg_hom_zmod_le_lem_3 (L := L)
  obtain ⟨c2, h2⟩ := AuxNs1370.aux_decl_459 (L := L)
  obtain ⟨aux_sym_10146, h3⟩ := AuxNs1370.aux_sym_4232 (L := L)
  refine ⟨c1 + c2 + aux_sym_10146, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 _ _
  have hE := h1 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG
  obtain ⟨aux_sym_7472, h_step_14040, hlo, h_step_40506, h_step_18853, hcard⟩ := h2 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG
  obtain ⟨hXs, h_step_45997, hpr, hfix⟩ := h3 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG
  have h_step_42868 : aux_decl_574 k (fun o α => W α o) = fun o α => W α o := by
    funext o α
    exact congrFun (h_step_4176 α) o
  have hindep : Indep (fun o γ => X γ o) (fun o α => W α o) :=
    AuxNs2909.aux_lem_150 (E := fun o γ => X γ o) (E' := fun o α => W α o) hG.fld_1969
  have hc0 : (Λ.aux_sym_283 X).aux_sym_181 = 0 := (Λ.aux_lem_22392 h_step_45997).1
  have h_step_23599 := AuxNs1370.aux_eq_lem_13357 w p hfix hc0 hindep h_step_40506
  have hF : aux_sym_7144.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) (fun o α => W α o) := h_step_41714.top
  rw [hF, ← h_step_23599]
  have hk : ∀ y : w.W.M.F, k • w.auxDef_6224 p y = w.auxDef_6224 p (k • y) := fun y => by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22]
    exact (AuxStruct6.aux_lem_31005 (h := w.toAuxStruct6) p k y).symm
  rw [hk]
  refine (AuxStruct6.aux_lem_20003 (h := w.toAuxStruct6) p _ _).trans ?_
  rw [aux_sym_5795, aux_sym_7913 k h_step_40506, h_step_42868, MeasureGaloisNs194.aux_sym_9272 Λ X (auxDef_5517 w X pos W) h_step_45997 k h_step_723]
  refine w.dist_le_of_alg_hom_zmod_lem_2 aux_sym_7472 h_step_14040 (fun i => (hG.fld_97.1 i).1) (fun i m μ => (hG.fld_97.1 i).2.2 m μ)
    (Λ.aux_lem_22392 h_step_45997) (Λ.aux_lem_22392 hXs) h_step_40506 h_step_18853 hcard (fun γ z => AuxNs1370.auxDef_10709 w pos γ z)
    (m := 1) one_pos (by exact_mod_cast hlo) (fun γ => hpr γ) hE

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3961
