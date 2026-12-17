module
public import Proofs.Measure.MeasureGaloisNumberField290
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero53
public import Proofs.Measure.MeasureGaloisNumberFieldLe324
public import Proofs.Measure.MeasureGaloisNumberFieldLe327
public import Proofs.Measure.MeasureGaloisNumberField258
public import Proofs.Measure.MeasureGaloisNumberField282

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_dist_eq_zero_lem_3 (hH : expNnrealDef_4 L) :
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
      aux_sym_6440.AuxNs5301 (aux_sym_7144.top (w.A.res p.1.P)) (aux_sym_7144.aux_sym_191 (w.A.res p.1.P)) (w.auxDef_6224 p (Λ.aux_sym_283 X)) ∧
        aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) (aux_sym_7144.top (w.A.res p.1.P)) = 0 ∧
        dist (k • (w.auxDef_6224 p (Λ.aux_sym_283 X) ⊞₂ aux_sym_7144.top (w.A.res p.1.P))) (w.auxDef_6224 p (Λ.aux_sym_283 X) ⊞₂ aux_sym_7144.top (w.A.res p.1.P)) ≤ 50 * sc.e ∧
        k • w.auxDef_6224 p (Λ.aux_sym_283 X) = w.auxDef_6224 p (Λ.aux_sym_283 (auxDef_5517 w X pos W)) ∧
        aux_sym_6440.AuxNs5301 (aux_sym_6369.top (w.A.res p.1.P)) (aux_sym_6369.aux_sym_191 (w.A.res p.1.P)) (w.auxDef_6224 p (Λ.aux_sym_283 X)) ∧
        ∀ C, nnrealFinsetDef_9 w p W C → 0 ≤ aux_sym_6129 (w.auxDef_6224 p (Λ.aux_sym_283 X)) C := by
  obtain ⟨c1, h1⟩ := AuxNs3961.alg_hom_nnreal_le_lem_2 hH
  obtain ⟨c2, h2⟩ := AuxNs3961.alg_hom_nnreal_eq_zero_lem hH
  obtain ⟨aux_sym_10146, h3⟩ := AuxNs3961.alg_hom_dist_le_lem_3 hH
  obtain ⟨aux_sym_10046, h4⟩ := AuxNs3961.alg_hom_nnreal_le_lem_6 hH
  obtain ⟨aux_sym_4544, h5⟩ := AuxNs3961.alg_hom_nnreal_le_lem_4 hH
  obtain ⟨aux_sym_6327, aux_sym_10106⟩ := AuxNs3961.alg_hom_nnreal_le_lem_3 hH
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770
  exact ⟨h1 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770, h2 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770, h3 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770, h4 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770, h5 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770, aux_sym_10106 c (by omega) cF hcF w sc g aux_sym_5427 σ p κ K ν aux_sym_4014 a aux_sym_3172 Λ X pos ω W hG k aux_sym_6369 aux_sym_7144 h_step_723 h_step_4176 hBX h_step_41714 h_step_3508 h_step_34770⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
