module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldNe10
public import Proofs.Measure.MeasureRingHomZmod3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def auxDef_10709 (w : AuxNs1686 L) {κ ν : Type} (pos : κ → ν) {ω : ℕ} (γ : ν) (z : κ → aux_sym_8728 w.D ω) : 𝓞 L :=
  if h : ∃ α, pos α = γ then aux_sym_1850 (w.aux_decl_33 1) (z h.choose) else 0

theorem aux_sym_4232 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    (∀ γ, AuxNs2909 (auxDef_5517 w X pos W γ)) ∧ (∀ γ, AuxNs2909 (X γ)) ∧
      (∀ γ, aux_sym_297 (fun t => w.algHomDef_175 1 (auxDef_5517 w X pos W γ) t ≠
        ((1 : ℕ) : 𝓞 L) * w.algHomDef_175 1 (X γ) t + auxDef_10709 w pos γ (fun α => W α t)) ≤ sc.τ / 4) ∧
      aux_sym_1256.aux_sym_34 (fun o γ => X γ o) (Λ.aux_sym_283 X) := by
  classical
  refine ⟨0, fun c _ cF _ w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG => ?_⟩
  have h_step_16836 := aux_sym_3104.1 hG.fld_1969
  have hXs : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.1 h_step_16836.1).1
  have hWs : ∀ α, AuxNs2909 (W α) := (aux_iff_lem_1763.1 h_step_16836.2.1).1
  have h_step_16059 : ∀ γ α, AuxNs2909 (aux_sym_352 (X γ) (W α)) := fun γ α =>
    aux_sym_3104.2 ⟨hXs γ, hWs α, h_step_16836.2.2.mono (fun t t' h => congrFun h γ) (fun t t' h => congrFun h α)⟩
  have h_step_45126 : ∀ γ, AuxNs2909 (auxDef_5517 w X pos W γ) := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hl := aux_lem_11775 (w.aux_decl_33 1) (h_step_16059 γ h.choose) 1
      simp only [one_mul] at hl
      simpa only [auxDef_5517, dif_pos h] using hl
    · simpa only [auxDef_5517, dif_neg h] using hXs γ
  have hpr : ∀ γ, aux_sym_297 (fun t => w.algHomDef_175 1 (auxDef_5517 w X pos W γ) t ≠
      ((1 : ℕ) : 𝓞 L) * w.algHomDef_175 1 (X γ) t + auxDef_10709 w pos γ (fun α => W α t)) ≤ sc.τ / 4 := by
    intro γ
    by_cases h : ∃ α, pos α = γ
    · have hb := MeasureGaloisNs194.card_le_lem_227 w (h_step_16059 γ h.choose) 1
      have hs := hG.side h.choose
      rw [h.choose_spec] at hs
      have hQ : (0 : ℝ) < aux_sym_4014 γ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (aux_sym_4014 γ))
      refine le_trans (le_of_eq (aux_sym_1069.aux_eq_lem_4678 fun o => ?_)) (hb.trans ?_)
      · simp only [auxDef_5517, auxDef_10709, dif_pos h, Nat.cast_one, Int.cast_one, one_mul]
      · simp only [Int.natAbs_one, Nat.cast_one, mul_one]
        rw [div_le_iff₀ hQ]
        linarith
    · rw [aux_sym_1069.aux_eq_zero_lem_86]
      · linarith [sc.aux_sym_3445]
      · intro o
        simp only [auxDef_5517, auxDef_10709, dif_neg h, Nat.cast_one, one_mul, add_zero, ne_eq, not_not]
  have hfix : aux_sym_1256.aux_sym_34 (fun o γ => X γ o) (Λ.aux_sym_283 X) := by
    intro g hg
    show g • aux_sym_4518 Finset.univ (fun γ => Λ.part γ (X γ)) = aux_sym_4518 Finset.univ (fun γ => Λ.part γ (X γ))
    rw [eq_of_finset_lem_52]
    congr 1
    funext γ
    exact (Λ.fix γ (X γ) (hXs γ)).mono (fun t t' h => congrFun h γ) g hg
  exact ⟨h_step_45126, hXs, hpr, hfix⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs1370
