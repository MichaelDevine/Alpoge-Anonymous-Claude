import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.CoreArithmetic.DeductionCoreArithmetic1248
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart7
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart2

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem finrank_card_mem_of_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    IsCoreArithmeticEqPred2728 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M) ∧
      cardDef_8 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / idealCardIdealDef K M p : ℕ) : ℚ) * 2 ^ (IsInfPlaceIdealExistsPred K M).card /
          Module.finrank K M := by
  classical
  have h_step_hyp_12912 : σ ^ Module.finrank K M = 1 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have hle := artin_galois_le_of_ideal_lem (K := K) (M := M) S
  set σA := artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (infPlaceDef_28 M) (ideal_mem_lem_186 σ) with h_step_hyp_31414
  set h_step_hyp_53762 := artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ) with h_ne_zero_hyp_1136
  set h_step_hyp_42540 := artinGaloisDef_1492 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (infPlaceDef_28 M) (artin_galois_mem_of_ideal_lem_42 S σ)
    (ideal_mem_lem_186 σ) with h_step_hyp_63108
  let f : Additive (infPlaceDef_28 M) →+ Additive (idealIdealDef_60 K M S) :=
    MonoidHom.toAdditive (Subgroup.inclusion hle)
  let g : Additive (idealIdealDef_60 K M S) →+
      Additive (idealIdealDef_60 K M S ⧸ (infPlaceDef_28 M).subgroupOf (idealIdealDef_60 K M S)) :=
    MonoidHom.toAdditive (QuotientGroup.mk' _)
  have hf : Function.Injective f := fun a b h => Subgroup.inclusion_injective hle h
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨b, hb⟩ := QuotientGroup.mk'_surjective _ (Additive.toMul y)
    exact ⟨Additive.ofMul b, hb⟩
  have hfg : Function.Exact f g := by
    intro y
    change QuotientGroup.mk' _ (Additive.toMul y) = 1 ↔ _
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    constructor
    · intro h
      exact ⟨Additive.ofMul ⟨_, h⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact (Additive.toMul a).2
  have hfσ : ∀ a, f (σA a) = h_step_hyp_53762 (f a) := fun a => rfl
  have h_step_hyp_31686 : ∀ b, g (h_step_hyp_53762 b) = h_step_hyp_42540 (g b) := fun b => rfl
  have h_step_hyp_28920 : ∀ (k : ℕ) (b : Additive (idealIdealDef_60 K M S)),
      ((Additive.toMul ((⇑h_step_hyp_53762)^[k] b) : idealIdealDef_60 K M S) : Mˣ) =
        IsArtinGaloisMemPred34 K M (σ ^ k) (Additive.toMul b : idealIdealDef_60 K M S) := by
    intro k b
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      change IsArtinGaloisMemPred34 K M σ ((Additive.toMul ((⇑h_step_hyp_53762)^[k] b) : idealIdealDef_60 K M S) : Mˣ) = _
      rw [ih]
      rfl
  have hB : h_step_hyp_53762 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun b => ?_
    change (⇑h_step_hyp_53762)^[Module.finrank K M] b = b
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [h_step_hyp_28920, h_step_hyp_12912]
    rfl
  have hA : σA ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun a => hf ?_
    change f ((⇑σA)^[Module.finrank K M] a) = f a
    rw [(Function.Semiconj.iterate_right (f := f) hfσ (Module.finrank K M)) a]
    change (h_step_hyp_53762 ^ Module.finrank K M) (f a) = f a
    rw [hB]
    rfl
  have hC : h_step_hyp_42540 ^ Module.finrank K M = 1 := by
    refine AddMonoidHom.ext fun c => ?_
    obtain ⟨b, rfl⟩ := hg c
    change (⇑h_step_hyp_42540)^[Module.finrank K M] (g b) = g b
    rw [← (Function.Semiconj.iterate_right (f := g) h_step_hyp_31686 (Module.finrank K M)) b]
    change g ((h_step_hyp_53762 ^ Module.finrank K M) b) = g b
    rw [hB]
    rfl
  obtain ⟨h_step_hyp_352, h_le_hyp_10526⟩ := finrank_card_eq_lem_6 σ hσ
  obtain ⟨hCf, h_step_hyp_5396⟩ := finrank_prod_mem_of_ideal_lem σ hσ S hS
  obtain ⟨hBf, h_step_hyp_25968⟩ :=
    (core_arithmetic_prop_of_inj_surj_lem σA h_step_hyp_53762 h_step_hyp_42540 (Module.finrank K M) f g hf hg hfg hfσ h_step_hyp_31686 hA hB hC).1 h_step_hyp_352 hCf
  refine ⟨hBf, h_step_hyp_25968.trans ?_⟩
  rw [show cardDef_8 σA (Module.finrank K M) = _ from h_le_hyp_10526,
    show cardDef_8 h_step_hyp_42540 (Module.finrank K M) = _ from h_step_hyp_5396]
  ring

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
