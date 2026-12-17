import Mathlib
import Proofs.ZetaAndIdealCharacterConditions
import Proofs.Integration.IntegralGaloisNumberField3
import Proofs.Galois.GaloisIntermediateFieldNumberField52
import Proofs.Galois.GaloisNumberFieldPlaceEq44
import Proofs.Galois.GaloisNumberFieldIdeal16

namespace AuxNs288
namespace AuxNs4586

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma subgroup_mem_lem_3 (σ : Gal(L/K)) (g : Gal(L/intermediateFieldSubgroupDef_2 σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (intermediateFieldSubgroupDef_2 σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (intermediateFieldSubgroupDef_2 σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma eq_of_ideal_lem_11 (σ : Gal(L/K)) (g : Gal(L/intermediateFieldSubgroupDef_2 σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma eq_of_ideal_lem_30 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/intermediateFieldSubgroupDef_2 σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, eq_of_ideal_lem_11]
  have h := subgroup_mem_lem_3 σ g
  rw [← subgroup_eq_of_ideal_lem hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma eq_of_ideal_lem_28 (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/intermediateFieldSubgroupDef_2 σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma place_eq_of_ideal_lem_5 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (intermediateFieldSubgroupDef_2 σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/intermediateFieldSubgroupDef_2 σ))
    (Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) Q
  rw [eq_of_ideal_lem_30 σ Q hI hσ, eq_of_ideal_lem_28 σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, card_eq_lem_69] at h
  exact h.symm

private lemma place_eq_of_ideal_lem_2 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) Q
  rw [place_eq_of_ideal_lem_5 σ Q hI hσ, ← place_eq_of_ideal_lem_4 hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma ideal_eq_lem_23 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ))).under (𝓞 K))
    (Q.under (𝓞 (intermediateFieldSubgroupDef_2 σ)))
  rw [place_eq_of_ideal_lem_2 σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem ideal_eq_lem_45 {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ idealDef_78 σ x) :
    Ideal.absNorm (idealDef_38 (intermediateFieldSubgroupDef_2 σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact ideal_eq_lem_23 σ Q.asIdeal hQ.1 hQ.2.1

theorem ideal_le_lem_49 (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (idealDef_38 (intermediateFieldSubgroupDef_2 σ)) (idealDef_78 σ x)
      {w | w ∈ galoisNumberFieldIdealDef (intermediateFieldSubgroupDef σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := ideal_eq_lem_45 hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, eq_of_ideal_lem_28 σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (intermediateFieldSubgroupDef_2 σ) ⧸ Q.asIdeal.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (intermediateFieldSubgroupDef_2 σ)) (𝓞 L) (intermediateFieldSubgroupDef σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact aux_eq_lem_9547 σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem aux_lem_5783 (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (idealDef_38 (intermediateFieldSubgroupDef_2 σ)) (idealDef_78 σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (intermediateFieldSubgroupDef_2 σ)) = Q₂.asIdeal.under (𝓞 (intermediateFieldSubgroupDef_2 σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (intermediateFieldSubgroupDef_2 σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/intermediateFieldSubgroupDef_2 σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/intermediateFieldSubgroupDef_2 σ) Q₁.asIdeal := by
    rw [eq_of_ideal_lem_30 σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end AuxNs4586
end AuxNs288
