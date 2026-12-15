import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionMatrixLinearNs1928
import Proofs.ArtinGalois.DeductionArtinGalois1438
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart18
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart12

namespace Deduction
namespace ArtinGaloisNs2122

open NumberField IsDedekindDomain
open scoped Pointwise

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

private lemma artin_galois_mem_lem_326 (σ : Gal(L/K)) (g : Gal(L/artinGaloisDef_1438 σ)) :
    g.restrictScalars K ∈ Subgroup.zpowers σ := by
  have h : g.restrictScalars K ∈ (artinGaloisDef_1438 σ).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro y hy
    exact g.commutes ⟨y, hy⟩
  have h2 : (artinGaloisDef_1438 σ).fixingSubgroup = Subgroup.zpowers σ :=
    IntermediateField.fixingSubgroup_fixedField _
  rwa [h2] at h

private lemma artin_galois_eq_of_ideal_lem_6 (σ : Gal(L/K)) (g : Gal(L/artinGaloisDef_1438 σ)) (Q : Ideal (𝓞 L)) :
    g • Q = (g.restrictScalars K) • Q := rfl

private lemma artin_galois_eq_of_ideal_lem_26 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    MulAction.stabilizer Gal(L/artinGaloisDef_1438 σ) Q = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [MulAction.mem_stabilizer_iff, artin_galois_eq_of_ideal_lem_6]
  have h := artin_galois_mem_lem_326 σ g
  rw [← artin_galois_eq_of_ideal_lem_40 hI hσ] at h
  exact MulAction.mem_stabilizer_iff.mp h

private lemma artin_galois_eq_of_ideal_lem_24 (σ : Gal(L/K)) (Q : Ideal (𝓞 L))
    (hI : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/artinGaloisDef_1438 σ) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  have h : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    exact hg
  rw [hI, Subgroup.mem_bot] at h
  ext y
  exact congrArg (fun τ : Gal(L/K) => τ y) h

private lemma artin_galois_eq_of_ideal_lem_74 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Q.inertiaDeg (𝓞 (artinGaloisDef_1438 σ)) = orderOf σ := by
  have h := Ideal.card_stabilizer_eq_card_inertia_mul_finrank (G := Gal(L/artinGaloisDef_1438 σ))
    (Q.under (𝓞 (artinGaloisDef_1438 σ))) Q
  rw [artin_galois_eq_of_ideal_lem_26 σ Q hI hσ, artin_galois_eq_of_ideal_lem_24 σ Q hI, Subgroup.card_top, Subgroup.card_bot,
    one_mul, finrank_card_eq_lem_12] at h
  exact h.symm

private lemma artin_galois_eq_of_ideal_lem_4 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    (Q.under (𝓞 (artinGaloisDef_1438 σ))).inertiaDeg (𝓞 K) = 1 := by
  have ht := Ideal.inertiaDeg_tower (R := 𝓞 K) (Q.under (𝓞 (artinGaloisDef_1438 σ))) Q
  rw [artin_galois_eq_of_ideal_lem_74 σ Q hI hσ, ← artin_galois_eq_of_ideal_lem_62 hI hσ] at ht
  have hpos : 0 < orderOf σ := orderOf_pos σ
  exact (Nat.eq_of_mul_eq_mul_right hpos (ht.symm.trans (one_mul _).symm))

private lemma ideal_norm_ideal_eq_lem_10 (σ : Gal(L/K)) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (hI : Q.inertia Gal(L/K) = ⊥) (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Ideal.absNorm (Q.under (𝓞 (artinGaloisDef_1438 σ))) = Ideal.absNorm (Q.under (𝓞 K)) := by
  have h := Ideal.absNorm_pow_inertiaDeg ((Q.under (𝓞 (artinGaloisDef_1438 σ))).under (𝓞 K))
    (Q.under (𝓞 (artinGaloisDef_1438 σ)))
  rw [artin_galois_eq_of_ideal_lem_4 σ Q hI hσ, pow_one, Ideal.under_under] at h
  exact h.symm

theorem ideal_norm_ideal_eq_of_prime_spectrum_lem_16 {σ : Gal(L/K)} {x : ℝ} {Q : HeightOneSpectrum (𝓞 L)}
    (hQ : Q ∈ IsPrimeSpectrumIdealNormIdealLePred10 σ x) :
    Ideal.absNorm (primeSpectrumDef_26 (artinGaloisDef_1438 σ) Q).asIdeal = Ideal.absNorm (Q.asIdeal.under (𝓞 K)) := by
  have := Q.isMaximal
  exact ideal_norm_ideal_eq_lem_10 σ Q.asIdeal hQ.1 hQ.2.1

theorem ideal_norm_ideal_abs_le_lem (σ : Gal(L/K)) (x : ℝ) :
    Set.MapsTo (primeSpectrumDef_26 (artinGaloisDef_1438 σ)) (IsPrimeSpectrumIdealNormIdealLePred10 σ x)
      {w | w ∈ primeSpectrumGaloisDef (primeSpectrumDef_8 σ) ∧ (Ideal.absNorm w.asIdeal : ℝ) ≤ x} := by
  intro Q hQ
  have := Q.isMaximal
  have habs := ideal_norm_ideal_eq_of_prime_spectrum_lem_16 hQ
  refine ⟨⟨Q.asIdeal, Q.isMaximal, rfl, artin_galois_eq_of_ideal_lem_24 σ Q.asIdeal hQ.1, ?_⟩, ?_⟩
  · intro y
    have hc : Nat.card (𝓞 (artinGaloisDef_1438 σ) ⧸ Q.asIdeal.under (𝓞 (artinGaloisDef_1438 σ))) =
        Nat.card (𝓞 K ⧸ Q.asIdeal.under (𝓞 K)) := by
      rw [← Submodule.cardQuot_apply, ← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
        ← Ideal.absNorm_apply]
      exact habs
    have hy : (MulSemiringAction.toAlgHom (𝓞 (artinGaloisDef_1438 σ)) (𝓞 L) (primeSpectrumDef_8 σ)) y =
        (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ) y := by
      apply RingOfIntegers.ext
      exact card_eq_lem_406 σ (y : L)
    rw [hy, hc]
    exact hQ.2.1 y
  · rw [habs]
    exact hQ.2.2

theorem artin_galois_prop_lem_554 (σ : Gal(L/K)) (x : ℝ) :
    Set.InjOn (primeSpectrumDef_26 (artinGaloisDef_1438 σ)) (IsPrimeSpectrumIdealNormIdealLePred10 σ x) := by
  intro Q₁ hQ₁ Q₂ _ h
  have := Q₁.isMaximal
  have hw : Q₁.asIdeal.under (𝓞 (artinGaloisDef_1438 σ)) = Q₂.asIdeal.under (𝓞 (artinGaloisDef_1438 σ)) :=
    congrArg HeightOneSpectrum.asIdeal h
  have : Q₂.asIdeal.LiesOver (Q₁.asIdeal.under (𝓞 (artinGaloisDef_1438 σ))) := ⟨hw⟩
  obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (Q₁.asIdeal.under (𝓞 (artinGaloisDef_1438 σ))) Q₁.asIdeal Q₂.asIdeal Gal(L/artinGaloisDef_1438 σ)
  have hs : g ∈ MulAction.stabilizer Gal(L/artinGaloisDef_1438 σ) Q₁.asIdeal := by
    rw [artin_galois_eq_of_ideal_lem_26 σ Q₁.asIdeal hQ₁.1 hQ₁.2.1]
    exact Subgroup.mem_top g
  rw [MulAction.mem_stabilizer_iff.mp hs] at hg
  exact HeightOneSpectrum.ext hg

end

end ArtinGaloisNs2122
end Deduction
