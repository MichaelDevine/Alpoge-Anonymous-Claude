import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart8

namespace Deduction

namespace ArtinGaloisNs1706

open NumberField NumberField.InfinitePlace

noncomputable section

private theorem card_le_lem_196 {F : Type} [Field F] {q : ℕ} (hq : 1 < q)
    (h : ∀ y : F, y ^ q = y) : Finite F ∧ Nat.card F ≤ q := by
  classical
  set P : Polynomial F := Polynomial.X ^ q - Polynomial.X with hP
  have coeff_ne_zero_of_val_lem : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hq
  have hmem : ∀ y : F, y ∈ P.roots.toFinset := by
    intro y
    rw [Multiset.mem_toFinset, Polynomial.mem_roots coeff_ne_zero_of_val_lem, Polynomial.IsRoot.def, hP]
    simp [h y]
  have hinj : Function.Injective (fun y : F => (⟨y, hmem y⟩ : {z // z ∈ P.roots.toFinset})) :=
    fun a b hab => congrArg Subtype.val hab
  refine ⟨Finite.of_injective _ hinj, ?_⟩
  calc Nat.card F ≤ Nat.card {z // z ∈ P.roots.toFinset} := Nat.card_le_card_of_injective _ hinj
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := Polynomial.card_roots' _
    _ = q := FiniteField.X_pow_card_sub_X_natDegree_eq F hq


private theorem artin_galois_eq_of_ideal_lem_2 {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] (Q : Ideal (𝓞 L)) (h : Q.inertia Gal(L/K) = ⊥) :
    Q.inertia Gal(L/E) = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  rw [Subgroup.mem_bot]
  have hg' : g.restrictScalars K ∈ Q.inertia Gal(L/K) := by
    rw [Ideal.mem_inertia] at hg ⊢
    intro x
    exact hg x
  rw [h, Subgroup.mem_bot] at hg'
  exact AlgEquiv.restrictScalars_injective K (hg'.trans rfl)

private theorem artin_galois_not_of_galois_ideal_lem {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] [IsGalois E L] {p : Ideal (𝓞 K)}
    (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K L p) (Y : Ideal (𝓞 E)) (hY : Y.under (𝓞 K) = p) :
    ¬ IsInfPlaceIdealIdealExistsPred E L Y := by
  rintro ⟨Q, hQ, h_step_hyp_59902, coeff_ne_zero_of_val_lem⟩
  have hQp : Q.under (𝓞 K) = p := by
    rw [← Ideal.under_under (B := 𝓞 E), h_step_hyp_59902, hY]
  have := hQ
  exact coeff_ne_zero_of_val_lem (artin_galois_eq_of_ideal_lem_2 Q (artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp Q hQp))


private theorem card_eq_of_galois_ideal_lem {K E L : Type} [Field K] [NumberField K] [Field E]
    [NumberField E] [Field L] [NumberField L] [Algebra K E] [Algebra E L] [Algebra K L]
    [IsScalarTower K E L] [IsGalois K L] (σ : Gal(L/K)) (hfix : ∀ x : E, σ (algebraMap E L x) = algebraMap E L x)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] (hσ : IsArithFrobAt (𝓞 K) σ Q) :
    Nat.card (𝓞 E ⧸ Q.under (𝓞 E)) = Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) := by
  classical
  set q := Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) with hq
  have : Finite (𝓞 K ⧸ Q.under (𝓞 K)) := AlgHom.IsArithFrobAt.finite_quotient hσ
  have hXm : (Q.under (𝓞 E)).IsMaximal := Ideal.IsMaximal.under (𝓞 E) Q
  have matrix_linear_eq_lem_7668 : (Q.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under (𝓞 K) Q
  have polynomial_rings_eq_lem_774 : 1 < q := Finite.one_lt_card
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ y : 𝓞 E ⧸ Q.under (𝓞 E), y ^ q = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 := hσ (algebraMap (𝓞 E) (𝓞 L) x)
    have h2 : MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) σ (algebraMap (𝓞 E) (𝓞 L) x) =
        algebraMap (𝓞 E) (𝓞 L) x := by
      apply RingOfIntegers.ext
      have hc : ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L) = algebraMap E L (x : E) := by
        change algebraMap (𝓞 L) L (algebraMap (𝓞 E) (𝓞 L) x) = _
        rw [← IsScalarTower.algebraMap_apply (𝓞 E) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 E) E L]
      change σ ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L) = ((algebraMap (𝓞 E) (𝓞 L) x : 𝓞 L) : L)
      rw [hc, hfix]
    rw [h2, ← map_pow, ← map_sub] at h1
    rw [← map_pow, Ideal.Quotient.eq]
    have h3 : x - x ^ q ∈ Q.under (𝓞 E) := h1
    rw [← neg_sub]
    exact (Q.under (𝓞 E)).neg_mem h3
  let _ : Field (𝓞 E ⧸ Q.under (𝓞 E)) := Ideal.Quotient.field _
  have hfin := card_le_lem_196 (F := 𝓞 E ⧸ Q.under (𝓞 E)) polynomial_rings_eq_lem_774 witt_subspace_prop_of_mvpoly_poly_lem_138
  apply le_antisymm hfin.2
  rw [hq, ← Ideal.under_under (B := 𝓞 E) Q]
  have : Finite (𝓞 E ⧸ Q.under (𝓞 E)) := hfin.1
  exact Nat.card_le_card_of_injective
    (Ideal.quotientMap (Q.under (𝓞 E)) (algebraMap (𝓞 K) (𝓞 E)) le_rfl)
    Ideal.quotientMap_injective

theorem ideal_eq_of_galois_lem {K L' : Type} [Field K] [NumberField K] [Field L'] [NumberField L']
    [Algebra K L'] [IsGalois K L'] (hab : ∀ a b : Gal(L'/K), a * b = b * a)
    (H : Subgroup Gal(L'/K)) {p : Ideal (𝓞 K)} (hp : p.IsMaximal) (h_sum_eq_zero_hyp : ¬ IsInfPlaceIdealIdealExistsPred K L' p)
    (hF : convexMeasureDef_12 K L' p ∈ H) (P' : Ideal (𝓞 L')) [P'.IsMaximal] (hP' : P'.under (𝓞 K) = p) :
    Ideal.relNorm (𝓞 K) (P'.under (𝓞 (IntermediateField.fixedField H))) = p ∧
      ¬ IsInfPlaceIdealIdealExistsPred (IntermediateField.fixedField H) L' (P'.under (𝓞 (IntermediateField.fixedField H))) ∧
      (convexMeasureDef_12 (IntermediateField.fixedField H) L'
        (P'.under (𝓞 (IntermediateField.fixedField H)))).restrictScalars K = convexMeasureDef_12 K L' p := by
  have hσ : IsArithFrobAt (𝓞 K) (convexMeasureDef_12 K L' p) P' := artin_galois_prop_of_galois_ideal_lem hab hp h_sum_eq_zero_hyp P' hP'
  have hfix : ∀ x : IntermediateField.fixedField H,
      convexMeasureDef_12 K L' p (algebraMap (IntermediateField.fixedField H) L' x) =
        algebraMap (IntermediateField.fixedField H) L' x :=
    fun x => (IntermediateField.mem_fixedField_iff H _).mp x.2 _ hF
  have hcard := card_eq_of_galois_ideal_lem (E := IntermediateField.fixedField H) (convexMeasureDef_12 K L' p) hfix P' hσ
  have core_arithmetic_prop_lem_2620 : P'.inertia Gal(L'/K) = ⊥ := artin_galois_eq_of_galois_ideal_lem_10 h_sum_eq_zero_hyp P' hP'
  have h_le_hyp_15196 : (P'.under (𝓞 (IntermediateField.fixedField H))).under (𝓞 K) = p := by
    rw [Ideal.under_under, hP']
  refine ⟨?_, artin_galois_not_of_galois_ideal_lem h_sum_eq_zero_hyp _ h_le_hyp_15196, ?_⟩
  · have : (P'.under (𝓞 (IntermediateField.fixedField H))).LiesOver p := ⟨h_le_hyp_15196.symm⟩
    obtain ⟨s, hs⟩ := Ideal.exists_relNorm_eq_pow_of_isPrime
      (P'.under (𝓞 (IntermediateField.fixedField H))) p
    have h1 := Ideal.absNorm_relNorm (𝓞 K) (𝓞 (IntermediateField.fixedField H)) (P'.under (𝓞 (IntermediateField.fixedField H)))
    rw [hs, map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply, Ideal.absNorm_apply,
      Submodule.cardQuot_apply, hcard, hP'] at h1
    have : Finite (𝓞 K ⧸ p) := hP' ▸ AlgHom.IsArithFrobAt.finite_quotient hσ
    have polynomial_rings_eq_lem_774 : 1 < Nat.card (𝓞 K ⧸ p) := Finite.one_lt_card
    have hs1 : s = 1 := Nat.pow_right_injective polynomial_rings_eq_lem_774 (by simpa using h1)
    rw [hs, hs1, pow_one]
  · let τ : Gal(L'/IntermediateField.fixedField H) :=
      AlgEquiv.ofRingEquiv (f := (convexMeasureDef_12 K L' p).toRingEquiv) hfix
    have hτ : τ.restrictScalars K = convexMeasureDef_12 K L' p := AlgEquiv.ext fun _ => rfl
    have h_step_hyp_51694 : ∀ a b : Gal(L'/IntermediateField.fixedField H), a * b = b * a :=
      fun a b => AlgEquiv.restrictScalars_injective K (hab (a.restrictScalars K) (b.restrictScalars K))
    have h_mem_hyp_1220 : IsArithFrobAt (𝓞 (IntermediateField.fixedField H)) τ P' := by
      intro x
      rw [hcard]
      exact hσ x
    rw [artin_galois_eq_of_galois_ideal_lem_4 h_step_hyp_51694 P' (artin_galois_eq_of_ideal_lem_2 P' core_arithmetic_prop_lem_2620) τ h_mem_hyp_1220]
    exact hτ

end

end ArtinGaloisNs1706

end Deduction
