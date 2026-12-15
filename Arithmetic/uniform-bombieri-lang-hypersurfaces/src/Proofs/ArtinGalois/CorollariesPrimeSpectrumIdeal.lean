module
public import Proofs.ArtinGalois.CorollariesArtinGaloisGalois

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups


open scoped Pointwise

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

private def primeSpectrumIdealPrimeSpectrumDef_4 (τ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) : HeightOneSpectrum (𝓞 L) where
  asIdeal := τ • w.asIdeal
  isPrime := by rw [Ideal.pointwise_smul_eq_comap]; exact Ideal.comap_isPrime _ _
  ne_bot := by
    intro h
    apply w.ne_bot
    rw [← inv_smul_smul τ w.asIdeal, h, Ideal.pointwise_smul_def, Ideal.map_bot]

omit [NumberField K] [NumberField L] in
private theorem artin_galois_eq_of_prime_spectrum_lem_12 (τ ρ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) :
    primeSpectrumIdealPrimeSpectrumDef_4 (τ * ρ) w = primeSpectrumIdealPrimeSpectrumDef_4 τ (primeSpectrumIdealPrimeSpectrumDef_4 ρ w) :=
  HeightOneSpectrum.ext (mul_smul τ ρ w.asIdeal)

omit [NumberField K] in
private theorem artin_galois_eq_of_prime_spectrum_lem_8 (τ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) (r : 𝓞 L) :
    (primeSpectrumIdealPrimeSpectrumDef_4 τ w).intValuation (τ • r) = w.intValuation r := by
  by_cases hr : r = 0
  · subst hr
    simp
  have hr' : τ • r ≠ 0 := (smul_eq_zero_iff_eq τ).not.mpr hr
  rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ hr']
  have h_mem_hyp_2074 : Ideal.span {τ • r} = τ • Ideal.span {r} := by
    rw [Ideal.pointwise_smul_def, Ideal.map_span, Set.image_singleton]
    rfl
  have hmul : multiplicity (primeSpectrumIdealPrimeSpectrumDef_4 τ w).asIdeal (Ideal.span {τ • r}) =
      multiplicity w.asIdeal (Ideal.span {r}) := by
    rw [h_mem_hyp_2074]
    simp only [multiplicity]
    exact congrArg _ (emultiplicity_map_eq (MulDistribMulAction.toMulEquiv (Ideal (𝓞 L)) τ))
  rw [hmul]

omit [NumberField K] in
private theorem val_eq_of_prime_spectrum_lem_66 (τ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    (primeSpectrumIdealPrimeSpectrumDef_4 τ w).valuation L (τ x) = w.valuation L x := by
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L) x
  have hc : ∀ r : 𝓞 L, τ (algebraMap (𝓞 L) L r) = algebraMap (𝓞 L) L (τ • r) := fun r => rfl
  rw [map_div₀, hc, hc, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, artin_galois_eq_of_prime_spectrum_lem_8, artin_galois_eq_of_prime_spectrum_lem_8]

omit [NumberField K] in
private theorem artin_galois_prop_of_prime_spectrum_lem_30 {l : ℕ} {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[K] L}
    (h : IsPrimeSpectrumPropPred18 l w σ) (τ : L ≃ₐ[K] L) : IsPrimeSpectrumPropPred18 l (primeSpectrumIdealPrimeSpectrumDef_4 τ w) (τ * σ * τ⁻¹) := by
  intro x hx
  obtain ⟨y, rfl⟩ := τ.surjective x
  rw [val_eq_of_prime_spectrum_lem_66] at hx
  have hxy : (τ * σ * τ⁻¹) (τ y) - τ y ^ l = τ (σ y - y ^ l) := by
    simp [AlgEquiv.mul_apply, map_sub, map_pow]
  rw [hxy, val_eq_of_prime_spectrum_lem_66]
  exact h y hx

omit [NumberField K] [NumberField L] in
private theorem ideal_eq_of_prime_spectrum_lem_34 (τ : L ≃ₐ[K] L) (w : HeightOneSpectrum (𝓞 L)) :
    (primeSpectrumIdealPrimeSpectrumDef_4 τ w).asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) =
      w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) := by
  ext a
  change algebraMap (𝓞 K) (𝓞 L) a ∈ τ • w.asIdeal ↔ algebraMap (𝓞 K) (𝓞 L) a ∈ w.asIdeal
  rw [Ideal.pointwise_smul_eq_comap, Ideal.mem_comap]
  change τ⁻¹ • algebraMap (𝓞 K) (𝓞 L) a ∈ w.asIdeal ↔ _
  have hfix : τ⁻¹ • algebraMap (𝓞 K) (𝓞 L) a = algebraMap (𝓞 K) (𝓞 L) a := by
    apply RingOfIntegers.ext
    change τ⁻¹ (algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)) =
      algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      AlgEquiv.commutes]
  rw [hfix]


private theorem artin_galois_eq_of_prime_spectrum_galois_lem [FiniteDimensional K L] [IsGalois K L] {q : HeightOneSpectrum (𝓞 K)}
    {w w' : HeightOneSpectrum (𝓞 L)} (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) : ∃ τ : L ≃ₐ[K] L, primeSpectrumIdealPrimeSpectrumDef_4 τ w = w' := by
  have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have : w'.asIdeal.LiesOver q.asIdeal := ⟨hw'.symm⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup q.asIdeal w.asIdeal w'.asIdeal (L ≃ₐ[K] L)
  exact ⟨τ, HeightOneSpectrum.ext hτ⟩

theorem finrank_prop_of_prime_spectrum_galois_lem {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (q : HeightOneSpectrum (𝓞 K)) (l : ℕ) (hl : l.Prime)
    (hq : Ideal.absNorm q.asIdeal = l) (w₀ : HeightOneSpectrum (𝓞 L))
    (hw₀ : w₀.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal) (σ₀ : L ≃ₐ[K] L)
    (h_step_hyp_41162 : IsPrimeSpectrumPropPred18 l w₀ σ₀) (H : Subgroup (L ≃ₐ[K] L)) (c₀ : ℕ) (hH : H.index ≤ c₀)
    (P : (L ≃ₐ[K] L) → Prop) (hP : ∀ τ ∈ H, P (τ * σ₀ * τ⁻¹)) :
    (finrank K L : ℝ) ≤ c₀ * ∑ᶠ (w) (_ : w ∈ {w : HeightOneSpectrum (𝓞 L) |
        w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal ∧ ∃ σ, IsPrimeSpectrumPropPred18 l w σ ∧ P σ}),
      (w.asIdeal.ramificationIdx (𝓞 K) *
        w.asIdeal.inertiaDeg (𝓞 K) : ℝ) := by
  classical
  set S := {w : HeightOneSpectrum (𝓞 L) |
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal ∧ ∃ σ, IsPrimeSpectrumPropPred18 l w σ ∧ P σ}
  set T := {w : HeightOneSpectrum (𝓞 L) |
    w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal}
  set E := w₀.asIdeal.ramificationIdx (𝓞 K) * w₀.asIdeal.inertiaDeg (𝓞 K) with hE
  have : w₀.asIdeal.LiesOver q.asIdeal := ⟨hw₀.symm⟩
  have hconst : ∀ w ∈ T, w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) = E := by
    intro w hw
    have : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
    rw [Ideal.ramificationIdx_eq_of_isGaloisGroup q.asIdeal w.asIdeal w₀.asIdeal (L ≃ₐ[K] L),
      Ideal.inertiaDeg_eq_of_isGaloisGroup q.asIdeal w.asIdeal w₀.asIdeal (L ≃ₐ[K] L)]
  have hST : S ⊆ T := fun w hw => hw.1
  have hTfin : T.Finite := (Set.finite_range fun τ : L ≃ₐ[K] L => primeSpectrumIdealPrimeSpectrumDef_4 τ w₀).subset
    fun w hw => artin_galois_eq_of_prime_spectrum_galois_lem hw₀ hw
  have h_finite_hyp_166 : S.Finite := hTfin.subset hST
  have hsum : ∑ᶠ (w) (_ : w ∈ S), (w.asIdeal.ramificationIdx (𝓞 K) * w.asIdeal.inertiaDeg (𝓞 K) : ℝ) =
      S.ncard * E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_166, Set.ncard_eq_toFinset_card S h_finite_hyp_166,
      Finset.sum_congr rfl (g := fun _ => (E : ℝ)), Finset.sum_const, nsmul_eq_mul]
    intro w hw
    rw [← hconst w (hST ((Set.Finite.mem_toFinset h_finite_hyp_166).mp hw))]
    push_cast
    rfl
  have hTcard : T.ncard = (Ideal.primesOver q.asIdeal (𝓞 L)).ncard := by
    rw [← Set.ncard_image_of_injective T (fun a b h => HeightOneSpectrum.ext h)]
    congr 1
    ext I
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hI, hIq⟩
      have coeff_ne_zero_of_val_lem : I ≠ ⊥ := by
        rintro rfl
        apply q.ne_bot
        rw [hIq.over, Ideal.under_def, Ideal.comap_bot_of_injective _
          (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact ⟨⟨I, hI, coeff_ne_zero_of_val_lem⟩, hIq.over.symm, rfl⟩
  have h_ncard_hyp_4 : T.ncard * E = finrank K L := by
    have h := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn q.asIdeal (𝓞 L) (L ≃ₐ[K] L)
    rw [Ideal.ramificationIdxIn_eq_ramificationIdx q.asIdeal w₀.asIdeal (L ≃ₐ[K] L),
      Ideal.inertiaDegIn_eq_inertiaDeg q.asIdeal w₀.asIdeal (L ≃ₐ[K] L),
      IsGalois.card_aut_eq_finrank] at h
    rw [hTcard, hE, h]
  set O := Set.range fun τ : H => primeSpectrumIdealPrimeSpectrumDef_4 (τ : L ≃ₐ[K] L) w₀
  have h_step_hyp_34482 : O ⊆ S := by
    rintro _ ⟨τ, rfl⟩
    exact ⟨(ideal_eq_of_prime_spectrum_lem_34 _ _).trans hw₀, _, artin_galois_prop_of_prime_spectrum_lem_30 h_step_hyp_41162 τ, hP τ τ.2⟩
  have h_card_hyp_132 : T.ncard ≤ H.index * O.ncard := by
    let φ : ((L ≃ₐ[K] L) ⧸ H) × O → T := fun p =>
      ⟨primeSpectrumIdealPrimeSpectrumDef_4 p.1.out p.2.1, (ideal_eq_of_prime_spectrum_lem_34 _ _).trans (hST (h_step_hyp_34482 p.2.2))⟩
    have hφ : Function.Surjective φ := by
      rintro ⟨w, hw⟩
      obtain ⟨τ, rfl⟩ := artin_galois_eq_of_prime_spectrum_galois_lem hw₀ hw
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H τ
      refine ⟨((τ : (L ≃ₐ[K] L) ⧸ H), ⟨primeSpectrumIdealPrimeSpectrumDef_4 ((h⁻¹ : H) : L ≃ₐ[K] L) w₀, h⁻¹, rfl⟩), ?_⟩
      apply Subtype.ext
      change primeSpectrumIdealPrimeSpectrumDef_4 (Quotient.out (τ : (L ≃ₐ[K] L) ⧸ H)) (primeSpectrumIdealPrimeSpectrumDef_4 ((h⁻¹ : H) : L ≃ₐ[K] L) w₀) = _
      rw [← artin_galois_eq_of_prime_spectrum_lem_12, hh, Subgroup.coe_inv, mul_inv_cancel_right]
    have h_eq_hyp_5090 : O.Finite := Set.finite_range _
    have := h_eq_hyp_5090.to_subtype
    have := Nat.card_le_card_of_surjective φ hφ
    rwa [Nat.card_prod, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Subgroup.index] at this
  have h_ncard_le_hyp_22 : O.ncard ≤ S.ncard := Set.ncard_le_ncard h_step_hyp_34482 h_finite_hyp_166
  have hle : T.ncard * E ≤ c₀ * S.ncard * E :=
    Nat.mul_le_mul_right _ (h_card_hyp_132.trans (Nat.mul_le_mul hH h_ncard_le_hyp_22))
  rw [hsum, ← h_ncard_hyp_4]
  calc ((T.ncard * E : ℕ) : ℝ) ≤ ((c₀ * S.ncard * E : ℕ) : ℝ) := by exact_mod_cast hle
    _ = c₀ * (S.ncard * E) := by push_cast; ring

end Corollaries
