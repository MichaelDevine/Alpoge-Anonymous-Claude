module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.ArtinGaloisNs2690LiftArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2690CardMemIdeal

@[expose] public section

namespace ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisGaloisNs

open NumberField IsDedekindDomain

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem prime_spectrum_ideal_norm_ideal_le_lem_12 (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) := by
  refine (Ideal.absNorm_ne_zero_iff v.asIdeal).1 ?_
  rw [Ne, Ideal.absNorm_eq_zero_iff]
  exact v.ne_bot

theorem ideal_card_le_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) : 2 ≤ Nat.card (𝓞 F ⧸ v.asIdeal) := by
  haveI := prime_spectrum_ideal_norm_ideal_le_lem_12 v
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  letI := Ideal.Quotient.field v.asIdeal
  exact Finite.one_lt_card

theorem prime_spectrum_galois_eq_of_ideal_lem (I : Ideal (𝓞 F)) : Ideal.absNorm I = Nat.card (𝓞 F ⧸ I) := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]

section Galois

variable [IsGalois F E]

theorem ideal_card_eq_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [Q.LiesOver v.asIdeal] :
    Nat.card (𝓞 E ⧸ Q) = Nat.card (𝓞 F ⧸ v.asIdeal) ^ v.asIdeal.inertiaDegIn (𝓞 E) := by
  have hnorm := Ideal.absNorm_pow_inertiaDeg (p := v.asIdeal) (q := Q)
  rw [Ideal.absNorm_apply, Ideal.absNorm_apply, Submodule.cardQuot_apply,
    Submodule.cardQuot_apply] at hnorm
  rw [Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal Q Gal(E/F), hnorm]

theorem ideal_card_iff_of_prime_spectrum_lem (v : HeightOneSpectrum (𝓞 F)) (Q : Ideal (𝓞 E)) [Q.IsPrime]
    [hQ : Q.LiesOver v.asIdeal] (j : ℕ) :
    (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      v.asIdeal.inertiaDegIn (𝓞 E) ∣ j := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  haveI : Q.IsMaximal :=
    Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← hQ.over]; exact v.isMaximal)
  letI := Ideal.Quotient.field v.asIdeal
  letI := Ideal.Quotient.field Q
  haveI := prime_spectrum_ideal_norm_ideal_le_lem_12 v
  have norm_le_lem_540 := ideal_card_le_of_prime_spectrum_lem v
  have hcard := ideal_card_eq_of_prime_spectrum_lem v Q
  haveI : Finite (𝓞 E ⧸ Q) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ (by omega))
  letI : Fintype (𝓞 F ⧸ v.asIdeal) := Fintype.ofFinite _
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  letI : Algebra (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq hQ.over)
  haveI : Module.Finite (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Module.Finite.of_finite
  haveI : Algebra.IsAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) := Algebra.IsAlgebraic.of_finite _ _
  have h_eq_hyp_6618 : Fintype.card (𝓞 F ⧸ v.asIdeal) = Nat.card (𝓞 F ⧸ v.asIdeal) :=
    Nat.card_eq_fintype_card.symm
  have hrank : Module.finrank (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) = v.asIdeal.inertiaDegIn (𝓞 E) := by
    have h := Module.card_eq_pow_finrank (K := 𝓞 F ⧸ v.asIdeal) (V := 𝓞 E ⧸ Q)
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard] at h
    exact (Nat.pow_right_injective norm_le_lem_540 h).symm
  have hiff : (∀ y : 𝓞 E, y - y ^ (Nat.card (𝓞 F ⧸ v.asIdeal) ^ j) ∈ Q) ↔
      FiniteField.frobeniusAlgEquivOfAlgebraic (𝓞 F ⧸ v.asIdeal) (𝓞 E ⧸ Q) ^ j = 1 := by
    rw [DFunLike.ext_iff]
    simp only [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, h_eq_hyp_6618,
      AlgEquiv.one_apply]
    constructor
    · intro h z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hy := h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero] at hy
      exact hy.symm
    · intro h y
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      exact (h _).symm
  rw [hiff, ← orderOf_dvd_iff_pow_eq_one, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hrank]

theorem artin_galois_mem_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    {x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := E) v j | x.2 = 1}.ncard =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then (v.asIdeal.primesOver (𝓞 E)).ncard else 0 := by
  have h_closed_hyp_32 : {x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := E) v j | x.2 = 1} =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        (fun Q => (Q, (1 : Gal(E/F)))) '' v.asIdeal.primesOver (𝓞 E) else ∅ := by
    ext ⟨Q, x⟩
    split_ifs with hf
    · constructor
      · rintro ⟨⟨hQ, h_eq_hyp_7032, -⟩, hx⟩
        exact ⟨Q, ⟨hQ, ⟨h_eq_hyp_7032.symm⟩⟩, by rw [show x = 1 from hx]⟩
      · rintro ⟨Q', ⟨hQ', h_step_hyp_18084⟩, he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        refine ⟨⟨hQ', h_step_hyp_18084.over.symm, fun y => ?_⟩, rfl⟩
        rw [one_smul]
        exact (ideal_card_iff_of_prime_spectrum_lem v Q' j).2 hf y
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨⟨hQ, h_eq_hyp_7032, h⟩, hx⟩
      haveI := hQ
      haveI : Q.LiesOver v.asIdeal := ⟨h_eq_hyp_7032.symm⟩
      refine hf ((ideal_card_iff_of_prime_spectrum_lem v Q j).1 fun y => ?_)
      have hy := h y
      rwa [show x = 1 from hx, one_smul] at hy
  rw [h_closed_hyp_32]
  split_ifs
  · exact Set.ncard_image_of_injective _ fun a b h => (Prod.mk.inj h).1
  · exact Set.ncard_empty _

theorem artin_galois_prop_of_prime_spectrum_lem_26 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) :
    (IsPrimeSpectrumIdealPrimeMemPred (L := E) v j).ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard * v.asIdeal.ramificationIdxIn (𝓞 E) := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  obtain ⟨⟨Q, hQ, h_eq_hyp_7032⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
  haveI := hQ
  haveI := h_eq_hyp_7032
  have h1 := ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs2690.ideal_finrank_eq_of_prime_spectrum_galois_lem v j Q hQ h_eq_hyp_7032.over.symm
  have h_ncard_hyp_4 :=
    Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_ncard_hyp_4
  rw [ideal_card_eq_of_prime_spectrum_lem v Q, ← pow_mul, ← h_ncard_hyp_4] at h1
  have h2 := Nat.pow_right_injective (ideal_card_le_of_prime_spectrum_lem v) h1
  have hf : 0 < v.asIdeal.inertiaDegIn (𝓞 E) := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hd : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
    rw [← h_ncard_hyp_4, h0, mul_zero, mul_zero] at hd
    exact hd rfl
  exact Nat.eq_of_mul_eq_mul_left hf (by rw [← h2]; ring)

theorem prime_spectrum_ideal_ncard_eq_lem (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}.ncard =
      (v.asIdeal.primesOver (𝓞 E)).ncard := by
  have h_step_hyp_6472 : HeightOneSpectrum.asIdeal ''
      {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal} =
      v.asIdeal.primesOver (𝓞 E) := by
    ext Q
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.isPrime, ⟨hw.symm⟩⟩
    · rintro ⟨hQ, h_eq_hyp_7032⟩
      have coeff_ne_zero_of_val_lem : Q ≠ ⊥ := by
        intro h
        have core_arithmetic_eq_lem_15176 := h_eq_hyp_7032.over
        rw [h] at core_arithmetic_eq_lem_15176
        exact v.ne_bot (core_arithmetic_eq_lem_15176.trans
          (Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 E))))
      exact ⟨⟨Q, hQ, coeff_ne_zero_of_val_lem⟩, h_eq_hyp_7032.over.symm, rfl⟩
  rw [← h_step_hyp_6472, Set.ncard_image_of_injective _ fun a b h => HeightOneSpectrum.ext h]

theorem prime_spectrum_ideal_norm_ideal_le_lem_42 (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    ∑ᶠ (core_arithmetic_eq_lem_20546 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : core_arithmetic_eq_lem_20546.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ core_arithmetic_eq_lem_20546.2 ∧
          Ideal.absNorm core_arithmetic_eq_lem_20546.1.asIdeal ^ core_arithmetic_eq_lem_20546.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / core_arithmetic_eq_lem_20546.2 =
      if v.asIdeal.inertiaDegIn (𝓞 E) ∣ j then
        ((v.asIdeal.primesOver (𝓞 E)).ncard : ℂ) / ((j / v.asIdeal.inertiaDegIn (𝓞 E) : ℕ) : ℂ)
      else 0 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  set f := v.asIdeal.inertiaDegIn (𝓞 E) with h_step_hyp_3754
  set A := {w : HeightOneSpectrum (𝓞 E) | w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal}
    with h_step_hyp_56000
  have hf : 0 < f := by
    obtain ⟨⟨Q, hQ, h_eq_hyp_7032⟩⟩ := (inferInstance : Nonempty (v.asIdeal.primesOver (𝓞 E)))
    haveI := hQ
    haveI := h_eq_hyp_7032
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have h := ideal_card_eq_of_prime_spectrum_lem v Q
    rw [← h_step_hyp_3754, h0, pow_zero] at h
    haveI : Q.IsMaximal :=
      Ideal.isMaximal_of_isIntegral_of_isMaximal_under Q (by rw [← h_eq_hyp_7032.over]; exact v.isMaximal)
    letI := Ideal.Quotient.field Q
    haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero (by rw [h]; exact one_ne_zero)
    exact absurd h (Finite.one_lt_card (α := 𝓞 E ⧸ Q)).ne'
  have h2 : 2 ≤ Ideal.absNorm v.asIdeal := by rw [prime_spectrum_galois_eq_of_ideal_lem]; exact ideal_card_le_of_prime_spectrum_lem v
  have h_diff_on_diff_eventually_hyp : ∀ w ∈ A, ∀ k : ℕ,
      Ideal.absNorm w.asIdeal ^ k = Ideal.absNorm v.asIdeal ^ j ↔ f * k = j := by
    intro w hw k
    haveI : w.asIdeal.LiesOver v.asIdeal := ⟨hw.symm⟩
    have hw' : Ideal.absNorm w.asIdeal = Ideal.absNorm v.asIdeal ^ f := by
      rw [prime_spectrum_galois_eq_of_ideal_lem, prime_spectrum_galois_eq_of_ideal_lem, ideal_card_eq_of_prime_spectrum_lem v w.asIdeal]
    rw [hw', ← pow_mul]
    exact (Nat.pow_right_injective h2).eq_iff
  have h_finite_hyp_14 : A.Finite := ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs2690.abs_finite_lem_12 (K := F) E v
  have hS : {core_arithmetic_eq_lem_20546 : HeightOneSpectrum (𝓞 E) × ℕ |
      core_arithmetic_eq_lem_20546.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ core_arithmetic_eq_lem_20546.2 ∧
        Ideal.absNorm core_arithmetic_eq_lem_20546.1.asIdeal ^ core_arithmetic_eq_lem_20546.2 = Ideal.absNorm v.asIdeal ^ j} =
      if f ∣ j then (fun w => (w, j / f)) '' A else ∅ := by
    ext ⟨w, k⟩
    split_ifs with h_step_hyp_20038
    · constructor
      · rintro ⟨hw, -, hN⟩
        have hk := (h_diff_on_diff_eventually_hyp w hw k).1 hN
        refine ⟨w, hw, ?_⟩
        rw [← hk, Nat.mul_div_cancel_left k hf]
      · rintro ⟨w', hw', he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact ⟨hw', Nat.div_pos (Nat.le_of_dvd (by omega) h_step_hyp_20038) hf,
          (h_diff_on_diff_eventually_hyp w' hw' _).2 (Nat.mul_div_cancel' h_step_hyp_20038)⟩
    · refine iff_of_false ?_ (Set.notMem_empty _)
      rintro ⟨hw, -, hN⟩
      exact h_step_hyp_20038 ⟨k, ((h_diff_on_diff_eventually_hyp w hw k).1 hN).symm⟩
  change ∑ᶠ core_arithmetic_eq_lem_20546 ∈ {core_arithmetic_eq_lem_20546 : HeightOneSpectrum (𝓞 E) × ℕ |
      core_arithmetic_eq_lem_20546.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ core_arithmetic_eq_lem_20546.2 ∧
        Ideal.absNorm core_arithmetic_eq_lem_20546.1.asIdeal ^ core_arithmetic_eq_lem_20546.2 = Ideal.absNorm v.asIdeal ^ j}, (1 : ℂ) / core_arithmetic_eq_lem_20546.2 = _
  rw [hS]
  split_ifs with h_step_hyp_20038
  · rw [finsum_mem_image fun a _ b _ h => (Prod.mk.inj h).1,
      finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_14]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card A h_finite_hyp_14, h_step_hyp_56000, prime_spectrum_ideal_ncard_eq_lem,
      mul_one_div]
  · exact finsum_mem_empty

end Galois

open scoped Classical in
theorem artin_galois_prop_of_prime_spectrum_galois_lem_2 [IsGalois F E] (v : HeightOneSpectrum (𝓞 F)) (j : ℕ) (hj : 1 ≤ j) :
    sumPrimeSpectrumDef (L := E) (fun x : Gal(E/F) => if x = 1 then (Module.finrank F E : ℂ) else 0) v j / j =
      ∑ᶠ (core_arithmetic_eq_lem_20546 : HeightOneSpectrum (𝓞 E) × ℕ)
        (_ : core_arithmetic_eq_lem_20546.1.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal ∧ 1 ≤ core_arithmetic_eq_lem_20546.2 ∧
          Ideal.absNorm core_arithmetic_eq_lem_20546.1.asIdeal ^ core_arithmetic_eq_lem_20546.2 = Ideal.absNorm v.asIdeal ^ j),
        (1 : ℂ) / core_arithmetic_eq_lem_20546.2 := by
  haveI : v.asIdeal.IsMaximal := v.isMaximal
  have h_ncard_hyp_4 := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn v.asIdeal (𝓞 E) Gal(E/F)
  rw [IsGalois.card_aut_eq_finrank] at h_ncard_hyp_4
  have core_arithmetic_exists_lem_828 : Module.finrank F E ≠ 0 := Module.finrank_pos.ne'
  have h_fin_place_prod_eq_hyp := ArtinDedekindLSeries.CoreArithmeticNs70.ArtinGaloisNs2690.artin_galois_prop_of_prime_spectrum_lem_22 (L := E) v j
  have hnum : ∑ᶠ x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := E) v j,
      (if x.2 = 1 then (Module.finrank F E : ℂ) else 0) =
      (({x ∈ IsPrimeSpectrumIdealPrimeMemPred (L := E) v j | x.2 = 1}.ncard : ℕ) : ℂ) * Module.finrank F E := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_fin_place_prod_eq_hyp, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  unfold sumPrimeSpectrumDef
  rw [hnum, artin_galois_mem_of_prime_spectrum_lem_2, artin_galois_prop_of_prime_spectrum_lem_26, prime_spectrum_ideal_norm_ideal_le_lem_42 v j hj, ← h_ncard_hyp_4]
  split_ifs with h_step_hyp_20038
  · obtain ⟨t, rfl⟩ := h_step_hyp_20038
    have hg0 : (v.asIdeal.primesOver (𝓞 E)).ncard ≠ 0 := fun h => core_arithmetic_exists_lem_828 (by rw [← h_ncard_hyp_4, h, zero_mul])
    have he0 : v.asIdeal.ramificationIdxIn (𝓞 E) ≠ 0 := fun h =>
      core_arithmetic_exists_lem_828 (by rw [← h_ncard_hyp_4, h, zero_mul, mul_zero])
    have core_arithmetic_eq_zero_lem_46 : v.asIdeal.inertiaDegIn (𝓞 E) ≠ 0 := fun h =>
      core_arithmetic_exists_lem_828 (by rw [← h_ncard_hyp_4, h, mul_zero, mul_zero])
    have matrix_linear_exists_lem_1318 : t ≠ 0 := by
      rintro rfl
      simp at hj
    rw [Nat.mul_div_cancel_left t (Nat.pos_of_ne_zero core_arithmetic_eq_zero_lem_46)]
    push_cast
    field_simp
  · simp

end ArtinDedekindLSeries.WittSubspaceNs1140.ArtinGaloisGaloisNs
