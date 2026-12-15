module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesPrimeSpectrumIdeal
public import Proofs.ArtinGalois.ArtinGaloisNs2690LiftArtinGaloisPrime
public import Proofs.ArtinGalois.ArtinGaloisNs2690CardMemIdeal
public import Proofs.AbelianHeights.ArtinGaloisNs2690IdealCardExists

@[expose] public section

namespace ArtinDedekindLSeries.CoreArithmeticNs70

open NumberField IsDedekindDomain ArtinGaloisNs2690

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem artin_galois_prop_of_prime_spectrum_galois_lem_4 {K : Type} [Field K] [NumberField K] [Algebra K M] [IsGalois K M]
    (φ : Gal(M/K) → ℂ) (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) (hn : 1 ≤ n) :
    sumPrimeSpectrumDef (K := ℚ) (combinatorics_graph_prop_lem_596 (artinGaloisDef_436 K M) (galoisDef_2 φ)) p n / n =
      ∑ᶠ (vj : HeightOneSpectrum (𝓞 K) × ℕ)
        (_ : vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
          Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n),
        sumPrimeSpectrumDef φ vj.1 vj.2 / vj.2 := by
  classical
  set X := IsPrimeSpectrumIdealPrimeMemPred (K := ℚ) (L := M) p n with h_step_hyp_53260
  have h_fin_place_prod_eq_hyp_2 : X.Finite := artin_galois_prop_of_prime_spectrum_lem_22 p n
  set H := artinGaloisDef_436 K M
  let g : Gal(M/ℚ) → ℂ := fun σ => if h : σ ∈ H then galoisDef_2 φ ⟨σ, h⟩ else 0
  set S := {vj : HeightOneSpectrum (𝓞 K) × ℕ |
    vj.1.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal ∧ 1 ≤ vj.2 ∧
      Ideal.absNorm vj.1.asIdeal ^ vj.2 = Ideal.absNorm p.asIdeal ^ n} with h_step_hyp_43226
  have h_finite_hyp_88 : S.Finite := by
    refine ((abs_finite_lem_12 K p).prod (Set.finite_Iic (Ideal.absNorm p.asIdeal ^ n))).subset ?_
    rintro ⟨v, j⟩ ⟨core_arithmetic_eq_lem_15176, -, hN⟩
    refine ⟨core_arithmetic_eq_lem_15176, ?_⟩
    change j ≤ Ideal.absNorm p.asIdeal ^ n
    rw [← hN]
    exact (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (ideal_norm_ideal_le_of_fin_place_lem_14 v) j)
  have hA : ∑ᶠ x ∈ X, combinatorics_graph_prop_lem_596 H (galoisDef_2 φ) x.2 =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * ∑ᶠ x ∈ X, g x.2 := by
    rw [finsum_mem_eq_finite_toFinset_sum _ h_fin_place_prod_eq_hyp_2, finsum_mem_eq_finite_toFinset_sum _ h_fin_place_prod_eq_hyp_2]
    have key : ∀ τ : Gal(M/ℚ), ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, g (τ⁻¹ * x.2 * τ) =
        ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, g x.2 := by
      intro τ
      refine Finset.sum_nbij'
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ), τ⁻¹ * x.2 * τ))
        (fun x => (x.1.comap (MulSemiringAction.toRingHom Gal(M/ℚ) (𝓞 M) τ⁻¹), τ * x.2 * τ⁻¹))
        ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        simpa using combinatorics_graph_mem_lem hx τ⁻¹
      · intro x hx
        rw [Set.Finite.mem_toFinset] at hx ⊢
        exact combinatorics_graph_mem_lem hx τ
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        refine Prod.ext ?_ ?_
        · ext y
          simp [Ideal.mem_comap]
        · simp [mul_assoc]
      · intro x _
        rfl
    calc ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, combinatorics_graph_prop_lem_596 H (galoisDef_2 φ) x.2
        = ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), g (τ⁻¹ * x.2 * τ) := rfl
      _ = (Nat.card H : ℂ)⁻¹ * ∑ τ : Gal(M/ℚ), ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, g (τ⁻¹ * x.2 * τ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (Nat.card H : ℂ)⁻¹ * ∑ h_step_hyp_22570 : Gal(M/ℚ), ∑ x ∈ h_fin_place_prod_eq_hyp_2.toFinset, g x.2 := by
        simp_rw [key]
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hC : ∀ vj ∈ S, ((IsPrimeSpectrumIdealPrimeMemPred (L := M) vj.1 vj.2).ncard : ℂ)⁻¹ * (vj.2 : ℂ)⁻¹ =
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ := by
    rintro ⟨v, j⟩ ⟨core_arithmetic_eq_lem_15176, hj, hN⟩
    dsimp only at core_arithmetic_eq_lem_15176 hj hN ⊢
    haveI := v.isPrime
    obtain ⟨Q, -, hQ, h_step_hyp_17002⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := 𝓞 M) v.asIdeal ⊥
      (Ideal.comap_bot_le_of_injective _ (RingOfIntegers.algebraMap.injective (K := K) (L := M)))
    have h_eq_hyp_7032 : Q.comap (algebraMap (𝓞 K) (𝓞 M)) = v.asIdeal := h_step_hyp_17002
    have hQp : Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal := by
      rw [← artin_galois_eq_lem_4 (K := K) (M := M), ← Ideal.comap_comap, h_eq_hyp_7032, core_arithmetic_eq_lem_15176]
    have h1 := ideal_finrank_eq_of_prime_spectrum_galois_lem (K := K) (L := M) v j Q hQ h_eq_hyp_7032
    have h2 := ideal_finrank_eq_of_prime_spectrum_galois_lem (K := ℚ) (L := M) p n Q hQ hQp
    rw [prime_spectrum_ideal_norm_ideal_le_lem_32] at h1 h2
    rw [← h_step_hyp_53260] at h2
    set a := Ideal.absNorm p.asIdeal
    set b := Ideal.absNorm v.asIdeal
    set c := Nat.card (𝓞 M ⧸ Q)
    set A := (IsPrimeSpectrumIdealPrimeMemPred (L := M) v j).ncard
    set x := X.ncard
    set abelianHeightsDef_568 := Module.finrank K M
    set d := Module.finrank ℚ M
    have ha : 2 ≤ a := ideal_norm_ideal_le_of_fin_place_lem_14 p
    have hd : 0 < d := Module.finrank_pos
    have hx : x ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at h2
      have : 2 ^ d ≤ a ^ d := Nat.pow_le_pow_left ha d
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      omega
    have key : n * x * abelianHeightsDef_568 = d * A * j := by
      apply Nat.pow_right_injective ha
      dsimp only
      calc a ^ (n * x * abelianHeightsDef_568) = (a ^ n) ^ (x * abelianHeightsDef_568) := by rw [← pow_mul, mul_assoc]
        _ = (b ^ abelianHeightsDef_568) ^ (j * x) := by rw [← hN, ← pow_mul,    ← pow_mul]; ring_nf
        _ = (c ^ x) ^ (A * j) := by rw [h1, ← pow_mul, ←          pow_mul]; ring_nf
        _ = a ^ (d * A * j) := by rw [← h2, ← pow_mul, mul_assoc]
    have h_det_mem_hyp : 0 < abelianHeightsDef_568 := Module.finrank_pos
    have h_ne_zero_hyp_1368 : A ≠ 0 := by
      intro h0; rw [h0] at key; simp at key; omega
    have hj0 : j ≠ 0 := by omega
    rw [galois_finrank_bij_eq_lem, Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank]
    have h_eq_hyp_2776 : (n : ℂ) * x * abelianHeightsDef_568 = d * A * j := by exact_mod_cast key
    have h1 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have h2 : (x : ℂ) ≠ 0 := by exact_mod_cast hx
    have h3 : (abelianHeightsDef_568 : ℂ) ≠ 0 := by exact_mod_cast h_det_mem_hyp.ne'
    have h4 : (A : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_hyp_1368
    have h5 : (j : ℂ) ≠ 0 := by exact_mod_cast hj0
    rw [← mul_inv, eq_comm, mul_inv_eq_iff_eq_mul₀ h1, mul_inv_eq_iff_eq_mul₀ h2, inv_mul_eq_iff_eq_mul₀ h3]
    rw [eq_comm, ← sub_eq_zero]
    have core_arithmetic_eq_lem_23628 : (A : ℂ) * j ≠ 0 := mul_ne_zero h4 h5
    field_simp
    linear_combination h_eq_hyp_2776
  have hD : ∑ᶠ x ∈ X, g x.2 = ∑ᶠ vj ∈ S, ∑ᶠ y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := M) vj.1 vj.2, φ y.2 := by
    have h_step_hyp_352 : ∀ vj : HeightOneSpectrum (𝓞 K) × ℕ,
        (IsPrimeSpectrumIdealPrimeMemPred (L := M) vj.1 vj.2).Finite := fun vj => artin_galois_prop_of_prime_spectrum_lem_22 _ _
    rw [finsum_mem_eq_finite_toFinset_sum _ h_fin_place_prod_eq_hyp_2, finsum_mem_eq_finite_toFinset_sum _ h_finite_hyp_88]
    rw [Finset.sum_congr rfl fun vj _ => finsum_mem_eq_finite_toFinset_sum _ (h_step_hyp_352 vj)]
    rw [Finset.sum_sigma', ← Finset.sum_filter_of_ne (p := fun x => x.2 ∈ H)
      (fun x _ hx => by by_contra h; exact hx (dif_neg h))]
    symm
    refine Finset.sum_bij (fun z _ => (z.2.1, artinGaloisDef_978 z.2.2)) ?_ ?_ ?_ ?_
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz
      obtain ⟨⟨core_arithmetic_eq_lem_15176, -, hN⟩, hQ, h_eq_hyp_7032, hf⟩ := hz
      rw [Finset.mem_filter, Set.Finite.mem_toFinset]
      refine ⟨⟨hQ, ?_, fun y => ?_⟩, artin_galois_mem_lem_298 h⟩
      · change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal
        rw [← artin_galois_eq_lem_4 (K := K) (M := M), ← Ideal.comap_comap, h_eq_hyp_7032, core_arithmetic_eq_lem_15176]
      · rw [artin_galois_eq_lem_282, prime_spectrum_ideal_norm_ideal_le_lem_32, ← hN, ← prime_spectrum_ideal_norm_ideal_le_lem_32]
        exact hf y
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ hz ⟨⟨v', j'⟩, ⟨Q', h'⟩⟩ hz' he
      rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at hz hz'
      obtain ⟨⟨-, -, hN⟩, -, h_eq_hyp_7032, -⟩ := hz
      obtain ⟨⟨-, -, hN'⟩, -, h_step_hyp_17002, -⟩ := hz'
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, he⟩ := he
      have hh : h = h' := AlgEquiv.ext fun y => congrArg (fun σ : Gal(M/ℚ) => σ y) he
      have h_eq_hyp_9068 : v = v' := HeightOneSpectrum.ext (h_eq_hyp_7032.symm.trans h_step_hyp_17002)
      subst hh h_eq_hyp_9068
      have h_step_hyp_38906 : j = j' := Nat.pow_right_injective (ideal_norm_ideal_le_of_fin_place_lem_14 v) (hN.trans hN'.symm)
      subst h_step_hyp_38906
      rfl
    · rintro ⟨Q, σ⟩ hx
      rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hx
      obtain ⟨⟨hQ, hQp, hf⟩, hσ⟩ := hx
      have coeff_ne_zero_of_val_lem : Q.comap (algebraMap (𝓞 K) (𝓞 M)) ≠ ⊥ := by
        intro hbot
        apply p.ne_bot
        change Q.comap (algebraMap (𝓞 ℚ) (𝓞 M)) = p.asIdeal at hQp
        rw [← hQp, ← artin_galois_eq_lem_4 (K := K) (M := M), ← Ideal.comap_comap, hbot]
        exact Ideal.comap_bot_of_injective _ (RingOfIntegers.algebraMap.injective ℚ K)
      let v : HeightOneSpectrum (𝓞 K) := ⟨Q.comap (algebraMap (𝓞 K) (𝓞 M)), Ideal.IsPrime.comap _, coeff_ne_zero_of_val_lem⟩
      have hvp : v.asIdeal.comap (algebraMap (𝓞 ℚ) (𝓞 K)) = p.asIdeal := by
        change (Q.comap _).comap _ = _
        rw [Ideal.comap_comap, artin_galois_eq_lem_4 (K := K) (M := M)]
        exact hQp
      have hfix : ∀ z : 𝓞 K, z ^ (Nat.card (𝓞 ℚ ⧸ p.asIdeal) ^ n) - z ∈ v.asIdeal := by
        intro z
        change algebraMap (𝓞 K) (𝓞 M) _ ∈ Q
        have h1 := hf (algebraMap (𝓞 K) (𝓞 M) z)
        have h2 : σ • algebraMap (𝓞 K) (𝓞 M) z = algebraMap (𝓞 K) (𝓞 M) z :=
          RingOfIntegers.ext (hσ (z : K))
        rw [h2] at h1
        rw [map_sub, map_pow, ← neg_sub]
        exact Q.neg_mem_iff.mpr h1
      obtain ⟨j, hj⟩ := ideal_card_exists_of_prime_spectrum_lem v p hvp n hfix
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0
          rw [pow_zero, prime_spectrum_ideal_norm_ideal_le_lem_32] at hj
          have h2 : 2 ≤ Ideal.absNorm p.asIdeal ^ n :=
            (ideal_norm_ideal_le_of_fin_place_lem_14 p).trans (Nat.le_self_pow (by omega) _)
          omega
        · exact h0
      refine ⟨⟨(v, j), (Q, artinGaloisDef_1096 ⟨σ, hσ⟩)⟩, ?_, ?_⟩
      · rw [Finset.mem_sigma, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
        refine ⟨⟨hvp, hj1, ?_⟩, hQ, rfl, fun y => ?_⟩
        · rw [← prime_spectrum_ideal_norm_ideal_le_lem_32, ← prime_spectrum_ideal_norm_ideal_le_lem_32]
          exact hj
        · rw [galois_finrank_card_eq_lem, hj]
          exact hf y
      · exact Prod.ext rfl (artin_galois_eq_lem_1776 ⟨σ, hσ⟩)
    · rintro ⟨⟨v, j⟩, ⟨Q, h⟩⟩ -
      change φ h = (if h' : artinGaloisDef_978 h ∈ H then galoisDef_2 φ ⟨artinGaloisDef_978 h, h'⟩ else 0)
      rw [dif_pos (artin_galois_mem_lem_298 h)]
      exact (congrArg φ (artin_galois_eq_lem_6082 h)).symm
  change sumPrimeSpectrumDef (K := ℚ) (combinatorics_graph_prop_lem_596 H (galoisDef_2 φ)) p n / n = ∑ᶠ vj ∈ S, sumPrimeSpectrumDef φ vj.1 vj.2 / vj.2
  have hR : ∑ᶠ vj ∈ S, sumPrimeSpectrumDef φ vj.1 vj.2 / vj.2 = ∑ᶠ vj ∈ S,
      (Nat.card H : ℂ)⁻¹ * (Fintype.card Gal(M/ℚ)) * (X.ncard : ℂ)⁻¹ * (n : ℂ)⁻¹ *
        ∑ᶠ y ∈ IsPrimeSpectrumIdealPrimeMemPred (L := M) vj.1 vj.2, φ y.2 := by
    refine finsum_mem_congr rfl fun vj h_eq_zero_hyp_56 => ?_
    rw [← hC vj h_eq_zero_hyp_56, sumPrimeSpectrumDef]
    ring
  rw [hR, ← mul_finsum_mem, ← hD, sumPrimeSpectrumDef, hA]
  ring

end ArtinDedekindLSeries.CoreArithmeticNs70
