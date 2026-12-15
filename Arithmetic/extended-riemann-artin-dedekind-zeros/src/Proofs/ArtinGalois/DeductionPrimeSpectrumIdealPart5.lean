import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionConvexMeasure12
import Proofs.ArtinGalois.DeductionAbsIdealExists
import Proofs.CoreArithmetic.DeductionSum608
import Proofs.ArtinGalois.DeductionIdealIdeal60
import Proofs.ArtinGalois.DeductionArtinGaloisEqPart12
import Proofs.ArtinGalois.DeductionIdealEqPrimePart3
import Proofs.ArtinGalois.DeductionIdealEqPrimePart2
import Proofs.ArtinGalois.DeductionIdealEqPrime
import Proofs.ArtinGalois.DeductionPrimeSpectrumIdealPart4

namespace Deduction

namespace ArtinGaloisNs1706

namespace WittSubspaceNs1036

namespace WittSubspaceNs36

open NumberField NumberField.InfinitePlace CoreArithmeticNs1882

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

open IsDedekindDomain

private def primeSpectrumIdealDef_6 {F : Type} [Field F] [NumberField F] (Q : Ideal (𝓞 F)) (hQ : Q.IsMaximal) :
    HeightOneSpectrum (𝓞 F) :=
  ⟨Q, hQ.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField F)⟩

private lemma core_arithmetic_eq_lem_9190 {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (a b : F)
    (ha : a ≠ 0) (hb : b ≠ 0) :
    FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (a * b)) =
      FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) a) +
        FractionalIdeal.count F v (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) b) := by
  rw [← FractionalIdeal.spanSingleton_mul_spanSingleton, FractionalIdeal.count_mul]
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha
  · simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using hb

private lemma artin_galois_eq_of_ideal_lem_14 (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (i : ℕ)
    (z : Additive (idealIdealDef_60 K M S)) :
    (((((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) ^ i) z).toMul :
      idealIdealDef_60 K M S) : Mˣ) = IsArtinGaloisMemPred34 K M (σ ^ i) ((z.toMul : idealIdealDef_60 K M S) : Mˣ) := by
  induction i with
  | zero => ext; simp [IsArtinGaloisMemPred34]
  | succ i ih =>
    rw [pow_succ']
    change IsArtinGaloisMemPred34 K M σ ((((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ)) ^ i) z).toMul : Mˣ) = _
    rw [ih]
    ext
    simp [IsArtinGaloisMemPred34, pow_succ', AlgEquiv.mul_apply]

private lemma prod_mem_of_ideal_lem_4 (σ : Gal(M/K)) (S : Finset (Ideal (𝓞 K))) (n : ℕ)
    (z : Additive (idealIdealDef_60 K M S)) :
    ((((sumDef_608 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) n)
      z).toMul : idealIdealDef_60 K M S) : Mˣ) =
      ∏ i ∈ Finset.range n, IsArtinGaloisMemPred34 K M (σ ^ i) ((z.toMul : idealIdealDef_60 K M S) : Mˣ) := by
  have hsum : ∀ s : Finset ℕ, (∑ i ∈ s, (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ)) ^ i) z = ∑ i ∈ s, ((artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ)) ^ i) z := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  rw [sumDef_608, hsum, toMul_sum, Subgroup.val_finsetProd]
  simp only [artin_galois_eq_of_ideal_lem_14]

private lemma finrank_prod_mem_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (m : M) :
    ∏ i ∈ Finset.range (Module.finrank K M), (σ ^ i) m = algebraMap K M (Algebra.norm K m) := by
  rw [Algebra.norm_eq_prod_automorphisms]
  have h_step_hyp_30152 : orderOf σ = Module.finrank K M := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ]
    simpa [Nat.card_eq_fintype_card] using IsGalois.card_aut_eq_finrank K M
  rw [← h_step_hyp_30152, ← Fin.prod_univ_eq_prod_range (fun i => (σ ^ i) m)]
  refine Fintype.prod_bijective (fun i : Fin (orderOf σ) => σ ^ (i : ℕ)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b hab => Fin.ext (pow_injOn_Iio_orderOf (Set.mem_Iio.2 a.2) (Set.mem_Iio.2 b.2) hab), ?_⟩
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, orderOf_eq_card_of_forall_mem_zpowers hσ]

private lemma ideal_eq_zero_of_prime_spectrum_lem (S : Finset (Ideal (𝓞 K))) (Q : HeightOneSpectrum (𝓞 M))
    (hQ : Q.asIdeal.under (𝓞 K) ∉ S) (u : Mˣ) (hu : u ∈ idealIdealDef_60 K M S) :
    FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (u : M)) = 0 := by
  have h : u ∈ IsAbsIdealExistsPred M Q.asIdeal 0 := by
    simp only [idealIdealDef_60, Subgroup.mem_iInf] at hu
    exact hu Q.asIdeal ⟨Q.isMaximal, hQ⟩
  exact (ideal_iff_of_prime_spectrum_lem_14 Q u).1 h

private lemma artin_galois_exists_of_ideal_finrank_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hK : IsIdealIdealExistsPred12 K (· ∈ S))
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → p ∈ S)
    (x : Mˣ) (hx : x ∈ idealIdealDef_60 K M S)
    (hN : ∏ i ∈ Finset.range (Module.finrank K M), IsArtinGaloisMemPred34 K M (σ ^ i) x = 1) :
    ∃ y ∈ idealIdealDef_60 K M S, y / IsArtinGaloisMemPred34 K M σ y = x := by
  classical
  have hnorm : Algebra.norm K (x : M) = 1 := by
    have h1 := congrArg (fun u : Mˣ => (u : M)) hN
    simp only [Units.coe_prod, IsArtinGaloisMemPred34, Units.coe_map, MonoidHom.coe_coe, Units.val_one] at h1
    rw [finrank_prod_mem_lem σ hσ] at h1
    exact (algebraMap K M).injective (by rw [h1, map_one])
  have : IsCyclic Gal(M/K) := ⟨⟨σ, fun g => Subgroup.mem_zpowers_iff.1 (hσ g)⟩⟩
  obtain ⟨y, hy⟩ := groupCohomology.exists_div_of_norm_eq_one hσ hnorm
  have hyx : (y : M) = (x : M) * σ (y : M) := by
    rw [← hy]; field_simp
  have hinv : ∀ (k : ℕ) (Q : HeightOneSpectrum (𝓞 M)), Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M))
        ((σ ^ k) (y : M))) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro k Q hQ
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← ih]
      have e : (σ ^ k) (y : M) = (σ ^ k) (x : M) * (σ ^ (k + 1)) (y : M) := by
        rw [pow_succ, AlgEquiv.mul_apply, ← map_mul, ← hyx]
      have hxk : IsArtinGaloisMemPred34 K M (σ ^ k) x ∈ idealIdealDef_60 K M S := artin_galois_mem_of_ideal_lem_42 S (σ ^ k) x hx
      have h0 := ideal_eq_zero_of_prime_spectrum_lem S Q hQ _ hxk
      simp only [IsArtinGaloisMemPred34, Units.coe_map, MonoidHom.coe_coe] at h0
      rw [e, core_arithmetic_eq_lem_9190 Q _ _ ((map_ne_zero (σ ^ k)).2 x.ne_zero) ((map_ne_zero (σ ^ (k + 1))).2 y.ne_zero), h0, zero_add]
  have h_not_hyp_46 : ∀ Q Q' : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = Q'.asIdeal.under (𝓞 K) →
      Q.asIdeal.under (𝓞 K) ∉ S →
      FractionalIdeal.count M Q' (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) =
      FractionalIdeal.count M Q (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
    intro Q Q' h hQ
    obtain ⟨τ, hτ⟩ := artin_galois_eq_of_ideal_lem_22 Q.asIdeal Q'.asIdeal Q.isMaximal Q'.isMaximal h
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, σ ^ k = τ := mem_powers_iff_mem_zpowers.2 (hσ τ)
    rw [ideal_eq_of_prime_spectrum_lem_14 (σ ^ k) Q Q' hτ, hinv k Q hQ]
  let c : HeightOneSpectrum (𝓞 K) → ℤ := fun p =>
    if h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal then
      (if p.asIdeal ∈ S then 0 else
        FractionalIdeal.count M h.choose
          (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)))
    else 0
  have h_eq_hyp_4600 : ∀ᶠ p : HeightOneSpectrum (𝓞 K) in Filter.cofinite, c p = 0 := by
    have hfin := FractionalIdeal.finite_factors (K := M)
      (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M))
    rw [Filter.eventually_cofinite] at hfin ⊢
    refine (hfin.biUnion fun Q _ =>
      (show ({p : HeightOneSpectrum (𝓞 K) | p.asIdeal = Q.asIdeal.under (𝓞 K)}).Subsingleton from
        fun p1 h1 p2 h2 => HeightOneSpectrum.ext (h1.trans h2.symm)).finite).subset ?_
    intro p hp
    have hp : ¬ c p = 0 := hp
    by_cases h : ∃ Q : HeightOneSpectrum (𝓞 M), Q.asIdeal.under (𝓞 K) = p.asIdeal
    · by_cases hS' : p.asIdeal ∈ S
      · exact absurd (by simp only [c, dif_pos h, if_pos hS']) hp
      · have hp' : ¬ FractionalIdeal.count M h.choose
            (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) = 0 := by
          simpa only [c, dif_pos h, if_neg hS'] using hp
        exact Set.mem_iUnion₂.2 ⟨h.choose, hp', h.choose_spec.symm⟩
    · exact absurd (by simp only [c, dif_neg h]) hp
  let b : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ p : HeightOneSpectrum (𝓞 K), (p.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ c p
  have hcb : ∀ p, FractionalIdeal.count K p b = c p := fun p =>
    FractionalIdeal.count_finprod K p c h_eq_hyp_4600
  obtain ⟨t, ht⟩ : ∃ t : Kˣ, ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∉ S →
      FractionalIdeal.count K p (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 K)) (t : K)) =
        c p := by
    by_cases polynomial_rings_eq_lem_496 : b = 0
    · refine ⟨1, fun p _ => ?_⟩
      rw [← hcb p, polynomial_rings_eq_lem_496, FractionalIdeal.count_zero, Units.val_one,
        FractionalIdeal.spanSingleton_one, FractionalIdeal.count_one]
    · obtain ⟨t, ht⟩ := prime_spectrum_ideal_eq_lem_6 S hK b polynomial_rings_eq_lem_496
      exact ⟨t, fun p hp => (ht p hp).trans (hcb p)⟩
  have htne : algebraMap K M (t : K) ≠ 0 := (map_ne_zero _).2 t.ne_zero
  let core_arithmetic_eq_lem_10966 : Mˣ := Units.mk0 (algebraMap K M (t : K)) htne
  have h_abs_lt_hyp_28 : σ (algebraMap K M (t : K)) = algebraMap K M (t : K) := σ.commutes _
  refine ⟨y / core_arithmetic_eq_lem_10966, ?_, ?_⟩
  · simp only [idealIdealDef_60, Subgroup.mem_iInf]
    rintro Q ⟨h_eq_hyp_5318, h_lt_hyp_898⟩
    have matrix_linear_eq_lem_7668 : (Q.under (𝓞 K)).IsMaximal := by
      haveI := h_eq_hyp_5318
      first | infer_instance | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal | exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal Q
    let v := primeSpectrumIdealDef_6 Q h_eq_hyp_5318
    let p := primeSpectrumIdealDef_6 (Q.under (𝓞 K)) matrix_linear_eq_lem_7668
    refine (ideal_iff_of_prime_spectrum_lem_14 v (y / core_arithmetic_eq_lem_10966)).2 ?_
    have e1 : (y : M) = ((y / core_arithmetic_eq_lem_10966 : Mˣ) : M) * algebraMap K M (t : K) := by
      simp [core_arithmetic_eq_lem_10966, Units.val_div_eq_div_val, htne]
    have h1 := core_arithmetic_eq_lem_9190 v ((y / core_arithmetic_eq_lem_10966 : Mˣ) : M) (algebraMap K M (t : K)) (Units.ne_zero _) htne
    rw [← e1] at h1
    have h2 := ideal_eq_of_prime_spectrum_lem_20 p v rfl (fun h => h_lt_hyp_898 (h_sum_eq_zero_hyp _ matrix_linear_eq_lem_7668 h)) (t : K)
    have h3 := ht p h_lt_hyp_898
    have hex : ∃ Q' : HeightOneSpectrum (𝓞 M), Q'.asIdeal.under (𝓞 K) = p.asIdeal := ⟨v, rfl⟩
    have h4 : c p = FractionalIdeal.count M v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 M)) (y : M)) := by
      simp only [c, dif_pos hex]
      rw [if_neg (show p.asIdeal ∉ S from h_lt_hyp_898)]
      exact h_not_hyp_46 v hex.choose hex.choose_spec.symm h_lt_hyp_898
    linarith
  · apply Units.ext
    simp only [Units.val_div_eq_div_val, IsArtinGaloisMemPred34, Units.coe_map, MonoidHom.coe_coe, map_div₀,
      core_arithmetic_eq_lem_10966, Units.val_mk0, h_abs_lt_hyp_28]
    rw [← hy]
    have : σ (y : M) ≠ 0 := (map_ne_zero σ).2 y.ne_zero
    field_simp

theorem finrank_card_eq_of_ideal_lem (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) (hK : IsIdealIdealExistsPred12 K (· ∈ S))
    (h_sum_eq_zero_hyp : ∀ p : Ideal (𝓞 K), p.IsMaximal → IsInfPlaceIdealIdealExistsPred K M p → p ∈ S) :
    Nat.card (CoreArithmeticStruct458 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M)) = 1 := by
  classical
  have key : (sumDef_608 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ))
      (Module.finrank K M)).ker ≤
      (1 - artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ)).range := by
    intro z hz
    have hN : ∏ i ∈ Finset.range (Module.finrank K M),
        IsArtinGaloisMemPred34 K M (σ ^ i) ((z.toMul : idealIdealDef_60 K M S) : Mˣ) = 1 := by
      have h0 : (sumDef_608 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S) (artin_galois_mem_of_ideal_lem_42 S σ))
          (Module.finrank K M)) z = 0 := hz
      rw [← prod_mem_of_ideal_lem_4, h0]
      rfl
    obtain ⟨y, hy, hyx⟩ := artin_galois_exists_of_ideal_finrank_lem σ hσ S hK h_sum_eq_zero_hyp _ (z.toMul).2 hN
    refine ⟨Additive.ofMul ⟨y, hy⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    rw [← hyx]
    rfl
  have hsub : Subsingleton (CoreArithmeticStruct458 (artinGaloisDef_1234 (IsArtinGaloisMemPred34 K M σ) (idealIdealDef_60 K M S)
      (artin_galois_mem_of_ideal_lem_42 S σ)) (Module.finrank K M)) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective b
    exact QuotientAddGroup.eq.2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact key (-a + b).2)
  rw [Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨0⟩⟩

end WittSubspaceNs36

end WittSubspaceNs1036

end ArtinGaloisNs1706

end Deduction
