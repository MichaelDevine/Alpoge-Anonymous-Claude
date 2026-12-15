module
public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyMvpoly

public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial NumberField IsDedekindDomain Module IntermediateField

private theorem ideal_le_of_ideal_norm_lem_2 {K : Type} [Field K] [NumberField K]
    {I : Ideal (𝓞 K)} {p : ℕ} (hp : p.Prime) (hI : Ideal.absNorm I ≠ 0)
    (hdvd : p ∣ Ideal.absNorm I) :
    ∃ M : Ideal (𝓞 K), M.IsMaximal ∧ I ≤ M ∧ (p : 𝓞 K) ∈ M := by
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  have htop : I ⊔ Ideal.span {(p : 𝓞 K)} = ⊤ := by
    by_contra h
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ h
    exact coeff_ne_zero_of_val_lem M hM (le_sup_left.trans hle)
      (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
  have h1 : (1 : 𝓞 K) ∈ I ⊔ Ideal.span {(p : 𝓞 K)} := by rw [htop]; exact Submodule.mem_top
  obtain ⟨i, hi, t, ht, core_arithmetic_le_of_exp_norm_lem⟩ := Submodule.mem_sup.mp h1
  obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp ht
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at hI hdvd
  have : Finite (𝓞 K ⧸ I) := Nat.finite_of_card_ne_zero hI
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hdvd
  have hpx : (p : 𝓞 K ⧸ I) * x = 0 := by
    rw [← nsmul_eq_mul, ← hx, addOrderOf_nsmul_eq_zero]
  have hunit : Ideal.Quotient.mk I s * (p : 𝓞 K ⧸ I) = 1 := by
    have matrix_linear_eq_zero_lem_1390 : Ideal.Quotient.mk I i = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hi
    rw [← map_natCast (Ideal.Quotient.mk I), ← map_mul, ← map_one (Ideal.Quotient.mk I), ← core_arithmetic_le_of_exp_norm_lem,
      map_add, matrix_linear_eq_zero_lem_1390, zero_add]
  have hx0 : x = 0 := by
    calc x = Ideal.Quotient.mk I s * (p : 𝓞 K ⧸ I) * x := by rw [hunit, one_mul]
      _ = 0 := by rw [mul_assoc, hpx, mul_zero]
  rw [hx0, addOrderOf_zero] at hx
  exact hp.one_lt.ne hx

private theorem ideal_prop_lem_50 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : p.Prime) (h_eq_hyp_6708 : (p : 𝓞 K) ∈ w.asIdeal) {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : (c : 𝓞 K) ∉ w.asIdeal := by
  intro h_step_hyp_22396
  obtain ⟨a, b, hab⟩ :=
    (Irreducible.coprime_iff_not_dvd (Nat.prime_iff_prime_int.mp hp).irreducible).mpr hc
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one]
  have hmem : ((a * p + b * c : ℤ) : 𝓞 K) ∈ w.asIdeal := by
    push_cast
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ h_eq_hyp_6708) (w.asIdeal.mul_mem_left _ h_step_hyp_22396)
  rwa [hab, Int.cast_one] at hmem

private theorem padic_val_exists_of_prime_lem {p : ℕ} [Fact p.Prime] (s : Multiset ℚ)
    (hs : ∀ x ∈ s, x ≠ 0) (hpos : 0 < padicValRat p s.prod) :
    ∃ x ∈ s, 0 < padicValRat p x := by
  induction s using Multiset.induction_on with
  | empty => simp at hpos
  | cons a s ih =>
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.prod_cons, padicValRat.mul (hs a (by simp))
      (Multiset.prod_ne_zero fun h => hs' 0 h rfl)] at hpos
    by_cases ha : 0 < padicValRat p a
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨x, hx, hx'⟩ := ih hs' (by omega)
      exact ⟨x, Multiset.mem_cons_of_mem hx, hx'⟩

private theorem padic_val_irred_ne_zero_of_prime_lem (f : ℤ[X]) (m : ℤ) (p : ℕ) (hp : p.Prime)
    (hlc : ¬ (p : ℤ) ∣ f.leadingCoeff) (hdvd : (p : ℤ) ∣ f.eval m) (coeff_ne_zero_of_val_lem : f.eval m ≠ 0) :
    ∃ g : ℚ[X], g.Monic ∧ Irreducible g ∧ g ∣ f.map (Int.castRingHom ℚ) ∧
      g.eval (m : ℚ) ≠ 0 ∧ 0 < padicValRat p (g.eval (m : ℚ)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  set F := f.map (Int.castRingHom ℚ) with hF
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at coeff_ne_zero_of_val_lem
  have hF0 : F ≠ 0 := (Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr core_arithmetic_eq_zero_lem_46
  have h_eq_hyp_1120 : F.eval (m : ℚ) = ((f.eval m : ℤ) : ℚ) := by
    rw [hF, eval_intCast_map]; rfl
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.prod_normalizedFactors hF0
  set S := UniqueFactorizationMonoid.normalizedFactors F
  have h_le_hyp_10134 : (u : ℚ[X]) = C ((u : ℚ[X]).coeff 0) :=
    eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit u.isUnit)
  have h_step_hyp_18768 : S.prod.Monic := by
    simpa using monic_multiset_prod_of_monic S id fun g (hg : g ∈ S) => by
      rw [id, ← UniqueFactorizationMonoid.normalize_normalized_factor g hg]
      exact monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors hg)
  have h_coeff_eq_hyp_24 : (u : ℚ[X]).coeff 0 = (f.leadingCoeff : ℚ) := by
    have h := congrArg leadingCoeff hu
    rw [h_le_hyp_10134, leadingCoeff_mul, h_step_hyp_18768.leadingCoeff, one_mul, leadingCoeff_C, hF,
      leadingCoeff_map_of_injective (RingHom.injective_int _)] at h
    simpa using h
  have heval : ((f.eval m : ℤ) : ℚ) = (S.map (eval (m : ℚ))).prod * f.leadingCoeff := by
    rw [← h_eq_hyp_1120, ← hu, h_le_hyp_10134, eval_mul, eval_C, eval_multiset_prod, h_coeff_eq_hyp_24]
  have h_ne_zero_hyp_500 : (f.leadingCoeff : ℚ) ≠ 0 := by
    exact_mod_cast leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
  have h_prod_ne_zero_hyp : (S.map (eval (m : ℚ))).prod ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    exact_mod_cast (show ((f.eval m : ℤ) : ℚ) = 0 by rw [heval, h, zero_mul])
  have hvf : 0 < padicValRat p ((f.eval m : ℤ) : ℚ) := by
    rw [padicValRat.of_int]
    have := (padicValInt_dvd_iff (p := p) 1 (f.eval m)).mp (by simpa using hdvd)
    rcases this with h | h
    · exact absurd h coeff_ne_zero_of_val_lem
    · exact_mod_cast h
  have hvc : padicValRat p (f.leadingCoeff : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hlc]; rfl
  rw [heval, padicValRat.mul h_prod_ne_zero_hyp h_ne_zero_hyp_500, hvc, add_zero] at hvf
  obtain ⟨x, hx, hxpos⟩ := padic_val_exists_of_prime_lem _
    (fun x hx h => h_prod_ne_zero_hyp (Multiset.prod_eq_zero (h ▸ hx))) hvf
  obtain ⟨g, h_step_hyp_2866, rfl⟩ := Multiset.mem_map.mp hx
  refine ⟨g, ?_, UniqueFactorizationMonoid.irreducible_of_normalized_factor g h_step_hyp_2866,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h_step_hyp_2866,
    fun h => h_prod_ne_zero_hyp (Multiset.prod_eq_zero (h ▸ hx)), hxpos⟩
  rw [← UniqueFactorizationMonoid.normalize_normalized_factor g h_step_hyp_2866]
  exact monic_normalize (UniqueFactorizationMonoid.ne_zero_of_mem_normalizedFactors h_step_hyp_2866)

private theorem finrank_nat_deg_eq_of_irred_lem {K : Type} [Field K] [NumberField K] (g : ℚ[X])
    (hg : g.Monic) (hirr : Irreducible g) (α : K) (hα : aeval α g = 0) (m : ℤ) :
    Algebra.norm ℚ (α - m) =
      ((-1) ^ g.natDegree * g.eval (m : ℚ)) ^ finrank ℚ⟮α - (m : K)⟯ K := by
  have hint : IsIntegral ℚ (α - m) := Algebra.IsIntegral.isIntegral _
  have artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ α = g := (minpoly.eq_of_irreducible_of_monic hirr hα hg).symm
  have hsub : minpoly ℚ (α - m) = g.comp (X + C (m : ℚ)) := by
    rw [← artin_galois_exists_of_submodule_matrix_lem, ← minpoly.sub_algebraMap, map_intCast]
  rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hint,
    Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen hint, minpoly_gen,
    adjoin.powerBasis_dim, hsub, coeff_zero_eq_eval_zero, eval_comp, natDegree_comp,
    natDegree_X_add_C, mul_one]
  simp

theorem polynomial_rings_eq_lem_684 : IsPrimeSpectrumIdealPrimeExistsPred := by
  intro f m p hp hlc hdvd coeff_ne_zero_of_val_lem
  obtain ⟨g, h_step_hyp_18768, hirr, hgf, hg0, h_lt_hyp_1018⟩ := padic_val_irred_ne_zero_of_prime_lem f m p hp hlc hdvd coeff_ne_zero_of_val_lem
  refine ⟨g, h_step_hyp_18768, hirr, hgf, fun K _ _ α hα => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have hfα : aeval α f = 0 := by
    obtain ⟨h, hh⟩ := hgf
    have h0 : aeval α (f.map (Int.castRingHom ℚ)) = 0 := by rw [hh, map_mul, hα, zero_mul]
    rwa [← algebraMap_int_eq, aeval_map_algebraMap] at h0
  have hβ : IsIntegral ℤ ((f.leadingCoeff : K) * (α - m)) := by
    have h1 := isIntegral_leadingCoeff_smul f α hfα
    have h2 : IsIntegral ℤ (algebraMap ℤ K (f.leadingCoeff * m)) := isIntegral_algebraMap
    convert h1.sub h2 using 1
    simp [zsmul_eq_mul, mul_sub]
  set β : 𝓞 K := ⟨_, hβ⟩ with h_step_hyp_31898
  set e := finrank ℚ⟮α - (m : K)⟯ K
  have he : 0 < e := finrank_pos
  have hnorm : (Algebra.norm ℤ β : ℚ) =
      (f.leadingCoeff : ℚ) ^ finrank ℚ K * ((-1) ^ g.natDegree * g.eval (m : ℚ)) ^ e := by
    rw [Algebra.coe_norm_int]
    change Algebra.norm ℚ ((f.leadingCoeff : K) * (α - m)) = _
    rw [      show (f.leadingCoeff : K) = algebraMap ℚ K (f.leadingCoeff : ℚ) by simp, map_mul,
      Algebra.norm_algebraMap, finrank_nat_deg_eq_of_irred_lem g h_step_hyp_18768 hirr α hα m]
  have h_step_hyp_63322 : padicValRat p ((-1) ^ g.natDegree * g.eval (m : ℚ)) =
      padicValRat p (g.eval (m : ℚ)) := by
    rcases neg_one_pow_eq_or ℚ g.natDegree with h | h <;> simp [h, padicValRat.neg]
  have h_ne_zero_hyp_500 : (f.leadingCoeff : ℚ) ≠ 0 := by
    have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; simp at coeff_ne_zero_of_val_lem
    exact_mod_cast leadingCoeff_ne_zero.mpr core_arithmetic_eq_zero_lem_46
  have h_nat_deg_ne_zero_hyp_2 : (-1) ^ g.natDegree * g.eval (m : ℚ) ≠ 0 := mul_ne_zero (by simp) hg0
  have hvc : padicValRat p (f.leadingCoeff : ℚ) = 0 := by
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd hlc]; rfl
  have h_card_hyp_180 : 0 < padicValRat p (Algebra.norm ℤ β : ℚ) := by
    rw [hnorm, padicValRat.mul (pow_ne_zero _ h_ne_zero_hyp_500) (pow_ne_zero _ h_nat_deg_ne_zero_hyp_2), padicValRat.pow,
      padicValRat.pow, hvc, h_step_hyp_63322, mul_zero, zero_add]
    exact mul_pos (by exact_mod_cast he) h_lt_hyp_1018
  have val_fld_4070 : Algebra.norm ℤ β ≠ 0 := by
    intro h; rw [h, Int.cast_zero, padicValRat.zero] at h_card_hyp_180; exact lt_irrefl _ h_card_hyp_180
  have h_dvd_hyp_62 : (p : ℤ) ∣ Algebra.norm ℤ β := by
    rw [padicValRat.of_int] at h_card_hyp_180
    have h := (padicValInt_dvd_iff (p := p) 1 (Algebra.norm ℤ β)).mpr (Or.inr (by omega))
    simpa using h
  obtain ⟨M, hM, h_step_hyp_23850, h_not_hyp_164⟩ := ideal_le_of_ideal_norm_lem_2 (I := Ideal.span {β}) hp
    (by rw [Ideal.absNorm_span_singleton]; exact Int.natAbs_ne_zero.mpr val_fld_4070)
    (by rw [Ideal.absNorm_span_singleton]; exact Int.natCast_dvd.mp h_dvd_hyp_62)
  have h_ne_hyp_278 : M ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at h_not_hyp_164
    exact hp.ne_zero (by exact_mod_cast h_not_hyp_164)
  let w : HeightOneSpectrum (𝓞 K) := ⟨M, hM.isPrime, h_ne_hyp_278⟩
  refine ⟨w, h_not_hyp_164, ?_⟩
  have h_exp_le_hyp_16 : w.valuation K (f.leadingCoeff : K) = 1 := by
    rw [← map_intCast (algebraMap (𝓞 K) K)]
    exact (w.valuation_eq_one_iff_notMem (K := K)).mpr
      (ideal_prop_lem_50 w hp h_not_hyp_164 hlc)
  have h_eq_hyp_9166 := (HeightOneSpectrum.valuation_lt_one_iff_mem w (K := K) β).mpr
    (h_step_hyp_23850 (Ideal.mem_span_singleton_self β))
  change w.valuation K ((f.leadingCoeff : K) * (α - m)) < 1 at h_eq_hyp_9166
  rw [map_mul, h_exp_le_hyp_16, one_mul] at h_eq_hyp_9166
  exact h_eq_hyp_9166

end Corollaries.ArtinGaloisNs2296
