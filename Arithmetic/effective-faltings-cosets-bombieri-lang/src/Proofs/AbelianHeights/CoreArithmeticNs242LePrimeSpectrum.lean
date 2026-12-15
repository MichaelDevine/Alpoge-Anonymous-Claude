module
public import Proofs.CoreArithmetic.CoreArithmeticNs242FinPlaceLog
public import Proofs.AbelianHeights.CorollariesLePrimeSpectrumPart4

@[expose] public section

namespace CoreArithmeticNs242

open NumberField IsDedekindDomain Module AbcStatement Corollaries Polynomial

private lemma val_le_of_prime_spectrum_lem_56 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) ≤ 1 := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact v.valuation_le_one _

private lemma ideal_val_iff_of_prime_spectrum_lem_2 (v : HeightOneSpectrum (𝓞 ℚ)) (a : ℤ) :
    v.valuation ℚ (a : ℚ) = 1 ↔ (a : 𝓞 ℚ) ∉ v.asIdeal := by
  rw [← map_intCast (algebraMap (𝓞 ℚ) ℚ)]
  exact HeightOneSpectrum.valuation_eq_one_iff_notMem (R := 𝓞 ℚ) (K := ℚ) (v := v)

private lemma ideal_prop_of_prime_spectrum_lem_6 (v : HeightOneSpectrum (𝓞 ℚ)) (S : Finset ℕ)
    {u : ℤ} (hu : u ≠ 0) (h_step_hyp_39884 : ∀ p ∈ u.natAbs.primeFactors, p ∈ S)
    (hP : (((∏ p ∈ S, p : ℕ) : ℤ) : 𝓞 ℚ) ∉ v.asIdeal) : (u : 𝓞 ℚ) ∉ v.asIdeal := by
  intro hmem
  have habs : ((u.natAbs : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := by
    rcases Int.natAbs_eq u with h | h
    · rw [h, Int.cast_natCast] at hmem; exact hmem
    · rw [h, Int.cast_neg, neg_mem_iff, Int.cast_natCast] at hmem; exact hmem
  rw [Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hu), Nat.cast_prod] at habs
  obtain ⟨p, hp, h_step_hyp_45388⟩ := Ideal.IsPrime.prod_mem_iff.1 habs
  rw [Nat.cast_pow] at h_step_hyp_45388
  have hp' : ((p : ℕ) : 𝓞 ℚ) ∈ v.asIdeal := v.isPrime.mem_of_pow_mem _ h_step_hyp_45388
  apply hP
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun q : ℕ => q) (h_step_hyp_39884 p hp)
  rw [Int.cast_natCast, hk, Nat.cast_mul]
  exact Ideal.mul_mem_right _ _ hp'

private lemma log_abs_eq_of_coprime_lem_2 {x y : ℤ} (hy : 0 < y) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  have hc : Nat.Coprime x.natAbs y.natAbs := Int.isCoprime_iff_gcd_eq_one.1 hxy
  have hn := Rat.num_div_eq_of_coprime hy hc
  have hd := Rat.den_div_eq_of_coprime hy hc
  unfold ht
  rw [finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, hn]
  congr 1
  have hd' : (((x / y : ℚ).den : ℤ) : ℝ) = (y : ℝ) := by rw [hd]
  push_cast at hd'
  rw [Nat.cast_max, hd', abs_of_pos (by exact_mod_cast hy : (0 : ℝ) < y)]
  simp [Nat.cast_natAbs]

private lemma log_abs_eq_of_coprime_lem {x y : ℤ} (hy : y ≠ 0) (hxy : IsCoprime x y) :
    ht ((x : ℚ) / (y : ℚ)) = Real.log (max |(x : ℝ)| |(y : ℝ)|) := by
  rcases hy.lt_or_gt with hy | hy
  · have h := log_abs_eq_of_coprime_lem_2 (neg_pos.2 hy) hxy.neg_neg
    have he : (((-x : ℤ) : ℚ) / ((-y : ℤ) : ℚ)) = (x : ℚ) / (y : ℚ) := by
      push_cast; exact neg_div_neg_eq _ _
    rw [he] at h
    rw [h]
    push_cast
    rw [abs_neg, abs_neg]
  · exact log_abs_eq_of_coprime_lem_2 hy hxy

private lemma abelian_heights_eq_lem_466 (n : ℕ) (f : ℤ[X]) :
    artinGaloisDef_202 (AlgebraicClosure ℚ) n (f.map (algebraMap ℤ ℚ)) = artinGaloisDef_202 ℂ n f := by
  unfold artinGaloisDef_202
  have IsPolyCoeffNatDegLePred6 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have h_step_hyp_6472 := (IsAlgClosed.splits ((f.map (algebraMap ℤ ℚ)).map
    (algebraMap ℚ (AlgebraicClosure ℚ)))).image_rootSet
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ))
  rw [IsPolyCoeffNatDegLePred6, ← rootSet_map (T := ℚ) (R := ℂ) f, ← h_step_hyp_6472]
  congr 1
  exact (Set.ncard_image_of_injective _
    (RingHom.injective
      (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure ℚ)).toRingHom)).symm

private lemma log_abs_le_of_coeff_nat_deg_lem {n : ℕ} {f : ℤ[X]} (hf : f.natDegree ≤ n) {H : ℝ} (m : ℤ)
    (hH : ∀ i, |(f.coeff i : ℝ)| ≤ H) :
    coeffNatDegSumDef_6 (f.map (algebraMap ℤ ℚ)) ≤
      (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
  have IsPolyCoeffNatDegLePred6 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
    natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
  have hL : 0 ≤ Real.log (max (max H |(m : ℝ)|) 2) :=
    Real.log_nonneg (by linarith [le_max_right (max H |(m : ℝ)|) 2])
  unfold coeffNatDegSumDef_6
  rw [IsPolyCoeffNatDegLePred6]
  calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f.map (algebraMap ℤ ℚ)).coeff i)
      ≤ ∑ _i ∈ Finset.range (f.natDegree + 1), Real.log (max (max H |(m : ℝ)|) 2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [coeff_map, algebraMap_int_eq, eq_intCast, log_abs_le_lem_132]
        refine Real.log_le_log (by positivity) (max_le ?_ ?_)
        · exact (hH i).trans ((le_max_left _ _).trans (le_max_left _ _))
        · exact le_max_of_le_right one_le_two
    _ = (f.natDegree + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (n + 1) * Real.log (max (max H |(m : ℝ)|) 2) := by
        gcongr

private lemma log_sum_le_of_prime_lem_34 (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    primeSpectrumIdealNormIdealDef_10 (primeSpectrumFinPlaceValDef (((∏ p ∈ S, p : ℕ) : ℤ) : ℚ)) ≤ 2 * ∑ p ∈ S, Real.log p := by
  refine (abs_le_lem_1994 _).trans ?_
  have hP : (1 : ℝ) ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
    exact Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2
      (Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero))
  rw [log_abs_le_lem_132]
  push_cast at hP ⊢
  rw [abs_of_nonneg (by positivity), max_eq_left hP,
    Real.log_prod (fun p hp => by exact_mod_cast (hS p hp).ne_zero)]

private lemma abs_prop_lem_48 {n : ℕ} {c : ℝ} (hc : PrimeSpectrumDiscrFinrankStruct6 1 n 1 c) :
    IsLogPrimeCoprimeNeZeroPred4 n (4 + |c| * (n + 3)) := by
  unfold IsLogPrimeCoprimeNeZeroPred4
  intro f hfd witt_subspace_prop_of_mvpoly_poly_lem_138 H S hS m u x y hH hm hu h_step_hyp_39884 hxy heq
  set L := Real.log (max (max H |(m : ℝ)|) 2) with h_log_abs_hyp_20
  have hL2 : Real.log 2 ≤ L := Real.log_le_log two_pos (le_max_right _ _)
  have h_log_eq_hyp_6 : (1 : ℝ) / 2 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hc' : 0 ≤ 4 + |c| * (n + 3) := by positivity
  by_cases hy : y = 0
  · subst hy
    have hx : |x| = 1 := Int.isUnit_iff_abs_eq.1 (isCoprime_zero_right.1 hxy)
    have hx' : |(x : ℝ)| = 1 := by rw [← Int.cast_abs, hx, Int.cast_one]
    rw [hx', Int.cast_zero, abs_zero, max_eq_left zero_le_one, Real.log_one]
    exact mul_nonneg hc' (by linarith)
  · set P : ℕ := ∏ p ∈ S, p with h_step_hyp_50862
    have hP0 : ((P : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.2 fun p hp => (hS p hp).ne_zero
    have IsPolyCoeffNatDegLePred6 : (f.map (algebraMap ℤ ℚ)).natDegree = f.natDegree :=
      natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int f
    have hw : AbelianHeightsNs324 (primeSpectrumFinPlaceValDef ((P : ℤ) : ℚ)) (u : ℚ) := by
      refine ⟨Int.cast_ne_zero.2 hu, fun v core_arithmetic_eq_lem_15176 => ?_⟩
      rw [val_iff_of_prime_spectrum_lem_14 hP0, not_not, ideal_val_iff_of_prime_spectrum_lem_2] at core_arithmetic_eq_lem_15176
      rw [ideal_val_iff_of_prime_spectrum_lem_2]
      exact ideal_prop_of_prime_spectrum_lem_6 v S hu h_step_hyp_39884 core_arithmetic_eq_lem_15176
    have sumDef_264 : coeffSumDef_4 n (f.map (algebraMap ℤ ℚ)) (x : ℚ) (y : ℚ) = (m : ℚ) * (u : ℚ) := by
      have h := congrArg (Int.cast : ℤ → ℚ) heq
      unfold coeffSumDef_4 at h ⊢
      push_cast at h
      simpa [coeff_map] using h
    have key := hc ℚ (finrank_self ℚ) (f.map (algebraMap ℤ ℚ)) (IsPolyCoeffNatDegLePred6.le.trans hfd)
      (by rw [abelian_heights_eq_lem_466]; exact witt_subspace_prop_of_mvpoly_poly_lem_138)
      (fun i => by rw [coeff_map, algebraMap_int_eq, eq_intCast]; exact isIntegral_algebraMap)
      (primeSpectrumFinPlaceValDef ((P : ℤ) : ℚ)) (m : ℚ) (u : ℚ) (x : ℚ) (y : ℚ) (Int.cast_ne_zero.2 hm) hw
      (Int.cast_ne_zero.2 hy) (fun v _ => val_le_of_prime_spectrum_lem_56 v x)
      (fun v _ => val_le_of_prime_spectrum_lem_56 v y) sumDef_264
    rw [log_abs_eq_of_coprime_lem hy hxy, Rat.numberField_discr, Int.cast_one, abs_one,
      Real.log_one, add_zero] at key
    have hA := log_sum_le_of_prime_lem_34 S hS
    have hB : ht (m : ℚ) ≤ L := by
      rw [log_abs_le_lem_132]
      refine Real.log_le_log (by positivity) (max_le ?_ ?_)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact le_max_of_le_right one_le_two
    have hC := log_abs_le_of_coeff_nat_deg_lem hfd m hH
    have val_fld_5594 : 0 ≤ coeffNatDegSumDef_6 (f.map (algebraMap ℤ ℚ)) :=
      Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
    have h_subset_hyp_160 : c * (1 + coeffNatDegSumDef_6 (f.map (algebraMap ℤ ℚ))) ≤ |c| * ((n + 3) * L) := by
      calc c * (1 + coeffNatDegSumDef_6 (f.map (algebraMap ℤ ℚ)))
          ≤ |c| * (1 + coeffNatDegSumDef_6 (f.map (algebraMap ℤ ℚ))) :=
            mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
        _ ≤ |c| * ((n + 3) * L) := by
            gcongr; nlinarith
    have h_step_hyp_54984 : 0 ≤ |c| * (n + 3) * ∑ p ∈ S, Real.log (p : ℝ) := by positivity
    nlinarith

def IsAbelianHeightsLePred84 (c : ℕ → ℕ) (n : ℕ) : ℕ := 4 + c n * (n + 3)

theorem abelian_heights_le_lem_884 {c c' : ℕ → ℕ} (h : ∀ n, c n ≤ c' n) (n : ℕ) :
    IsAbelianHeightsLePred84 c n ≤ IsAbelianHeightsLePred84 c' n := by
  unfold IsAbelianHeightsLePred84
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (h n)) 4

theorem computable_prop_lem_140 {c : ℕ → ℕ} (hc : Computable c) :
    Computable (IsAbelianHeightsLePred84 c) :=
  Primrec.nat_add.to_comp.comp (Computable.const 4)
    (Primrec.nat_mul.to_comp.comp hc
      (Primrec.nat_add.to_comp.comp Computable.id (Computable.const 3)))

theorem abelian_heights_prop_lem_350 {c : ℕ → ℕ} (hc : ∀ n, 3 ≤ n → PrimeSpectrumDiscrFinrankStruct6 1 n 1 (c n)) :
    IsCoreArithmeticLePred210 (IsAbelianHeightsLePred84 c) := by
  intro n hn
  have hcast : ((IsAbelianHeightsLePred84 c n : ℕ) : ℝ) = 4 + |((c n : ℕ) : ℝ)| * (n + 3) := by
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    unfold IsAbelianHeightsLePred84
    push_cast
    ring
  rw [hcast]
  exact abs_prop_lem_48 (hc n hn)

end CoreArithmeticNs242
