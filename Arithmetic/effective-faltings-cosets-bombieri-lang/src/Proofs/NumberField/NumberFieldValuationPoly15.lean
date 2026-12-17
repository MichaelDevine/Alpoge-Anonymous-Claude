module

public import Proofs.Polynomial.PolyPrimeLog3
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace AuxNs3019

open aux_sym_4157 NumberField IsDedekindDomain Polynomial Module Rat.HeightOneSpectrum

private theorem poly_lem_13 (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) =
      (X ^ 3 + C A * X + C B : ℤ[X]).map (Int.castRingHom ℚ) := by
  simp [Polynomial.map_add, Polynomial.map_mul]

private theorem coeff_lem_71 (A B : ℤ) (i : ℕ) :
    IsIntegral ℤ ((X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).coeff i) := by
  have hint : ∀ n : ℤ, IsIntegral ℤ (n : ℚ) := fun n => by
    simpa using isIntegral_algebraMap (R := ℤ) (A := ℚ) (x := n)
  rw [poly_lem_13, coeff_map, eq_intCast]
  exact hint _

private theorem poly_lem_123 (A B : ℤ) : (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).Monic := by
  monicity!

private theorem poly_eq_lem_156 (A B : ℤ) :
    (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)).natDegree = 3 := by
  compute_degree!

private theorem aux_lem_22047 {A B : ℤ} (h : aux_sym_2112 A B ≠ 0) :
    Squarefree (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) := by
  refine Polynomial.Separable.squarefree ?_
  have hD : ((aux_sym_2112 A B : ℤ) : ℚ) ≠ 0 := by exact_mod_cast h
  have aux_sym_2511 : derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = 3 * X ^ 2 + C (A : ℚ) := by
    rw [derivative_add, derivative_add, derivative_X_pow, derivative_C_mul_X, derivative_C,
      add_zero]
    norm_num [C_ofNat]
  have hC : C ((aux_sym_2112 A B : ℤ) : ℚ) = 4 * C (A : ℚ) ^ 3 + 27 * C (B : ℚ) ^ 2 := by
    simp only [aux_sym_2112, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, C_add, C_mul,
      C_pow, C_ofNat]
  have key : (27 * C (B : ℚ) - 18 * C (A : ℚ) * X) * (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) +
      (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2) *
        derivative (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) = C ((aux_sym_2112 A B : ℤ) : ℚ) := by
    rw [aux_sym_2511, hC]
    ring
  unfold Polynomial.Separable
  refine ⟨C ((aux_sym_2112 A B : ℤ) : ℚ)⁻¹ * (27 * C (B : ℚ) - 18 * C (A : ℚ) * X),
    C ((aux_sym_2112 A B : ℤ) : ℚ)⁻¹ * (6 * C (A : ℚ) * X ^ 2 - 9 * C (B : ℚ) * X + 4 * C (A : ℚ) ^ 2),
    ?_⟩
  have hinv : C ((aux_sym_2112 A B : ℤ) : ℚ)⁻¹ * C ((aux_sym_2112 A B : ℤ) : ℚ) = 1 := by
    rw [← C_mul, inv_mul_cancel₀ hD, C_1]
  linear_combination C ((aux_sym_2112 A B : ℤ) : ℚ)⁻¹ * key + hinv

private theorem aux_iff_lem_1726 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) :
    (n : 𝓞 ℚ) ∈ v.asIdeal ↔ natGenerator v ∣ n := by
  rw [natGenerator_dvd_iff, ← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) n,
    Ideal.apply_mem_of_equiv_iff]

private theorem aux_iff_lem_1252 (v : HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    v.valuation ℚ x ≤ 1 ↔ ¬ natGenerator v ∣ x.den := by
  rw [Rat.valuation_le_one_iff_den, aux_iff_lem_1726]

private theorem ideal_eq_lem_20 (v : HeightOneSpectrum (𝓞 ℚ)) :
    v.asIdeal = Ideal.span {((natGenerator v : ℕ) : 𝓞 ℚ)} := by
  have h := congrArg (Ideal.map (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm) (span_natGenerator v)
  rw [Ideal.map_span, Set.image_singleton, map_natCast, Ideal.map_symm,
    Ideal.comap_map_of_bijective _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).bijective] at h
  exact h.symm

private theorem ideal_eq_lem_60 (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.absNorm v.asIdeal = natGenerator v := by
  rw [ideal_eq_lem_20, Ideal.absNorm_span_natCast, RingOfIntegers.rank, finrank_self, pow_one]

private theorem aux_injective_lem_136 :
    Function.Injective (natGenerator : HeightOneSpectrum (𝓞 ℚ) → ℕ) := fun _ _ h =>
  primesEquiv.injective (Subtype.ext h)

private theorem aux_le_lem_4174 (n : ℤ) {M : ℝ} (h1 : |(n : ℝ)| ≤ M) (h2 : 1 ≤ M) :
    ht (n : ℚ) ≤ Real.log M := by
  simp only [ht, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max, Rat.num_intCast,
    Rat.den_intCast]
  refine Real.log_le_log (by positivity) ?_
  push_cast
  exact max_le (by simpa using h1) h2

public theorem aux_lem_3218 : auxDef_10520 := by
  intro c hc A B hD S x y hxy hden
  set S' : Finset (HeightOneSpectrum (𝓞 ℚ)) := S.preimage natGenerator
    aux_injective_lem_136.injOn with hS'
  have hx : AuxNs6231 S' x := fun v aux_sym_6589 => by
    rw [aux_iff_lem_1252]
    intro hdvd
    apply aux_sym_6589
    rw [hS', Finset.mem_preimage]
    exact hden _ (Nat.mem_primeFactors.2 ⟨prime_natGenerator v, hdvd, x.den_nz⟩)
  have hy : AuxNs6231 S' y := fun v aux_sym_6589 => by
    have hxv := hx v aux_sym_6589
    have hint : ∀ n : ℤ, v.valuation ℚ (n : ℚ) ≤ 1 := fun n => by
      rw [aux_iff_lem_1252]
      simp [(prime_natGenerator v).ne_one]
    have h2 : v.valuation ℚ y ^ 2 ≤ 1 := by
      rw [← map_pow, hxy]
      refine (Valuation.map_add _ _ _).trans
        (max_le ((Valuation.map_add _ _ _).trans (max_le ?_ ?_)) (hint B))
      · rw [map_pow]
        exact pow_le_one' hxv 3
      · rw [map_mul]
        exact mul_le_one' (hint A) hxv
    by_contra hlt
    exact absurd h2 (not_le.2 (one_lt_pow' (not_le.1 hlt) two_ne_zero))
  have key := hc ℚ (finrank_self ℚ) _ (poly_lem_123 A B) (poly_eq_lem_156 A B)
    (aux_lem_22047 hD) (coeff_lem_71 A B) S' 2 x y rfl hx hy
    (by simp [hxy])
  simp only [discr_rat, Int.cast_one, abs_one, Real.log_one, add_zero] at key
  have h_step_43670 : ht x = Height.logHeight₁ x := by simp [ht]
  have hJ1 : (1 : ℝ) ≤ max (max ((|A| : ℝ) ^ 3) ((B : ℝ) ^ 2)) 2 :=
    le_trans (by norm_num) (le_max_right _ _)
  have aux_sym_5952 : 0 ≤ logDef_64 A B := Real.log_nonneg hJ1
  have hA : ht (A : ℚ) ≤ logDef_64 A B := by
    refine aux_le_lem_4174 A ?_ hJ1
    rcases le_or_gt |(A : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      exact le_self_pow₀ h.le (by norm_num)
  have hB : ht (B : ℚ) ≤ logDef_64 A B := by
    refine aux_le_lem_4174 B ?_ hJ1
    rcases le_or_gt |(B : ℝ)| 1 with h | h
    · exact le_trans (by linarith) (le_max_right _ _)
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      rw [← sq_abs]
      exact le_self_pow₀ h.le two_ne_zero
  have h0 : ht (0 : ℚ) = 0 := by simp [ht, Height.logHeight₁_zero]
  have h1 : ht (1 : ℚ) = 0 := by simp [ht, Height.logHeight₁_one]
  have h_step_36023 : polyFinsetCoeffDef_5 (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) ≤ 2 * logDef_64 A B := by
    simp only [polyFinsetCoeffDef_5, poly_eq_lem_156, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
    norm_num [h0, h1]
    linarith
  have hsum : 0 ≤ ∑ p ∈ S, Real.log p := Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p
  have hnorm : aux_decl_841 S' ≤ ∑ p ∈ S, Real.log p := by
    classical
    simp only [aux_decl_841, finrank_self, Nat.cast_one, div_one, ideal_eq_lem_60]
    rw [hS', Finset.sum_preimage' natGenerator S _ (fun p : ℕ => Real.log p)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun p _ _ => Real.log_natCast_nonneg p
  rw [h_step_43670] at key
  have hT : 1 + polyFinsetCoeffDef_5 (X ^ 3 + C (A : ℚ) * X + C (B : ℚ)) + aux_decl_841 S' ≤
      2 * (1 + logDef_64 A B + ∑ p ∈ S, Real.log p) := by
    linarith
  have e2 := mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg (α := ℝ) c)
  linarith

end AuxNs3019

