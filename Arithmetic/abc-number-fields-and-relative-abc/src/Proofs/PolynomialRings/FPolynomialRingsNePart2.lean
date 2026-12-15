import Proofs.WittSubspace.FLogNormPart2

noncomputable section
namespace Arithmetic2.F
open NumberField UniqueFactorizationMonoid
open PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436 (ex IsSubmoduleIffPred matrix_linear_exists_of_poly_lem)

namespace PolynomialRingsNs1558

theorem polynomial_rings_ne_zero_lem_262 {r v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) (h : v ≤ r ^ 2) : ex r (IsSubmoduleIffPred r v) = v ∧
    matrix_linear_exists_of_poly_lem r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => core_arithmetic_eq_lem_15176.ne' (congrArg Fin.val e)
  simp only [ex, IsSubmoduleIffPred, matrix_linear_exists_of_poly_lem, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem polynomial_rings_le_lem_536 {r v : ℕ} (h : r ^ 2 < v) : ex r (IsSubmoduleIffPred r v) = r ∧ matrix_linear_exists_of_poly_lem r v = v / r := by
  simp only [ex, IsSubmoduleIffPred, matrix_linear_exists_of_poly_lem, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem abs_le_lem_900 {r v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) : ex r (IsSubmoduleIffPred r v) * matrix_linear_exists_of_poly_lem r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).2, (polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).1, mul_one]
  · rw [(polynomial_rings_le_lem_536 h).2, (polynomial_rings_le_lem_536 h).1]
    exact Nat.mul_div_le v r

theorem polynomial_rings_le_lem_1734 {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (core_arithmetic_eq_lem_15176 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (IsSubmoduleIffPred r v) : ℝ) - 1) * matrix_linear_exists_of_poly_lem r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).2, (polynomial_rings_ne_zero_lem_262 core_arithmetic_eq_lem_15176 h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(polynomial_rings_le_lem_536 h).2, (polynomial_rings_le_lem_536 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def IsIdealProdIdealLtPred (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with IsSubmoduleIffPred r ((normalizedFactors I).count P) = j,
    P ^ matrix_linear_exists_of_poly_lem r ((normalizedFactors I).count P)

theorem polynomial_rings_lt_of_ideal_lem {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem ideal_norm_ideal_ne_zero_lem {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem ideal_norm_ideal_log_mem_lem (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem prod_mem_of_ideal_lem_6 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem prod_mem_of_ideal_lem_12 (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, IsIdealProdIdealLtPred r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (IsSubmoduleIffPred r ((normalizedFactors I).count P)) * matrix_linear_exists_of_poly_lem r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => IsSubmoduleIffPred r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [IsIdealProdIdealLtPred, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem ideal_norm_ideal_log_mem_lem_2 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (IsIdealProdIdealLtPred r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with IsSubmoduleIffPred r ((normalizedFactors I).count P) = j,
        (matrix_linear_exists_of_poly_lem r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [IsIdealProdIdealLtPred]
  exact ideal_norm_ideal_log_mem_lem _ _ fun P hP => ideal_norm_ideal_ne_zero_lem (Finset.mem_filter.1 hP).1

end PolynomialRingsNs1558

open PolynomialRingsNs1558 in
theorem core_arithmetic_eq_lem_14082 : IsLogCoprimeSumExistsPred := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨IsIdealProdIdealLtPred r I, ?_, ?_⟩
  · rw [prod_mem_of_ideal_lem_12]
    conv_rhs => rw [← prod_mem_of_ideal_lem_6 hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (abs_le_lem_900 (polynomial_rings_lt_of_ideal_lem hP))
  · have h_log_hyp_340 : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← prod_mem_of_ideal_lem_6 hI]
      exact ideal_norm_ideal_log_mem_lem _ _ fun P hP => ideal_norm_ideal_ne_zero_lem hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (IsIdealProdIdealLtPred r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (IsSubmoduleIffPred r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((matrix_linear_exists_of_poly_lem r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [ideal_norm_ideal_log_mem_lem_2, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => IsSubmoduleIffPred r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, h_log_hyp_340, idealNormIdealLogDef_2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := polynomial_rings_le_lem_1734 hr1 (polynomial_rings_lt_of_ideal_lem hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end Arithmetic2.F
