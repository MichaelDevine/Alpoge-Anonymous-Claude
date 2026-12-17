import Proofs.NumberField.NumberFieldPlaceFinrank66

noncomputable section
namespace aux_sym_5167.F
open NumberField UniqueFactorizationMonoid
open aux_sym_4249.AuxNs4096.CoprimeLogNs (ex aux_sym_205 aux_sym_196)

namespace NumberFieldIdealNs6

theorem aux_eq_lem_9685 {r v : ℕ} (aux_sym_6589 : 0 < v) (h : v ≤ r ^ 2) : ex r (aux_sym_205 r v) = v ∧
    aux_sym_196 r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => aux_sym_6589.ne' (congrArg Fin.val e)
  simp only [ex, aux_sym_205, aux_sym_196, h, ↓reduceDIte, ↓reduceIte, this, and_self]

theorem aux_eq_lem_4704 {r v : ℕ} (h : r ^ 2 < v) : ex r (aux_sym_205 r v) = r ∧ aux_sym_196 r v = v / r := by
  simp only [ex, aux_sym_205, aux_sym_196, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

theorem aux_le_lem_4012 {r v : ℕ} (aux_sym_6589 : 0 < v) : ex r (aux_sym_205 r v) * aux_sym_196 r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(aux_eq_lem_9685 aux_sym_6589 h).2, (aux_eq_lem_9685 aux_sym_6589 h).1, mul_one]
  · rw [(aux_eq_lem_4704 h).2, (aux_eq_lem_4704 h).1]
    exact Nat.mul_div_le v r

theorem aux_le_lem_9520 {r : ℕ} (hr : 1 ≤ r) {v : ℕ} (aux_sym_6589 : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (aux_sym_205 r v) : ℝ) - 1) * aux_sym_196 r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(aux_eq_lem_9685 aux_sym_6589 h).2, (aux_eq_lem_9685 aux_sym_6589 h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(aux_eq_lem_4704 h).2, (aux_eq_lem_4704 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Ideal (𝓞 F))]

def aux_decl_716 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) : Ideal (𝓞 F) :=
  ∏ P ∈ (normalizedFactors I).toFinset with aux_sym_205 r ((normalizedFactors I).count P) = j,
    P ^ aux_sym_196 r ((normalizedFactors I).count P)

theorem lt_of_ideal_lem {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    0 < (normalizedFactors I).count P :=
  Multiset.count_pos.2 (Multiset.mem_toFinset.1 hP)

theorem ideal_ne_zero_lem {I P : Ideal (𝓞 F)} (hP : P ∈ (normalizedFactors I).toFinset) :
    (Ideal.absNorm P : ℝ) ≠ 0 := by
  have h0 : P ≠ ⊥ := (prime_of_normalized_factor P (Multiset.mem_toFinset.1 hP)).ne_zero
  exact Nat.cast_ne_zero.2 fun e => h0 (Ideal.absNorm_eq_zero_iff.1 e)

theorem ideal_log_mem_of_finset_lem (t : Finset (Ideal (𝓞 F))) (e : Ideal (𝓞 F) → ℕ)
    (ht : ∀ P ∈ t, (Ideal.absNorm P : ℝ) ≠ 0) :
    Real.log (Ideal.absNorm (∏ P ∈ t, P ^ e P) : ℝ) =
      ∑ P ∈ t, (e P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [map_prod, Nat.cast_prod, Real.log_prod fun P hP => ?_]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [map_pow, Nat.cast_pow, Real.log_pow]
  · rw [map_pow, Nat.cast_pow]
    exact pow_ne_zero _ (ht P hP)

theorem prod_eq_of_ideal_lem_3 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    ∏ P ∈ (normalizedFactors I).toFinset, P ^ (normalizedFactors I).count P = I := by
  rw [← Finset.prod_multiset_count]
  exact associated_iff_eq.1 (prod_normalizedFactors hI)

theorem prod_eq_of_ideal_lem_4 (r : ℕ) (I : Ideal (𝓞 F)) :
    ∏ j, aux_decl_716 r I j ^ ex r j = ∏ P ∈ (normalizedFactors I).toFinset,
      P ^ (ex r (aux_sym_205 r ((normalizedFactors I).count P)) * aux_sym_196 r
          ((normalizedFactors I).count P)) := by
  rw [← Finset.prod_fiberwise (normalizedFactors I).toFinset
    (fun P => aux_sym_205 r ((normalizedFactors I).count P))]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [aux_decl_716, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun P hP => ?_
  rw [(Finset.mem_filter.1 hP).2, ← pow_mul, mul_comm]

theorem ideal_log_eq_lem_2 (r : ℕ) (I : Ideal (𝓞 F)) (j : Fin (r ^ 2 + 1)) :
    Real.log (Ideal.absNorm (aux_decl_716 r I j) : ℝ) =
      ∑ P ∈ (normalizedFactors I).toFinset with aux_sym_205 r ((normalizedFactors I).count P) = j,
        (aux_sym_196 r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
  rw [aux_decl_716]
  exact ideal_log_mem_of_finset_lem _ _ fun P hP => ideal_ne_zero_lem (Finset.mem_filter.1 hP).1

end NumberFieldIdealNs6

open NumberFieldIdealNs6 in
theorem aux_lem_18237 : logSumProdDef := by
  intro F _ _ r hr I hI
  have hr1 : 1 ≤ r := le_trans (by norm_num) hr
  refine ⟨aux_decl_716 r I, ?_, ?_⟩
  · rw [prod_eq_of_ideal_lem_4]
    conv_rhs => rw [← prod_eq_of_ideal_lem_3 hI]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun P hP => pow_dvd_pow _ (aux_le_lem_4012 (lt_of_ideal_lem hP))
  · have h_step_34979 : Real.log (Ideal.absNorm I : ℝ) = ∑ P ∈ (normalizedFactors I).toFinset,
        ((normalizedFactors I).count P : ℝ) * Real.log (Ideal.absNorm P : ℝ) := by
      conv_lhs => rw [← prod_eq_of_ideal_lem_3 hI]
      exact ideal_log_mem_of_finset_lem _ _ fun P hP => ideal_ne_zero_lem hP
    have hR : ∑ j, ((ex r j : ℝ) - 1) * Real.log (Ideal.absNorm (aux_decl_716 r I j) : ℝ) =
        ∑ P ∈ (normalizedFactors I).toFinset,
            ((ex r (aux_sym_205 r ((normalizedFactors I).count P)) : ℝ) - 1) *
          ((aux_sym_196 r ((normalizedFactors I).count P) : ℝ) * Real.log (Ideal.absNorm P : ℝ)) := by
      simp_rw [ideal_log_eq_lem_2, Finset.mul_sum]
      rw [← Finset.sum_fiberwise (normalizedFactors I).toFinset
        (fun P => aux_sym_205 r ((normalizedFactors I).count P))]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun P hP => ?_
      rw [(Finset.mem_filter.1 hP).2]
    rw [hR, h_step_34979, numberFieldIdealLogDef_5, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 := aux_le_lem_9520 hr1 (lt_of_ideal_lem hP)
    have h2 : 0 ≤ Real.log (Ideal.absNorm P : ℝ) := Real.log_natCast_nonneg _
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    calc (1 - 2 / (r : ℝ)) * (((normalizedFactors I).count P : ℝ) * Real.log
          (Ideal.absNorm P : ℝ)) -
          Real.log (Ideal.absNorm P : ℝ)
        = (((normalizedFactors I).count P : ℝ) - 1 - 2 / r * ((normalizedFactors I).count P : ℝ)) *
            Real.log (Ideal.absNorm P : ℝ) := by ring
      _ ≤ _ := h3
      _ = _ := by ring

end aux_sym_5167.F
