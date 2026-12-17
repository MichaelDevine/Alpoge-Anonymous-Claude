module
public import Proofs.Prime.PrimeCoprimeFinset5

public section

namespace AuxNs3019.AuxNs531

private lemma aux_eq_lem_2418 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    finsetSumDef_74 m (fun A B => φ A B + ψ A B) = finsetSumDef_74 m φ + finsetSumDef_74 m ψ := by
  simp only [finsetSumDef_74, Finset.sum_add_distrib, add_div]

private lemma aux_eq_lem_10031 (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    finsetSumDef_74 m (fun A B => φ A B - ψ A B) = finsetSumDef_74 m φ - finsetSumDef_74 m ψ := by
  simp only [finsetSumDef_74, Finset.sum_sub_distrib, sub_div]

private lemma aux_eq_lem_11547 (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    finsetSumDef_74 m (fun A B => -φ A B) = -finsetSumDef_74 m φ := by
  simp only [finsetSumDef_74, Finset.sum_neg_distrib, neg_div]

private lemma aux_eq_lem_4132 (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    finsetSumDef_74 m (fun A B => φ A B * c) = finsetSumDef_74 m φ * c := by
  simp only [finsetSumDef_74, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma aux_eq_zero_lem_1698 (m : ℕ) : finsetSumDef_74 m (fun _ _ => 0) = 0 := by
  simp [finsetSumDef_74]

private lemma eq_of_prime_lem_28 {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    aux_sym_9229 (p ^ e) A B = aux_sym_10987 p e A B := by
  rw [aux_sym_9229, hp.factorization_pow, Finsupp.prod_single_index (by simp [aux_sym_10987])]

private lemma eq_of_prime_lem_124 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : prodDef_65 f (p ^ e) A B = aux_sym_1667 f p e A B := by
  rw [prodDef_65, hp.factorization_pow, Finsupp.prod_single_index (by simp [aux_sym_1667])]

private lemma aux_eq_lem_14125 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (aux_sym_8215 : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    aux_sym_1667 f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [aux_sym_1667, show ¬ p < 5 by omega]

private lemma eq_of_prime_lem_14 (aux_sym_903 : auxDef_8089) (h_step_14244 : primeDef_41) {p : ℕ}
    (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (k : ℕ) :
    finsetSumDef_74 (p ^ ((k + 2) * 6)) (fun A B => auxDef_9207 p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [auxDef_9207, aux_eq_lem_10031, aux_eq_zero_lem_1698,
        aux_sym_903 p hp.one_lt.le, h_step_14244 p hp aux_sym_8215]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact aux_eq_zero_lem_1698 _

private lemma of_prime_lem_36 (hsplit : primeDef_130) (h_step_8216 : primeDef_8)
    (aux_sym_903 : auxDef_8089) (h_step_14244 : primeDef_41) {p : ℕ} (hp : p.Prime) (aux_sym_8215 : 5 ≤ p) (k : ℕ) :
    finsetSumDef_74 (p ^ ((k + 2) * 6)) (fun A B => (aux_sym_10987 p (k + 2) A B : ℝ)) =
      aux_sym_2327 p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp aux_sym_8215 _ _).2.1, finsetSumDef_74, aux_sym_2327]
  have h_step_56076 : (fun A B => (aux_sym_10987 p (k + 2) A B : ℝ)) = fun A B =>
      aux_sym_9688 (auxDef_7820 p (k + 1) A B) - aux_sym_9688 (auxDef_7820 p (k + 2) A B) +
      ((if 5 ≤ k then
        aux_sym_9688 (auxDef_8618 p (k - 4) A B) - aux_sym_9688 (auxDef_8618 p (k - 3) A B)
      else 0) + auxDef_9207 p A B k) := by
    funext A B
    rw [(hsplit p hp aux_sym_8215 A B).2.2 k hk, add_assoc]
  rw [h_step_56076, aux_eq_lem_2418, aux_eq_lem_10031, aux_eq_lem_2418,
    eq_of_prime_lem_14 aux_sym_903 h_step_14244 hp aux_sym_8215,
    h_step_8216 p hp aux_sym_8215 _ _ (by omega) (by omega), h_step_8216 p hp aux_sym_8215 _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, aux_eq_zero_lem_1698, aux_sym_2327]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, aux_eq_lem_10031, aux_sym_2327,
      h_step_14244 p hp aux_sym_8215 (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      h_step_14244 p hp aux_sym_8215 (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem aux_lem_7784 : auxDef_5127 := by
  intro hsplit h_step_8216 aux_sym_903 h_step_14244 f p hp aux_sym_8215
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : auxDef_8328 f p = auxDef_8328 f (p ^ 1) := by rw [pow_one]
    have h_step_56076 : (fun A B => (aux_sym_10987 p 1 A B : ℝ)) = fun A B =>
        -(aux_sym_9688 (auxDef_7820 p 2 A B) + aux_sym_9688 (auxDef_14049   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp aux_sym_8215 A B).1
    rw [hcoeff, auxDef_8328]
    simp only [eq_of_prime_lem_28 hp, eq_of_prime_lem_124 f hp]
    simp only [aux_sym_1667, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, h_step_56076,
      aux_eq_lem_11547, aux_eq_lem_2418, h_step_8216 p hp aux_sym_8215 2 (1 *      6) (by omega) (by omega),
      aux_sym_903 p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [auxDef_8328, eq_of_prime_lem_28 hp, eq_of_prime_lem_124 f hp,
      aux_eq_lem_14125 f aux_sym_8215, aux_eq_lem_4132, ← pow_mul,
      of_prime_lem_36 hsplit h_step_8216 aux_sym_903 h_step_14244 hp aux_sym_8215]

end AuxNs3019.AuxNs531
