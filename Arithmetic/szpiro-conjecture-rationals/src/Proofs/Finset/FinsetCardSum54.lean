module

public import Proofs.Prime.PrimeFinsetCard4

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Finset Real

private def auxDef_761 (m : ℕ) (q : ℤ × ℤ) : ℕ × ℕ :=
  ((q.1 % (m : ℤ)).toNat, (q.2 % (m : ℤ)).toNat)

private theorem aux_iff_lem_2087 {m a : ℕ} (ha : a < m) (x : ℤ) :
    (x % (m : ℤ)).toNat = a ↔ x ≡ a [ZMOD m] := by
  have h0 : 0 ≤ x % (m : ℤ) := Int.emod_nonneg x (by omega)
  have ha' : (a : ℤ) < m := by exact_mod_cast ha
  rw [Int.ModEq, Int.emod_eq_of_lt (by positivity : (0 : ℤ) ≤ a) ha']
  omega

private theorem aux_mem_lem_1473 {m : ℕ} (hm : 0 < m) (q : ℤ × ℤ) :
    auxDef_761 m q ∈ range m ×ˢ range m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg q.1 hm'.ne'
  have h2 := Int.emod_lt_of_pos q.1 hm'
  have h3 := Int.emod_nonneg q.2 hm'.ne'
  have h4 := Int.emod_lt_of_pos q.2 hm'
  simp only [auxDef_761, mem_product, mem_range]
  omega

private theorem aux_iff_lem_1500 {m : ℕ} {p : ℕ × ℕ} (hp : p ∈ range m ×ˢ range m)
    (q : ℤ × ℤ) : auxDef_761 m q = p ↔ q.1 ≡ p.1 [ZMOD m] ∧ q.2 ≡ p.2 [ZMOD m] := by
  rw [mem_product, mem_range, mem_range] at hp
  rw [auxDef_761, Prod.ext_iff, aux_iff_lem_2087 hp.1, aux_iff_lem_2087 hp.2]

private theorem aux_le_lem_3108 {n : ℕ} {X V : ℝ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hV0 : 0 ≤ V)
    (hV : V ≤ n * X) :
    16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + V ^ ((1 : ℝ) / 2) + V * (X ^ 2) ^ (-(1 : ℝ) / 6)) ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have h_step_54353 : 0 < X := zero_lt_one.trans_le hX
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have aux_sym_5406 : ∀ r : ℝ, (X ^ 2) ^ r = X ^ (2 * r) := fun r => by
    rw [← rpow_natCast, ← rpow_mul h_step_54353.le]; norm_num
  rw [aux_sym_5406, aux_sym_5406]
  have hXe : 0 ≤ X ^ ((2 : ℝ) / 3) := rpow_nonneg h_step_54353.le _
  have h1 : X ^ (2 * ((1 : ℝ) / 3)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by norm_num]
    exact le_mul_of_one_le_left hXe hn1
  have h2 : V ^ ((1 : ℝ) / 2) ≤ n * X ^ ((2 : ℝ) / 3) := by
    calc V ^ ((1 : ℝ) / 2) ≤ (n * X) ^ ((1 : ℝ) / 2) := rpow_le_rpow hV0 hV (by norm_num)
      _ = (n : ℝ) ^ ((1 : ℝ) / 2) * X ^ ((1 : ℝ) / 2) := mul_rpow (by positivity) h_step_54353.le
      _ ≤ (n : ℝ) ^ (1 : ℝ) * X ^ ((2 : ℝ) / 3) :=
          mul_le_mul (rpow_le_rpow_of_exponent_le hn1 (by norm_num))
            (rpow_le_rpow_of_exponent_le hX (by norm_num)) (rpow_nonneg h_step_54353.le _) (by positivity)
      _ = n * X ^ ((2 : ℝ) / 3) := by rw [rpow_one]
  have h3 : V * X ^ (2 * (-(1 : ℝ) / 6)) ≤ n * X ^ ((2 : ℝ) / 3) := by
    have hsplit : X ^ ((2 : ℝ) / 3) = X * X ^ (2 * (-(1 : ℝ) / 6)) := by
      rw [← rpow_one_add' h_step_54353.le (by norm_num)]; norm_num
    rw [hsplit, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hV (rpow_nonneg h_step_54353.le _)
  linarith

private noncomputable def auxDef_10905 (f : ℕ → ℤ → ℤ → ℕ) (X : ℝ) (n : ℕ) (p : ℕ × ℕ) : ℝ :=
  aux_sym_9229 n p.1 p.2 *
    (auxDef_3035 * (prodDef_65 f n p.1 p.2 * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2)

private theorem sum_le_of_finset_lem_16 (h_step_40890 : cardDef_6) (hper : auxDef_1771)
    (aux_sym_7917 : auxDef_8906) {f : ℕ → ℤ → ℤ → ℕ} (hf : auxDef_8062 f) {n : ℕ} {X : ℝ}
    (hn : 1 ≤ n) (h_step_42654 : (n : ℝ) ≤ X) {U : Finset (ℤ × ℤ)}
    (hU : ∀ q ∈ U, aux_sym_2112 q.1 q.2 ≠ 0 ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2)
    (h_step_2229 : ∀ q : ℤ × ℤ, aux_sym_2112 q.1 q.2 ≠ 0 → ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 →
      ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ n * X → q ∈ U)
    {p : ℕ × ℕ} (hp : p ∈ range (n ^ 6) ×ˢ range (n ^ 6)) :
    |∑ q ∈ U with auxDef_761 (n ^ 6) q = p, auxDef_12064 f X n q.1 q.2 - auxDef_10905 f X n p| ≤
      48 * n * X ^ ((2 : ℝ) / 3) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hX : 1 ≤ X := hn1.trans h_step_42654
  have h_step_54353 : 0 < X := zero_lt_one.trans_le hX
  have h_step_11500 : ∀ q ∈ {q ∈ U | auxDef_761 (n ^ 6) q = p},
      aux_sym_9229 n q.1 q.2 = aux_sym_9229 n p.1 p.2 ∧
      (aux_sym_9229 n p.1 p.2 ≠ 0 → prodDef_65 f n q.1 q.2 = prodDef_65 f n p.1 p.2) := by
    intro q hq
    rw [mem_filter, aux_iff_lem_1500 hp] at hq
    have h := hper f hf n q.1 q.2 p.1 p.2 (by exact_mod_cast hq.2.1) (by exact_mod_cast hq.2.2)
    exact ⟨h.1, fun hs => h.2 (h.1 ▸ hs)⟩
  rcases eq_or_ne (aux_sym_9229 n p.1 p.2) 0 with hs | hs
  · have aux_sym_6647 : ∑ q ∈ U with auxDef_761 (n ^ 6) q = p, auxDef_12064 f X n q.1 q.2 = 0 :=
      sum_eq_zero fun q hq => by simp [auxDef_12064, (h_step_11500 q hq).1, hs]
    rw [aux_sym_6647, auxDef_10905, hs]
    simp only [Int.cast_zero, zero_mul, sub_zero, abs_zero]
    positivity
  set v := prodDef_65 f n p.1 p.2
  have aux_sym_6589 := (aux_sym_7917 f n p.1 p.2).2 hn
  set S := {q ∈ U | auxDef_761 (n ^ 6) q = p ∧ ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ v * X}
  have hsum : ∑ q ∈ U with auxDef_761 (n ^ 6) q = p, auxDef_12064 f X n q.1 q.2 =
      aux_sym_9229 n p.1 p.2 * (S.card : ℝ) := by
    rw [card_filter, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun q hq => ?_
    by_cases hqp : auxDef_761 (n ^ 6) q = p
    · have hq' : q ∈ {q ∈ U | auxDef_761 (n ^ 6) q = p} := mem_filter.2 ⟨hq, hqp⟩
      simp only [hqp, true_and, auxDef_12064, (h_step_11500 q hq').1, (h_step_11500 q hq').2 hs, aux_sym_9688]
      split_ifs <;> simp
    · simp [hqp]
  have hS : ∀ q : ℤ × ℤ, q ∈ S ↔ aux_sym_2112 q.1 q.2 ≠ 0 ∧
      ((|aux_sym_2112 q.1 q.2| : ℤ) : ℝ) ≤ v * X ∧ ((|q.1| ^ 3 : ℤ) : ℝ) ≤ X ^ 2 ∧
      q.1 ≡ p.1 [ZMOD (n ^ 6 : ℕ)] ∧ q.2 ≡ p.2 [ZMOD (n ^ 6 : ℕ)] := by
    intro q
    rw [mem_filter, aux_iff_lem_1500 hp]
    constructor
    · rintro ⟨hq, aux_sym_446, hD⟩
      exact ⟨(hU q hq).1, hD, (hU q hq).2, aux_sym_446⟩
    · rintro ⟨hD0, hD, hA, aux_sym_446⟩
      refine ⟨h_step_2229 q hD0 hA (hD.trans ?_), aux_sym_446, hD⟩
      exact mul_le_mul_of_nonneg_right aux_sym_6589.2 h_step_54353.le
  have h_step_38188 : v * X ≤ X ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (aux_sym_6589.2.trans h_step_42654) h_step_54353.le
  have h_step_45713 := h_step_40890 (v * X) (X ^ 2) (mul_pos aux_sym_6589.1 h_step_54353) h_step_38188 (one_le_pow₀ hX) (n ^ 6)
    (Nat.one_le_iff_ne_zero.2 (by positivity)) p.1 p.2 S hS
  have hs1 : |(aux_sym_9229 n p.1 p.2 : ℝ)| ≤ 1 := by exact_mod_cast (aux_sym_7917 f n p.1 p.2).1
  rw [hsum, auxDef_10905, ← mul_sub, abs_mul]
  calc |(aux_sym_9229 n p.1 p.2 : ℝ)| *
        |(S.card : ℝ) - auxDef_3035 * (v * X) ^ ((5 : ℝ) / 6) / ((n ^ 6 : ℕ) : ℝ) ^ 2|
      ≤ 1 * (16 * ((X ^ 2) ^ ((1 : ℝ) / 3) + (v * X) ^ ((1 : ℝ) / 2) +
          v * X * (X ^ 2) ^ (-(1 : ℝ) / 6))) :=
        mul_le_mul hs1 h_step_45713 (abs_nonneg _) zero_le_one
    _ ≤ 48 * n * X ^ ((2 : ℝ) / 3) := by
        rw [one_mul]
        exact aux_le_lem_3108 hn hX (mul_pos aux_sym_6589.1 h_step_54353).le
          (mul_le_mul_of_nonneg_right aux_sym_6589.2 h_step_54353.le)

theorem aux_lem_25081 : auxDef_1405 := by
  intro h_step_40890 hper aux_sym_7917 f hf n X hn h_step_42654 U hU h_step_2229
  have hm : 0 < n ^ 6 := by positivity
  have h_step_54353 : 0 ≤ X := (Nat.cast_nonneg n).trans h_step_42654
  have h_step_7688 : auxDef_3035 * auxDef_8328 f n * X ^ ((5 : ℝ) / 6) =
      ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6), auxDef_10905 f X n p := by
    rw [sum_product, auxDef_8328, finsetSumDef_74]
    simp only [auxDef_10905, mul_sum, sum_mul, sum_div]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [mul_rpow ((aux_sym_7917 f n a b).2 hn).1.le h_step_54353]
    ring
  rw [h_step_7688, ← sum_fiberwise_of_maps_to (fun q _ => aux_mem_lem_1473 hm q), ← sum_sub_distrib]
  calc |∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
        (∑ q ∈ U with auxDef_761 (n ^ 6) q = p, auxDef_12064 f X n q.1 q.2 -
          auxDef_10905 f X n p)|
      ≤ ∑ p ∈ range (n ^ 6) ×ˢ range (n ^ 6),
          |∑ q ∈ U with auxDef_761 (n ^ 6) q = p, auxDef_12064 f X n q.1 q.2 -
            auxDef_10905 f X n p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ range (n ^ 6) ×ˢ range (n ^ 6), 48 * (n : ℝ) * X ^ ((2 : ℝ) / 3) :=
        sum_le_sum fun p hp => sum_le_of_finset_lem_16 h_step_40890 hper aux_sym_7917 hf hn h_step_42654 hU h_step_2229 hp
    _ = 48 * (n : ℝ) ^ 13 * X ^ ((2 : ℝ) / 3) := by
        rw [sum_const, card_product, card_range, nsmul_eq_mul]
        push_cast
        ring

end AuxNs3019.AuxNs531
