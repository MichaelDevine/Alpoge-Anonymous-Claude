module

public import Proofs.Measure.MeasurePrimeCoprime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509 Finset

private theorem of_prime_lem_166 {q c x : ℤ} (hq : Prime q) {i j : ℕ}
    (hc : ¬q ^ (i + 1) ∣ c) (h : q ^ (i + j) ∣ c * x) : q ^ j ∣ x := by
  rw [← emultiplicity_lt_iff_not_dvd] at hc
  rw [pow_dvd_iff_le_emultiplicity, emultiplicity_mul hq] at h
  rw [pow_dvd_iff_le_emultiplicity]
  generalize emultiplicity q c = d at hc h
  generalize emultiplicity q x = e at h ⊢
  induction d using ENat.recTopCoe with
  | top => exact absurd hc not_top_lt
  | coe d =>
    induction e using ENat.recTopCoe with
    | top => exact le_top
    | coe e => norm_cast at hc h ⊢; omega

private theorem aux_lem_19562 {p : ℕ} (hp : p = 2 ∨ p = 3) {A B : ℤ}
    (h_step_23599 : aux_sym_5260 p A B) (hD : (p : ℤ) ^ 12 ∣ aux_sym_2112 A B) : ¬(p : ℤ) ^ 6 ∣ B := by
  intro hB
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  refine h_step_23599 ⟨?_, hB⟩
  have aux_sym_4104 : (p : ℤ) ^ 12 ∣ 27 * B ^ 2 :=
    Dvd.dvd.mul_left (by simpa [← pow_mul] using pow_dvd_pow_of_dvd hB 2) 27
  have aux_sym_5044 : (p : ℤ) ^ (2 + 10) ∣ 4 * A ^ 3 := by
    rw [show 4 * A ^ 3 = aux_sym_2112 A B - 27 * B ^ 2 by unfold aux_sym_2112; ring]
    exact dvd_sub hD aux_sym_4104
  have h_step_42554 := of_prime_lem_166 hq (by rcases hp with rfl | rfl <;> norm_num) aux_sym_5044
  rw [pow_three] at h_step_42554
  by_contra hA
  have h7 := of_prime_lem_166 (i := 3) (j := 7) hq hA h_step_42554
  exact hA (of_prime_lem_166 (i := 3) hq hA h7)

private theorem aux_sym_9562 {p k : ℕ} (hp : p = 2 ∨ p = 3) (hk : 12 ≤ k)
    {A B B' : ℤ} (h_step_23599 : aux_sym_5260 p A B) (hD : (p : ℤ) ^ k ∣ aux_sym_2112 A B)
    (hD' : (p : ℤ) ^ k ∣ aux_sym_2112 A B') :
    (p : ℤ) ^ (k - 9) ∣ B - B' ∨ (p : ℤ) ^ (k - 9) ∣ B + B' := by
  have hq : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (by rcases hp with rfl | rfl <;> norm_num)
  have hB := aux_lem_19562 hp h_step_23599 ((pow_dvd_pow _ hk).trans hD)
  have hX : (p : ℤ) ^ (3 + (6 + (k - 9))) ∣ 27 * ((B - B') * (B + B')) := by
    rw [show 3 + (6 + (k - 9)) = k by omega,
      show 27 * ((B - B') * (B + B')) = aux_sym_2112 A B - aux_sym_2112 A B' by unfold aux_sym_2112; ring]
    exact dvd_sub hD hD'
  have hX' := of_prime_lem_166 hq (by rcases hp with rfl | rfl <;> norm_num) hX
  by_cases h7 : (p : ℤ) ^ 7 ∣ B - B'
  · have h_step_21577 : ¬(p : ℤ) ^ 7 ∣ B + B' := fun h_step_21577 ↦ hB <|
      of_prime_lem_166 (i := 1) hq (by rcases hp with rfl | rfl <;> norm_num) <|
        show (p : ℤ) ^ (1 + 6) ∣ 2 * B by
          rw [show 2 * B = (B - B') + (B + B') by ring]; exact dvd_add h7 h_step_21577
    exact Or.inl (of_prime_lem_166 hq h_step_21577 (by rwa [mul_comm] at hX'))
  · exact Or.inr (of_prime_lem_166 hq h7 hX')

open Classical in
private theorem aux_le_lem_2322 {p k M : ℕ} (hp : p = 2 ∨ p = 3) (h_step_24474 : k ≤ M) (A : ℤ) :
    #{b ∈ range (p ^ M) | aux_sym_5260 p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ aux_sym_2112 A (b : ℕ)} * p ^ k ≤
      p ^ 12 * p ^ M := by
  set s := {b ∈ range (p ^ M) | aux_sym_5260 p A (b : ℕ) ∧ (p : ℤ) ^ k ∣ aux_sym_2112 A (b : ℕ)}
  have hp1 : 1 ≤ p := by rcases hp with rfl | rfl <;> norm_num
  rcases le_total k 12 with hk | hk
  · rw [mul_comm (p ^ 12)]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hp1 hk)
    exact (card_filter_le _ _).trans (card_range _).le
  rcases s.eq_empty_or_nonempty with hs | ⟨b₀, hb₀⟩
  · simp [hs]
  have h_step_24395 := (mem_filter.1 hb₀).2
  set n := p ^ (k - 9)
  have hn : 0 < n := by positivity
  have h_step_11500 : ∀ b ∈ s, (b : ℤ) ≡ b₀ [ZMOD n] ∨ (b : ℤ) ≡ -b₀ [ZMOD n] := by
    intro b hb
    rcases aux_sym_9562 hp hk h_step_24395.1 h_step_24395.2 (mem_filter.1 hb).2.2 with h | h
    · exact Or.inl (Int.modEq_iff_dvd.2 (by push_cast [n]; exact h))
    · refine Or.inr (Int.modEq_iff_dvd.2 ?_)
      rw [show -(b₀ : ℤ) - b = -(b₀ + b) by ring, dvd_neg]
      push_cast [n]; exact h
  have hcard : #s ≤ #(range (p ^ (M - (k - 9))) ×ˢ (univ : Finset Bool)) := by
    refine card_le_card_of_injOn (fun b ↦ (b / n, decide ((b : ℤ) ≡ b₀ [ZMOD n]))) ?_ ?_
    · intro b hb
      simp only [coe_product, coe_range, coe_univ, Set.mem_prod, Set.mem_Iio, Set.mem_univ,
        and_true]
      rw [Nat.div_lt_iff_lt_mul hn, ← pow_add, show M - (k - 9) + (k - 9) = M by omega]
      exact mem_range.1 (mem_filter.1 hb).1
    · intro b hb b' hb' hbb'
      simp only [Prod.mk.injEq, decide_eq_decide] at hbb'
      have aux_sym_3024 : (b : ℤ) ≡ b' [ZMOD n] := by
        rcases h_step_11500 b hb with h | h
        · exact h.trans (hbb'.2.1 h).symm
        · rcases h_step_11500 b' hb' with h' | h'
          · exact (hbb'.2.2 h').trans h'.symm
          · exact h.trans h'.symm
      have h_step_43319 : b % n = b' % n := Int.natCast_modEq_iff.1 aux_sym_3024
      calc b = n * (b / n) + b % n := (Nat.div_add_mod b n).symm
        _ = n * (b' / n) + b' % n := by rw [hbb'.1, h_step_43319]
        _ = b' := Nat.div_add_mod b' n
  simp only [card_product, card_range, card_univ, Fintype.card_bool] at hcard
  calc #s * p ^ k ≤ p ^ (M - (k - 9)) * 2 * p ^ k := Nat.mul_le_mul_right _ hcard
    _ = 2 * p ^ (M - (k - 9) + k) := by ring
    _ = 2 * p ^ (M + 9) := by rw [show M - (k - 9) + k = M + 9 by omega]
    _ ≤ p ^ 3 * p ^ (M + 9) := Nat.mul_le_mul_right _ (by rcases hp with rfl | rfl <;> norm_num)
    _ = p ^ 12 * p ^ M := by ring

theorem aux_lem_7722 : auxDef_7359 := by
  intro p hp k M h_step_24474
  classical
  have hp0 : (0 : ℝ) < p := by rcases hp with rfl | rfl <;> norm_num
  have h := sum_le_sum fun a (_ : a ∈ range (p ^ M)) ↦ aux_le_lem_2322 hp h_step_24474 (a : ℤ)
  rw [← sum_mul, sum_const, card_range, smul_eq_mul] at h
  have aux_sym_10077 : ∀ a : ℕ, ∑ b ∈ range (p ^ M),
      aux_sym_9688 (aux_sym_5260 p a b ∧ (p : ℤ) ^ k ∣ aux_sym_2112 a b) =
        #{b ∈ range (p ^ M) | aux_sym_5260 p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ aux_sym_2112 a (b : ℕ)} := by
    intro a
    rw [natCast_card_filter]
    exact sum_congr rfl fun b _ ↦ by unfold aux_sym_9688; split_ifs <;> rfl
  have h_step_41104 : (0 : ℝ) < ((p ^ M : ℕ) : ℝ) := by rw [Nat.cast_pow]; exact pow_pos hp0 M
  simp only [finsetSumDef_74, aux_sym_10077]
  rw [div_le_div_iff₀ (pow_pos h_step_41104 2) (pow_pos hp0 k)]
  have h' : ((∑ a ∈ range (p ^ M), #{b ∈ range (p ^ M) |
      aux_sym_5260 p a (b : ℕ) ∧ (p : ℤ) ^ k ∣ aux_sym_2112 a (b : ℕ)} : ℕ) : ℝ) * (p : ℝ) ^ k ≤
        (p : ℝ) ^ 12 * ((p ^ M : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast h.trans_eq (by ring)
  push_cast at h' ⊢
  exact h'

end AuxNs3019.AuxNs531
