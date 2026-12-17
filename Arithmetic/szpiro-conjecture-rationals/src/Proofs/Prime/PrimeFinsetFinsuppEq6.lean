module

public import Proofs.Prime.PrimeCoprimeFinset5

@[expose] public section

namespace AuxNs3019.AuxNs531

open AuxNs3019.AuxNs2509

private lemma aux_eq_lem_2324 {m : ℕ} (hm : m ≠ 0) (c : ℝ) :
    finsetSumDef_74 m (fun _ _ => c) = c := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  simp only [finsetSumDef_74, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

private lemma aux_le_lem_10596 {m : ℕ} {φ ψ : ℤ → ℤ → ℝ} (h : ∀ A B, φ A B ≤ ψ A B) :
    finsetSumDef_74 m φ ≤ finsetSumDef_74 m ψ := by
  unfold finsetSumDef_74
  gcongr with a _ b _
  exact h _ _

private lemma aux_le_lem_9628 {m : ℕ} {φ : ℤ → ℤ → ℝ} (h : ∀ A B, 0 ≤ φ A B) :
    0 ≤ finsetSumDef_74 m φ :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h _ _) (by positivity)

private lemma aux_eq_lem_9256 (m : ℕ) (c : ℝ) (φ : ℤ → ℤ → ℝ) :
    finsetSumDef_74 m (fun A B => c * φ A B) = c * finsetSumDef_74 m φ := by
  simp only [finsetSumDef_74, ← Finset.mul_sum, mul_div_assoc]

private lemma aux_le_lem_4486 (P : Prop) : 0 ≤ aux_sym_9688 P := by
  unfold aux_sym_9688
  split_ifs <;> norm_num

private lemma eq_of_prime_lem_97 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    auxDef_8328 f (p ^ e) = finsetSumDef_74 (p ^ (6 * e)) fun A B =>
      (aux_sym_10987 p e A B : ℝ) * aux_sym_1667 f p e A B ^ ((5 : ℝ) / 6) := by
  have h_step_56076 (A B : ℤ) : aux_sym_9229 (p ^ e) A B = aux_sym_10987 p e A B := by
    rw [aux_sym_9229, hp.factorization_pow, Finsupp.prod_single_index]
    simp [aux_sym_10987]
  have aux_sym_3318 (A B : ℤ) : prodDef_65 f (p ^ e) A B = aux_sym_1667 f p e A B := by
    rw [prodDef_65, hp.factorization_pow, Finsupp.prod_single_index]
    simp [aux_sym_1667]
  simp only [auxDef_8328, h_step_56076, aux_sym_3318]
  rw [show (p ^ e) ^ 6 = p ^ (6 * e) by ring]

private lemma aux_ne_zero_lem_881 (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (aux_sym_8215 : p < 5)
    (k : ℕ) (A B : ℤ) :
    (aux_sym_10987 p (k + 2) A B : ℝ) * aux_sym_1667 f p (k + 2) A B ^ ((5 : ℝ) / 6) =
      aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ aux_sym_5260 p A B ∧ auxDef_13015 p A B = k) *
        ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) := by
  have hs : auxDef_9249 p A B := Or.inl aux_sym_8215
  have ht : auxDef_1166 p A B = 0 := by simp [auxDef_1166, aux_sym_8215]
  have aux_sym_3318 : aux_sym_1667 f p (k + 2) A B = (p : ℝ) ^ k / (p : ℝ) ^ f p A B := by
    simp [aux_sym_1667, aux_sym_8215]
  rw [aux_sym_3318, aux_sym_10987, aux_sym_9688, auxDef_9711, ht, Nat.sub_zero]
  split_ifs <;> first | omega | simp_all

theorem aux_lem_33282 : auxDef_7566 := by
  intro hd f p hp
  have hprime : p.Prime := by rcases hp with rfl | rfl <;> norm_num
  have aux_sym_8215 : p < 5 := by rcases hp with rfl | rfl <;> norm_num
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hnn (k : ℕ) (A B : ℤ) : 0 ≤ aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ aux_sym_5260 p A B ∧
      auxDef_13015 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) :=
    mul_nonneg (aux_le_lem_4486 _) (by positivity)
  refine ⟨?_, fun k => ?_, fun k => ⟨aux_le_lem_9628 (hnn k), ?_⟩, ?_⟩
  · conv_lhs => rw [← pow_one p]
    rw [eq_of_prime_lem_97 f hprime]
    have h (A B : ℤ) : (aux_sym_10987 p 1 A B : ℝ) * aux_sym_1667 f p 1 A B ^ ((5 : ℝ) / 6) = -1 := by
      simp [aux_sym_10987, aux_sym_1667, auxDef_9249, aux_sym_8215]
    simp only [h]
    exact aux_eq_lem_2324 (pow_ne_zero _ hprime.ne_zero) _
  · rw [eq_of_prime_lem_97 f hprime, auxDef_8354]
    congr 1
    funext A B
    exact aux_ne_zero_lem_881 f aux_sym_8215 k A B
  · have aux_sym_2202 (A B : ℤ) : aux_sym_9688 (aux_sym_2112 A B ≠ 0 ∧ aux_sym_5260 p A B ∧
          auxDef_13015 p A B = k) * ((p : ℝ) ^ k / (p : ℝ) ^ f p A B) ^ ((5 : ℝ) / 6) ≤
        ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) *
          aux_sym_9688 (aux_sym_5260 p A B ∧ (p : ℤ) ^ k ∣ aux_sym_2112 A B) := by
      unfold aux_sym_9688
      split_ifs with h1 h2
      · rw [mul_one, one_mul]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_self (by positivity) (one_le_pow₀ hp1.le)) (by norm_num)
      · exact absurd ⟨h1.2.1, h1.2.2 ▸ padicValInt_dvd _⟩ h2
      · rw [zero_mul, mul_one]
        positivity
      · simp
    have aux_sym_4200 : ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) = (p : ℝ) ^ k * (p : ℝ) ^ (-(k : ℝ) / 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le, ← Real.rpow_add hp0]
      ring_nf
    calc auxDef_8354 f p k
        ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * finsetSumDef_74 (p ^ (6 * (k + 2))) fun A B =>
            aux_sym_9688 (aux_sym_5260 p A B ∧ (p : ℤ) ^ k ∣ aux_sym_2112 A B) := by
          rw [← aux_eq_lem_9256]
          exact aux_le_lem_10596 aux_sym_2202
      _ ≤ ((p : ℝ) ^ k) ^ ((5 : ℝ) / 6) * ((p : ℝ) ^ 12 / (p : ℝ) ^ k) := by
          gcongr
          exact hd p hp k _ (by omega)
      _ = (p : ℝ) ^ 12 * (p : ℝ) ^ (-(k : ℝ) / 6) := by
          rw [aux_sym_4200]
          field_simp
  · have hm : 1 < p ^ (6 * (0 + 2)) := Nat.one_lt_pow (by norm_num) hprime.one_lt
    have h31 : aux_sym_2112 1 1 = 31 := by norm_num [aux_sym_2112]
    have h_step_23599 : aux_sym_5260 p 1 1 := by
      rcases hp with rfl | rfl <;> norm_num [aux_sym_5260]
    have h_step_26621 : auxDef_13015 p 1 1 = 0 := by
      rw [auxDef_13015, h31]
      exact padicValInt.eq_zero_of_not_dvd (by rcases hp with rfl | rfl <;> norm_num)
    refine div_pos (Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => hnn _ _ _)
      ⟨1, Finset.mem_range.2 hm, Finset.sum_pos' (fun _ _ => hnn _ _ _)
        ⟨1, Finset.mem_range.2 hm, ?_⟩⟩) (by positivity)
    have hD : aux_sym_2112 1 1 ≠ 0 := by rw [h31]; norm_num
    simp only [Nat.cast_one, aux_sym_9688, hD, h_step_23599, h_step_26621, ne_eq, not_false_eq_true, and_self,
      ↓reduceIte, one_mul]
    positivity

end AuxNs3019.AuxNs531
