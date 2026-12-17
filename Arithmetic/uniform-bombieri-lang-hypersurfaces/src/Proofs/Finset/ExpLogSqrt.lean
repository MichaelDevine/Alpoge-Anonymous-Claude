import Proofs.Measure.MeasureMvpolyTrace
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

namespace aux_sym_5167.AuxNs6095

open aux_sym_4249.AuxNs4096.aux_sym_9450 (aux_sym_384)

private def auxDef_3810 {ι : Type} (dep : ι → ℕ) : aux_sym_384 dep ≃ Σ l, Fin (dep l) where
  toFun v := ⟨v.1.1, v.1.2, v.2⟩
  invFun s := ⟨(s.1, s.2), s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_eq_lem_148 {ι : Type} [Fintype ι] (dep : ι → ℕ) :
    Fintype.card (aux_sym_384 dep) = ∑ l, dep l := by
  rw [Fintype.card_congr (auxDef_3810 dep), Fintype.card_sigma]
  simp

private theorem sum_eq_lem_857 {ι : Type} [Fintype ι] (dep : ι → ℕ) (g : ℕ → ℝ) :
    ∑ β : aux_sym_384 dep, g β.1.2 = ∑ l, ∑ j ∈ Finset.range (dep l), g j := by
  refine (Fintype.sum_equiv (auxDef_3810 dep) _ (fun s => g s.2.1) fun _ => rfl).trans ?_
  rw [Fintype.sum_sigma]
  simp [Fin.sum_univ_eq_sum_range (fun j => g j)]

private theorem log_le_lem_735 (n : ℕ) : (harmonic n : ℝ) ≤ Nat.log 2 n + 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have h2 : ((n : ℕ) : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two n
  have h3 : Real.log n < ((Nat.log 2 n + 1 : ℕ) : ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    exact Real.log_lt_log (by exact_mod_cast hn) h2
  have h4 := Real.log_two_lt_d9
  have h5 := harmonic_le_one_add_log n
  push_cast at h3
  have hk : (0 : ℝ) ≤ Nat.log 2 n := Nat.cast_nonneg _
  nlinarith

private theorem exp_le_lem_182 (m : ℕ) : Real.exp ((m : ℝ) / 2) ≤ 2 ^ m := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have := Real.log_two_gt_d9
    calc Real.exp (1 / 2) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 2 := Real.exp_log two_pos
  calc Real.exp ((m : ℝ) / 2) = Real.exp (1 / 2) ^ m := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 ^ m := pow_le_pow_left₀ (Real.exp_pos _).le h m

private theorem exp_le_lem_72 (m : ℕ) : (2 : ℝ) ^ m ≤ Real.exp m := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  calc (2 : ℝ) ^ m ≤ Real.exp 1 ^ m := pow_le_pow_left₀ two_pos.le h m
    _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]

private theorem exp_le_lem_271 (m b : ℕ) (hb : b ≤ m) :
    6 * (b : ℝ) ≤ Real.exp (((logSqrtDef_11 m : ℕ) - 1 : ℝ) ^ 2 / 4) := by
  set s := Nat.sqrt (Nat.log 2 (6 * m) + 1)
  have hs : Nat.log 2 (6 * m) + 1 < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  have aux_sym_10106 : 6 * m < 2 ^ (Nat.log 2 (6 * m) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have aux_sym_5406 : 6 * b ≤ 2 ^ ((s + 1) ^ 2) :=
    (Nat.mul_le_mul_left 6 hb).trans (aux_sym_10106.le.trans (Nat.pow_le_pow_right two_pos hs.le))
  have heq : (((logSqrtDef_11 m : ℕ) - 1 : ℝ) ^ 2 / 4) = (((s + 1) ^ 2 : ℕ) : ℝ) := by
    simp only [logSqrtDef_11]
    push_cast
    ring
  rw [heq]
  calc 6 * (b : ℝ) ≤ ((2 ^ ((s + 1) ^ 2) : ℕ) : ℝ) := by exact_mod_cast aux_sym_5406
    _ ≤ _ := by
      have h := exp_le_lem_72 ((s + 1) ^ 2)
      push_cast at h ⊢
      exact h

theorem aux_lem_5276 : expCardDef := by
  intro ι _ dep n c E a b F aux_sym_8036 h_step_32633 hc hE ha hb hF
  obtain ⟨l₀⟩ := aux_sym_8036
  set A := logSqrtDef_11 (c * n)
  set B := Fintype.card (aux_sym_384 dep) with h_step_18648
  set L := Nat.log 2 n
  have hn : 1 ≤ n := lt_of_lt_of_le (h_step_32633 l₀).1 (h_step_32633 l₀).2
  have hc₁ : 1 ≤ c := lt_of_lt_of_le (Fintype.card_pos_iff.mpr ⟨l₀⟩) hc
  have h_step_41395 : B = ∑ l, dep l := card_eq_lem_148 dep
  have aux_sym_7077 : 1 ≤ c * n := Nat.mul_le_mul hc₁ hn
  have hB : B ≤ c * n := by
    rw [h_step_41395]
    calc ∑ l, dep l ≤ ∑ _l : ι, n := Finset.sum_le_sum fun l _ => (h_step_32633 l).2
      _ = Fintype.card ι * n := by simp
      _ ≤ c * n := Nat.mul_le_mul_right _ hc
  have hB₁ : 1 ≤ B := by
    rw [h_step_41395]
    exact lt_of_lt_of_le (h_step_32633 l₀).1
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀))
  have hA : 3 ≤ A := Nat.le_add_left 3 _
  subst ha hb hF
  refine ⟨by exact_mod_cast hA, exp_le_lem_271 _ _ hB, ?_, ?_⟩
  · set X := c * (L + 2) * n ^ 2 * A ^ 2
    set Q := 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4
    have h_step_7463 : logDef_136 c n E = 4 * 2 ^ X * Q ^ (c * n) := rfl
    have hQ : 0 < Q := by
      simp only [Q]
      apply Nat.pos_of_ne_zero
      simp
      omega
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    have h_step_35682 : (0 : ℝ) < B := by exact_mod_cast hB₁
    have h_step_51935 : (0 : ℝ) < A := by exact_mod_cast (by omega : 0 < A)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hEpos : (0 : ℝ) < E := by exact_mod_cast (by omega : 0 < E)
    have hB0 := h_step_35682.ne'
    have h_step_37854 := h_step_51935.ne'
    have aux_sym_1930 := hnpos.ne'
    have h_step_4308 := hEpos.ne'
    set K : ℝ := ((1 / (E : ℝ) / (2 * (B : ℝ))) ^ 2 / ((n : ℝ) * (A : ℝ))) ^ 2 with h_step_23840
    have hK : ∀ j : ℕ, j + 1 ≤ n → 1 / (Q : ℝ) ≤ K / (8 * ((j : ℝ) + 1)) := by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have h_step_49886 : (B : ℝ) ≤ c * n := by exact_mod_cast hB
      have hD : K / (8 * ((j : ℝ) + 1)) =
          1 / (128 * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)) := by
        rw [h_step_23840]
        field_simp
        ring
      rw [hD]
      apply one_div_le_one_div_of_le
      · have : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos h_step_35682 4))
          (pow_pos hEpos 4)) (pow_pos hnpos 2)) (pow_pos h_step_51935 2)) this
      calc (128 : ℝ) * (B : ℝ) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * ((j : ℝ) + 1)
          ≤ 128 * ((c : ℝ) * n) ^ 4 * (E : ℝ) ^ 4 * (n : ℝ) ^ 2 * (A : ℝ) ^ 2 * n := by gcongr
        _ = (Q : ℝ) := by simp only [Q]; push_cast; ring
    have aux_sym_8200 : (1 / (Q : ℝ)) ^ (c * n) ≤ ∏ β : aux_sym_384 dep, K / (8 * ((β.1.2 : ℝ) + 1)) := by
      calc (1 / (Q : ℝ)) ^ (c * n) ≤ (1 / (Q : ℝ)) ^ B :=
            pow_le_pow_of_le_one (by positivity) ((div_le_one hQ').mpr (by exact_mod_cast hQ)) hB
        _ = ∏ _β : aux_sym_384 dep, 1 / (Q : ℝ) := by rw [Finset.prod_const, Finset.card_univ]
        _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => by positivity) fun β _ =>
            hK β.1.2 (by have := β.2; have := (h_step_32633 β.1.1).2; omega)
    have hH : ∑ β : aux_sym_384 dep, 1 / ((β.1.2 : ℝ) + 1) ≤ c * (L + 2) := by
      refine (sum_eq_lem_857 dep fun j : ℕ => 1 / ((j : ℝ) + 1)).trans_le ?_
      calc ∑ l, ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) ≤ ∑ _l : ι, ((L : ℝ) + 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            have h1 : ∑ j ∈ Finset.range (dep l), 1 / ((j : ℝ) + 1) = harmonic (dep l) := by
              simp [harmonic]
            rw [h1]
            refine (log_le_lem_735 _).trans ?_
            have h2 : Nat.log 2 (dep l) ≤ L := Nat.log_mono_right (h_step_32633 l).2
            have h3 : (Nat.log 2 (dep l) : ℝ) ≤ L := by exact_mod_cast h2
            linarith
        _ = Fintype.card ι * ((L : ℝ) + 2) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ c * (L + 2) := by
            have : (Fintype.card ι : ℝ) ≤ c := by exact_mod_cast hc
            gcongr
    have hsum : ∑ β : aux_sym_384 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1)) =
        -(((n : ℝ) * A) ^ 2 / 2) * ∑ β : aux_sym_384 dep, 1 / ((β.1.2 : ℝ) + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [← div_div]
      ring
    have aux_sym_4200 : ((2 : ℝ) ^ X)⁻¹ ≤
        Real.exp (∑ β : aux_sym_384 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) := by
      rw [hsum]
      have hX : (X : ℝ) = c * (L + 2) * n ^ 2 * A ^ 2 := by simp only [X]; push_cast; ring
      calc ((2 : ℝ) ^ X)⁻¹ ≤ (Real.exp ((X : ℝ) / 2))⁻¹ := by
            gcongr
            exact exp_le_lem_182 X
        _ = Real.exp (-((X : ℝ) / 2)) := (Real.exp_neg _).symm
        _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          rw [hX]
          have hnA : 0 ≤ ((n : ℝ) * A) ^ 2 / 2 := by positivity
          nlinarith [hH]
    have aux_sym_7610 : expCardProdDef dep n A (1 / E) =
        Real.exp (∑ β : aux_sym_384 dep, -((n : ℝ) * A) ^ 2 / (2 * (β.1.2 + 1))) *
          (∏ β : aux_sym_384 dep, K / (8 * ((β.1.2 : ℝ) + 1))) / 2 := by
      unfold expCardProdDef
      rw [← h_step_18648, ← h_step_23840, Real.exp_sum, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.prod_congr rfl fun β _ => ?_
      ring
    rw [aux_sym_7610, h_step_7463]
    push_cast
    calc (2 : ℝ)
        = 4 * 2 ^ X * (Q : ℝ) ^ (c * n) * (((2 : ℝ) ^ X)⁻¹ * (1 / (Q : ℝ)) ^ (c * n) / 2) := by
          rw [one_div_pow]
          field_simp
          norm_num
      _ ≤ _ := by gcongr
  · have h1 : B ^ 3 ≤ (c * n) ^ 4 :=
      (Nat.pow_le_pow_left hB 3).trans (Nat.pow_le_pow_right aux_sym_7077 (by norm_num))
    have h2 : n ≤ n ^ 3 := Nat.le_self_pow (by norm_num) n
    have h3 : A ≤ A ^ 2 := Nat.le_self_pow (by norm_num) A
    have h4 : E ^ 2 ≤ E ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h5 : 128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4 ≤
        (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := Nat.le_self_pow (by omega) _
    have aux_sym_10106 : 1 ≤ 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) := Nat.one_le_two_pow
    have key : 320 * B ^ 3 * n * A * E ^ 2 ≤ logDef_136 c n E := by
      calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 4 * (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) := by
            calc 320 * B ^ 3 * n * A * E ^ 2 ≤ 512 * (c * n) ^ 4 * n ^ 3 * A ^ 2 * E ^ 4 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                    (Nat.mul_le_mul (by norm_num) h1) h2) h3) h4
              _ = _ := by ring
        _ ≤ 4 * 2 ^ (c * (L + 2) * n ^ 2 * A ^ 2) *
              (128 * n ^ 3 * A ^ 2 * (c * n) ^ 4 * E ^ 4) ^ (c * n) := by
            exact (Nat.mul_le_mul_left 4 (h5.trans (Nat.le_mul_of_pos_left _ aux_sym_10106))).trans_eq
              (mul_assoc _ _ _).symm
    exact_mod_cast key

end aux_sym_5167.AuxNs6095
