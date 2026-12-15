import Proofs.CoreArithmetic.ExplicitBoundsLogStruct44

namespace ExplicitBounds

def IsCoreArithmeticLePred250 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → CoreArithmeticNs3042 Q x w → w ≤ w' →
  CoreArithmeticNs3042 Q x w'

def IsCoreArithmeticLePred380 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [CoreArithmeticNs3042 Q x w]
  [CoreArithmeticNs3042 Q y w'], CoreArithmeticNs3042 Q (x * y) (w + w')

def IsCoreArithmeticLePred22 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [CoreArithmeticNs3042 Q x w]
  [CoreArithmeticNs3042 Q y w'], CoreArithmeticNs3042 Q (x + y) (max w w' + 1)

def IsCoreArithmeticLePred60 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [CoreArithmeticNs3042 Q x w],
  CoreArithmeticNs3042 Q (x ^ k) (k * w)

def IsCoreArithmeticLePred298 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [CoreArithmeticNs3042 Q x w],
  CoreArithmeticNs3042 Q (√x) ((w + 1) / 2)

def IsCoreArithmeticLePred490 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], CoreArithmeticNs3042 Q (k : ℝ) k

def CardSumStruct8 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, CoreArithmeticNs3042 Q (f i) w) → CoreArithmeticNs3042 Q (∑ i ∈ s, f i) (k + w)

theorem core_arithmetic_eq_lem_1742 : IsCoreArithmeticLePred250 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem core_arithmetic_lt_lem_598 : IsCoreArithmeticLePred380 := by
  intro Q x y w w' hQ hx hy
  have h_ne_zero_hyp_604 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h_ne_zero_hyp_604.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg h_ne_zero_hyp_604.le _)

theorem core_arithmetic_le_lem_3284 : IsCoreArithmeticLePred22 := by
  intro Q x y w w' hQ hx hy
  have h_le_hyp_5894 : (2 : ℝ) ≤ Q := hQ.out
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ h_step_hyp_9322 (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ h_step_hyp_9322 (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem core_arithmetic_eq_lem_10042 : IsCoreArithmeticLePred60 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem core_arithmetic_le_lem_2072 : IsCoreArithmeticLePred298 := by
  intro Q x w hQ hx
  have h_step_hyp_9322 : (1 : ℝ) ≤ Q := hQ.out
  have h_ne_zero_hyp_604 : 0 < Q := zero_lt_one.trans_le h_step_hyp_9322
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ h_ne_zero_hyp_604.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ h_step_hyp_9322 (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg h_ne_zero_hyp_604.le m))

theorem core_arithmetic_le_lem_5434 : IsCoreArithmeticLePred490 := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem core_arithmetic_lt_lem_86 : CardSumStruct8 := by
  intro ι Q s f w k hQ hcard hf
  have h_ne_zero_hyp_604 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h_ne_zero_hyp_604.ne', zpow_natCast]

end ExplicitBounds
