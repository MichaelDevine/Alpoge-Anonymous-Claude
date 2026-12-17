import Proofs.Topology.PrimeFilterLogDefs

namespace aux_sym_4781

def auxDef_7406 : Prop := ∀ (Q x : ℝ) (w w' : ℤ), 1 ≤ Q → AuxNs5186 Q x w → w ≤ w' →
  AuxNs5186 Q x w'

def auxDef_10697 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (1 ≤ Q)] [AuxNs5186 Q x w]
  [AuxNs5186 Q y w'], AuxNs5186 Q (x * y) (w + w')

def auxDef_976 : Prop := ∀ (Q x y : ℝ) (w w' : ℤ) [Fact (2 ≤ Q)] [AuxNs5186 Q x w]
  [AuxNs5186 Q y w'], AuxNs5186 Q (x + y) (max w w' + 1)

def auxDef_2117 : Prop := ∀ (Q x : ℝ) (w : ℤ) (k : ℕ) [Fact (1 ≤ Q)] [AuxNs5186 Q x w],
  AuxNs5186 Q (x ^ k) (k * w)

def auxDef_8413 : Prop := ∀ (Q x : ℝ) (w : ℤ) [Fact (1 ≤ Q)] [AuxNs5186 Q x w],
  AuxNs5186 Q (√x) ((w + 1) / 2)

def auxDef_13744 : Prop := ∀ (Q : ℝ) (k : ℕ) [Fact (2 ≤ Q)], AuxNs5186 Q (k : ℝ) k

def finsetCardSumDef_12 : Prop := ∀ {ι : Type} (Q : ℝ) (s : Finset ι) (f : ι → ℝ) (w : ℤ) (k : ℕ),
  1 ≤ Q → (s.card : ℝ) ≤ Q ^ k → (∀ i ∈ s, AuxNs5186 Q (f i) w) → AuxNs5186 Q (∑ i ∈ s, f i) (k + w)

theorem aux_lem_2406 : auxDef_7406 := fun _ _ _ _ hQ hx hw =>
  ⟨hx.abs_le.trans (zpow_le_zpow_right₀ hQ hw)⟩

theorem aux_lem_22271 : auxDef_10697 := by
  intro Q x y w w' hQ hx hy
  have h_step_17208 : 0 < Q := zero_lt_one.trans_le hQ.out
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ h_step_17208.ne']
  exact mul_le_mul hx.abs_le hy.abs_le (abs_nonneg _) (zpow_nonneg h_step_17208.le _)

theorem aux_lem_15861 : auxDef_976 := by
  intro Q x y w w' hQ hx hy
  have h_step_21208 : (2 : ℝ) ≤ Q := hQ.out
  have h_step_8187 : (1 : ℝ) ≤ Q := by linarith
  have h1 := hx.abs_le.trans (zpow_le_zpow_right₀ h_step_8187 (le_max_left w w'))
  have h2 := hy.abs_le.trans (zpow_le_zpow_right₀ h_step_8187 (le_max_right w w'))
  have h3 : 0 ≤ Q ^ max w w' := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  rw [zpow_add_one₀ (by linarith)]
  nlinarith [abs_add_le x y]

theorem aux_lem_12992 : auxDef_2117 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.abs_le

theorem aux_lem_9903 : auxDef_8413 := by
  intro Q x w hQ hx
  have h_step_8187 : (1 : ℝ) ≤ Q := hQ.out
  have h_step_17208 : 0 < Q := zero_lt_one.trans_le h_step_8187
  set m : ℤ := (w + 1) / 2
  have hx' : x ≤ Q ^ m * Q ^ m := by
    rw [← zpow_add₀ h_step_17208.ne']
    exact (le_abs_self x).trans (hx.abs_le.trans (zpow_le_zpow_right₀ h_step_8187 (by omega)))
  refine ⟨?_⟩
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  exact (Real.sqrt_le_sqrt hx').trans_eq (Real.sqrt_mul_self (zpow_nonneg h_step_17208.le m))

theorem aux_lem_26506 : auxDef_13744 := by
  intro Q k hQ
  refine ⟨?_⟩
  rw [zpow_natCast, Nat.abs_cast]
  calc (k : ℝ) ≤ 2 ^ k := mod_cast Nat.lt_two_pow_self.le
    _ ≤ Q ^ k := by gcongr; exact hQ.out

theorem aux_lem_4106 : finsetCardSumDef_12 := by
  intro ι Q s f w k hQ hcard hf
  have h_step_17208 : 0 < Q := zero_lt_one.trans_le hQ
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ _i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).abs_le
    _ = s.card * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := by gcongr
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ h_step_17208.ne', zpow_natCast]

end aux_sym_4781
