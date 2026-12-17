import Proofs.Topology.PrimeFilterLogDefs
import Proofs.General.ExpLogLe12

namespace aux_sym_4781

def auxDef_12177 (M n : ℕ) : ℕ := max (max n 10) M

def auxDef_819 (M n : ℕ) : ℕ := 17 * 1755 ^ n + auxDef_12177 M n + 5

def auxDef_13224 (n : ℕ) : ℕ := 1729 * 2 ^ n

def auxDef_3259 (M n : ℕ) : ℕ :=
  max (auxDef_819 M n * auxDef_13224 n) (10 * ((n + 4) * 10 + 21))

def auxDef_11300 (M n : ℕ) : ℕ :=
  auxDef_3259 M n + 10 * (auxDef_819 M n + 30) +
    auxDef_819 M n * auxDef_13224 n

def auxDef_1741 (M n : ℕ) : ℕ :=
  auxDef_11300 M n ^ 2 + 10 ^ 6 * (auxDef_12177 M n + 1) ^ 3 + auxDef_3259 M n +
    11 * n + 20 + 10 ^ 30

def aux_sym_8742 (M n : ℕ) : ℕ := 3 ^ auxDef_1741 M n

theorem log_le_lem_653 (M n : ℕ) (J : ℝ) (aux_sym_5952 : (aux_sym_8742 M n : ℝ) ≤ J) :
    auxDef_9478 ≤ Real.log J ∧ 10 ^ 6 * ((auxDef_12177 M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (auxDef_819 M n * auxDef_13224 n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      LogStruct7 n (auxDef_819 M n) (auxDef_3259 M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have h_step_3441 : (3 : ℝ) ^ auxDef_1741 M n ≤ J := by
    rw [aux_sym_8742, Nat.cast_pow, Nat.cast_ofNat] at aux_sym_5952
    exact aux_sym_5952
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) h_step_3441
  have hR : (auxDef_1741 M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) h_step_3441
    rw [Real.log_pow] at h
    nlinarith [log_le_lem_682, (auxDef_1741 M n).cast_nonneg (α := ℝ)]
  simp only [auxDef_1741, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (auxDef_3259 M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (auxDef_11300 M n : ℝ) ^ 2 := by positivity
  have hm : (auxDef_12177 M n : ℝ) + 1 ≤ (auxDef_12177 M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(auxDef_12177 M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have aux_sym_5406 : ∀ a ≤ auxDef_11300 M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (exp_le_lem_81 t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : auxDef_11300 M n = auxDef_3259 M n +
      10 * (auxDef_819 M n + 30) + auxDef_819 M n * auxDef_13224 n := rfl
  refine ⟨ht, by linarith, aux_sym_5406 _ (by omega), fun c₀ hc₀ => ?_⟩
  have h_step_27112 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ auxDef_819 M n := by
    have : 10 ≤ auxDef_12177 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold auxDef_819
    omega
  have hM : (M : ℝ) ≤ auxDef_12177 M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, h_step_27112, hb, ⟨by linarith, by linarith, by linarith⟩, aux_sym_5406 _ (by omega),
    aux_sym_5406 _ (by omega)⟩

end aux_sym_4781
