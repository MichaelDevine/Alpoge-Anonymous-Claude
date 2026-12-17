import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249

theorem aux_lem_15679 : auxDef_886 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have aux_sym_2439 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have aux_sym_5417 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have aux_sym_5952 : 0 ≤ K.J := hK.aux_lt_lem_956.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_step_23533 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left aux_sym_5952 (hK.aux_lt_lem_883 12) hQR
  have h_step_54612 : (0 : ℝ) < (Q' : ℝ) := (hK.aux_lt_lem_883 12).trans_le hQR
  have aux_sym_2101 : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (aux_sym_5167.aux_sym_17 x) := by
    intro x
    unfold aux_sym_5167.aux_sym_17
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : aux_sym_5167.aux_sym_17 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : aux_sym_5167.aux_sym_17 (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ h_step_54612]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (aux_sym_5167.aux_sym_17 (y v l)) := aux_sym_2101 _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log aux_sym_2439]
  have he : ∀ v l, e v l ≤ a.aux_sym_9930 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.aux_sym_4537 l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.aux_sym_9930 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 aux_sym_5417
  refine ⟨he, fun v l => ?_, ?_, fun v aux_sym_6589 => ?_⟩
  ·
    show |((aux_sym_1845 (a.q : ℕ) a.aux_sym_9930 y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [aux_sym_1845]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg aux_sym_2439.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.aux_sym_9930 l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg aux_sym_2439.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.aux_sym_9930 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [aux_sym_1845, hV.zero]
  ·
    have hs : e v = 0 := hV.small v aux_sym_6589
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [aux_sym_1845, hs]

end aux_sym_5167.E.AuxStruct286
