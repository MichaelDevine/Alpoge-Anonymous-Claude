import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville

theorem core_arithmetic_lt_lem_412 : IsCoreArithmeticEqPred166 := by
  intro _ A d T K a Q' y e hK hQ hV
  have hq : (1 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.one_lt
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := one_pos.trans hq
  have diff_on_diff_exists_lem_8 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos hq
  have matrix_eq_zero_lem_168 : 0 ≤ K.J := hK.core_arithmetic_le_lem_4924.le
  have hQR : (K.Q : ℝ) ^ 12 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_le_hyp_6572 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 12 := div_le_div_of_nonneg_left matrix_eq_zero_lem_168 (hK.core_arithmetic_le_lem_4584 12) hQR
  have h_lt_hyp_2238 : (0 : ℝ) < (Q' : ℝ) := (hK.core_arithmetic_le_lem_4584 12).trans_le hQR
  have combinatorics_graph_ne_zero_lem_98 : ∀ x : ℤ, |(x : ℝ)| ≤ Real.exp (Arithmetic2.artinGaloisDef x) := by
    intro x
    unfold Arithmetic2.artinGaloisDef
    rw [Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
    exact le_max_right _ _
  have hy : ∀ v l, |(y v l : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l
    have h2 := (hV.adm v l).2
    have h3 : Arithmetic2.artinGaloisDef (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12 := by
      have h4 : Arithmetic2.artinGaloisDef (y v l) - e v l * Real.log ((a.q : ℕ) : ℝ) ≤ K.J / (Q' : ℝ) := by
        rw [le_div_iff₀ h_lt_hyp_2238]
        linarith
      linarith
    calc |(y v l : ℝ)| ≤ Real.exp (Arithmetic2.artinGaloisDef (y v l)) := combinatorics_graph_ne_zero_lem_98 _
      _ ≤ Real.exp (e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / (K.Q : ℝ) ^ 12) := Real.exp_le_exp.2 h3
      _ = ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log polynomial_rings_eq_lem_1442]
  have he : ∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.IsMatrixLinearLePred76 l).1
    have hk : 0 ≤ (1 : ℝ) / (T.k : ℝ) := by positivity
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.CombinatoricsGraphNs978 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diff_on_diff_exists_lem_8
  refine ⟨he, fun v l => ?_, ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  ·
    show |((coreArithmeticDef_472 (a.q : ℕ) a.CombinatoricsGraphNs978 y e v l : ℤ) : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12)
    simp only [coreArithmeticDef_472]
    push_cast
    calc |(y v l : ℝ) * ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l)|
        = |(y v l : ℝ)| * ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) := by
          rw [abs_mul, abs_of_nonneg (pow_nonneg polynomial_rings_eq_lem_1442.le _)]
      _ ≤ (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) * ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) :=
          mul_le_mul_of_nonneg_right (hy v l) (pow_nonneg polynomial_rings_eq_lem_1442.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [mul_right_comm, pow_mul_pow_sub _ (he v l)]
  ·
    funext l
    simp [coreArithmeticDef_472, hV.zero]
  ·
    have hs : e v = 0 := hV.small v core_arithmetic_eq_lem_15176
    refine ⟨y v, fun l => ?_, ?_⟩
    · simpa [hs] using hy v l
    · funext l
      simp [coreArithmeticDef_472, hs]

end Arithmetic2.E.CoreArithmeticNs3364
