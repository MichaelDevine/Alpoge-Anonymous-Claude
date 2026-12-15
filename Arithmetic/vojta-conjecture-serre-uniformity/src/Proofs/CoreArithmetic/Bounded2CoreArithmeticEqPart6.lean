import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace CoreArithmeticNs648

theorem core_arithmetic_eq_lem_10348 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) (k : ℤ) (f : K.C → ℤ) :
    K.val (fun I => k * f I) = (k : A.CoreArithmeticNs16) * K.val f := by
  simp only [CoreArithmeticNs104.val, Int.cast_mul, Finset.mul_sum, mul_assoc]

theorem exp_le_of_log_lem_10 {A : ConvexMeasureReductionNs} {n : ℕ} {K : CoreArithmeticNs104 A n} (hK : K.CoreArithmeticNs1444) {Q' : ℕ} (hQ : K.Q ^ 13 ≤ Q')
    {q x : ℝ} (hq : 0 < q) (e : ℕ) (h : (Q' : ℝ) * (x - e * Real.log q) ≤ K.J) :
    Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_lt_hyp_2238 : (0 : ℝ) < (Q' : ℝ) := (hK.core_arithmetic_le_lem_4584 13).trans_le hQR
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hK.core_arithmetic_le_lem_4924 (hK.core_arithmetic_le_lem_4584 13)).le
  have h1 : x - e * Real.log q ≤ K.J / (K.Q : ℝ) ^ 13 :=
    ((le_div_iff₀' h_lt_hyp_2238).2 h).trans (div_le_div_of_nonneg_left hK.core_arithmetic_le_lem_4924.le (hK.core_arithmetic_le_lem_4584 13) hQR)
  have h2 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hK.core_arithmetic_le_lem_16 hK.core_arithmetic_le_lem_4924.le (by norm_num)
  calc Real.exp (K.J / (K.Q : ℝ) ^ 13 + x) ≤ Real.exp (e * Real.log q + K.J / (K.Q : ℝ) ^ 12) :=
        Real.exp_le_exp.2 (by linarith)
    _ = q ^ e * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
        rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq]

end CoreArithmeticNs648

theorem core_arithmetic_lt_lem_412 : IsCoreArithmeticEqPred166 := by
  classical
  intro A T K a Q' M coreArithmeticDef_680 y e hK hQ h_eq_hyp_3328 hι hV
  have hN := hK.num
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have diff_on_diff_exists_lem_8 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  obtain ⟨m, c', hm0, hm, hc'⟩ :=
    hK.val_fld_6678 (Fin coreArithmeticDef_680.length × T.ι) (fun p => y (coreArithmeticDef_680.get p.1) p.2) (by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
    exact Nat.mul_le_mul h_eq_hyp_3328 hι)
  let d : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ coreArithmeticDef_680 then c' ((List.mem_iff_get.1 h).choose, l) else 0
  have hd : ∀ v ∈ coreArithmeticDef_680, ∀ l, m * y v l = K.val (d v l) ∧ (y v l = 0 → d v l = 0) ∧
      ∀ I, |(d v l I : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 13 + logHeightFinrankDef_2 (y v l)) := by
    intro v core_arithmetic_eq_lem_15176 l
    have hs := (List.mem_iff_get.1 core_arithmetic_eq_lem_15176).choose_spec
    have := hc' ((List.mem_iff_get.1 core_arithmetic_eq_lem_15176).choose, l)
    simp only [hs] at this
    simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte]
    exact this
  have hb : ∀ v l I,
      |(d v l I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v l I
    have hx := CoreArithmeticNs648.exp_le_of_log_lem_10 hN hQ polynomial_rings_eq_lem_1442 (e v l) (hV.adm v l).2
    by_cases core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_680
    · exact ((hd v core_arithmetic_eq_lem_15176 l).2.2 I).trans hx
    · simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte, Pi.zero_apply, Int.cast_zero, abs_zero]
      positivity
  have he : ∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.IsMatrixLinearLePred76 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.core_arithmetic_le_lem_4924.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.CombinatoricsGraphNs978 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diff_on_diff_exists_lem_8
  refine ⟨m, fun v l I => ((a.q : ℕ) : ℤ) ^ (a.CombinatoricsGraphNs978 l - e v l) * d v l I,
    ⟨⟨hm0, hm⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 l => ?_⟩⟩
  ·
    show |(((((a.q : ℕ) : ℤ) ^ (a.CombinatoricsGraphNs978 l - e v l) * d v l I : ℤ)) : ℝ)| ≤
      ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12))
    push_cast
    rw [one_mul, abs_mul, abs_of_nonneg (pow_nonneg polynomial_rings_eq_lem_1442.le _)]
    calc ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) * |(d v l I : ℝ)|
        ≤ ((a.q : ℕ) : ℝ) ^ (a.CombinatoricsGraphNs978 l - e v l) *
            (((a.q : ℕ) : ℝ) ^ e v l * Real.exp (K.J / (K.Q : ℝ) ^ 12)) :=
          mul_le_mul_of_nonneg_left (hb v l I) (pow_nonneg polynomial_rings_eq_lem_1442.le _)
      _ = ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
          rw [← mul_assoc, pow_sub_mul_pow _ (he v l)]
  ·
    have h0 : d v l = 0 := by
      by_cases core_arithmetic_eq_lem_15176 : v ∈ coreArithmeticDef_680
      · exact (hd v core_arithmetic_eq_lem_15176 l).2.1 hy
      · funext I
        simp only [d, core_arithmetic_eq_lem_15176, ↓reduceDIte, Pi.zero_apply]
    funext I
    simp [h0]
  ·
    have hs : e v = 0 := hV.small v core_arithmetic_eq_lem_15176
    refine ⟨d v, fun l I => ?_, ?_⟩
    · simpa [hs] using hb v l I
    · funext l I
      simp [hs, mul_comm]
  ·
    have h1 := (hd v core_arithmetic_eq_lem_15176 l).1
    rw [CoreArithmeticNs648.core_arithmetic_eq_lem_10348, ← h1]
    push_cast
    ring

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
