import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart30
import Proofs.CoreArithmetic.CoreArithmeticNs1444CoreArithmeticLe

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70

namespace CoreArithmeticNs648

theorem exp_abs_le_lem_2 {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (logHeightFinrankDef_2 (c : 𝓞 F)) := by
  unfold logHeightFinrankDef_2
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _

theorem core_arithmetic_ne_lem_58 {A : ConvexMeasureReductionNs} {n : ℕ} (K : CoreArithmeticNs104 A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.CoreArithmeticNs16) := by
  unfold CoreArithmeticNs104.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.prop_fld_1396]

end CoreArithmeticNs648

theorem core_arithmetic_lt_lem_412 : IsCoreArithmeticEqPred166 := by
  classical
  intro h_step_hyp_46990 hH A T K a Q' M coreArithmeticDef_680 y e hK hQ h_step_hyp_58642 _hι hV
  have hN := hK.num
  have hF := h_step_hyp_46990 A.CoreArithmeticNs16 T.n
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have diff_on_diff_exists_lem_8 : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have h_lt_hyp_2238 : (0 : ℝ) < (Q' : ℝ) := (hN.core_arithmetic_le_lem_4584 13).trans_le hQR
  have h_step_hyp_59572 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 :=
    div_le_div_of_nonneg_left hN.core_arithmetic_le_lem_4924.le (hN.core_arithmetic_le_lem_4584 13) hQR
  have h_le_hyp_6432 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.core_arithmetic_le_lem_4924.le h_lt_hyp_2238.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 :=
    hN.core_arithmetic_le_lem_16 hN.core_arithmetic_le_lem_4924.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.core_arithmetic_le_lem_4924 (hN.core_arithmetic_le_lem_4584 13)).le
  have hx0 : 0 ≤ K.x := hN.IsSchemesCurvesNeZeroPred10.2.2.2.2.2
  have hoff : ∀ I, K.IsTensorLiouvilleLtPred I ≤ K.x := fun I => by unfold CoreArithmeticNs104.IsTensorLiouvilleLtPred; split_ifs <;> linarith
  have h_step_hyp_13004 : K.IsTensorLiouvilleLtPred ∅ = 0 := by simp [CoreArithmeticNs104.IsTensorLiouvilleLtPred]
  have h_log_le_hyp_74 : ∀ l, 3 * K.x ≤ a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.IsMatrixLinearLePred76 l).1)
  have h_card_lt_hyp : ∀ l I, K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ)) I =
      K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I := fun l I => by
    unfold CoreArithmeticNs104.exp_eventually_lem_18; simp only [h_log_le_hyp_74 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.CombinatoricsGraphNs978 l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.IsMatrixLinearLePred76 l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.core_arithmetic_le_lem_4924.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.CombinatoricsGraphNs978 l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diff_on_diff_exists_lem_8
  have h_step_hyp_21018 : ∀ v l, logHeightFinrankDef_2 (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' h_lt_hyp_2238).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, logHeightFinrankDef_2 (((a.q : ℕ) : A.CoreArithmeticNs16) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) diff_on_diff_exists_lem_8.le) (by
        rw [Real.exp_nat_mul, Real.exp_log polynomial_rings_eq_lem_1442]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.CoreArithmeticNs16) ^ (a.CombinatoricsGraphNs978 l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l *
        Real.exp (K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : SumStruct134 T.n (((a.q : ℕ) : A.CoreArithmeticNs16) ^ (a.CombinatoricsGraphNs978 l - e v l) * y v l) := by
      have h1 : SumStruct134 T.n (((((a.q : ℕ) : ℤ) ^ (a.CombinatoricsGraphNs978 l - e v l) : ℤ) : A.CoreArithmeticNs16)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : logHeightFinrankDef_2 (((a.q : ℕ) : A.CoreArithmeticNs16) ^ (a.CombinatoricsGraphNs978 l - e v l) * y v l) ≤
        a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.CoreArithmeticNs16) ^ (a.CombinatoricsGraphNs978 l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.CombinatoricsGraphNs978 l - e v l)
      have h3 := h_step_hyp_21018 v l
      have h4 : ((a.CombinatoricsGraphNs978 l - e v l : ℕ) : ℝ) = a.CombinatoricsGraphNs978 l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.CombinatoricsGraphNs978 l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) =
          a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.val_fld_6678 _ _ hfl hz (by linarith [h_log_le_hyp_74 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [h_card_lt_hyp l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I)) :=
          Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.IsTensorLiouvilleLtPred I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log polynomial_rings_eq_lem_1442]
  choose IsSumEqPred54 h_step_hyp_39136 using hw
  choose c0 hc0 using hV.flat.2.2.2
  have h_step_hyp_5112 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := CoreArithmeticNs648.exp_abs_le_lem_2 (F := A.F) (c0 v h l)
    have h2 := h_step_hyp_21018 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (h_step_hyp_59572.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.CombinatoricsGraphNs978 l else 0
    else IsSumEqPred54 v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.core_arithmetic_le_lem_4924.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) *
      (((a.q : ℕ) : ℝ) ^ a.CombinatoricsGraphNs978 l * Real.exp (K.exp_eventually_lem_18 (a.CombinatoricsGraphNs978 l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases core_arithmetic_eq_lem_15176 : v ∈ T.small
    · simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      rw [h_card_lt_hyp l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg polynomial_rings_eq_lem_1442.le _), mul_comm, h_step_hyp_13004, sub_zero]
        exact mul_le_mul_of_nonneg_left (h_step_hyp_5112 v core_arithmetic_eq_lem_15176 l) (pow_nonneg polynomial_rings_eq_lem_1442.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      exact (h_step_hyp_39136 v l).2.2 I
  ·
    by_cases core_arithmetic_eq_lem_15176 : v ∈ T.small
    · have h0 : c0 v core_arithmetic_eq_lem_15176 l = 0 := by
        have h := hc0 v core_arithmetic_eq_lem_15176 l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, core_arithmetic_eq_lem_15176, h0]
    · simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      exact (h_step_hyp_39136 v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v core_arithmetic_eq_lem_15176 l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [h_card_lt_hyp l ∅, h_step_hyp_13004, sub_zero]
      split_ifs with hI
      · exact h_step_hyp_5112 v core_arithmetic_eq_lem_15176 l
      · simp
    · funext l I
      simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases core_arithmetic_eq_lem_15176 : v ∈ T.small
    · simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v core_arithmetic_eq_lem_15176]
      rw [CoreArithmeticNs648.core_arithmetic_ne_lem_58, hc0 v core_arithmetic_eq_lem_15176 l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, core_arithmetic_eq_lem_15176, ↓reduceDIte]
      exact (h_step_hyp_39136 v l).1

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
