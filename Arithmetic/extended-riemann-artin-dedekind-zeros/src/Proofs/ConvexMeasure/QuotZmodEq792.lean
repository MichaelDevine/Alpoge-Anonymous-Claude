module

public import Proofs.CoreArithmetic.MatrixLinearNs116CoreArithmeticLt
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2

@[expose] public section

noncomputable section
open scoped BigOperators

namespace ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.Quot

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248

namespace CombinatoricsGraphNs26

theorem zmod_eq_lem_792 {P M N : ℕ} [NeZero N] (hP : 0 < P) (hN : N = P * M) {Y q : ℤ} (hY : Y / P = q) :
    ((((Y : ZMod N).val / P : ℕ)) : ZMod M) = (q : ZMod M) := by
  subst hN
  have h_le_hyp_2190 : (P : ℤ) ≠ 0 := by exact_mod_cast hP.ne'
  have core_arithmetic_eq_lem_15176 : (((Y : ZMod (P * M)).val : ℕ) : ℤ) = Y % ((P * M : ℕ) : ℤ) := ZMod.val_intCast Y
  rw [← Int.cast_natCast, Int.natCast_div, core_arithmetic_eq_lem_15176, ← hY, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h1 : Y / (P : ℤ) = Y % ((P * M : ℕ) : ℤ) / P + M * (Y / ((P * M : ℕ) : ℤ)) := by
    have e : Y = Y % ((P * M : ℕ) : ℤ) + (P : ℤ) * (M * (Y / ((P * M : ℕ) : ℤ))) := by
      rw [Int.emod_def]
      push_cast
      ring
    conv_lhs => rw [e]
    exact Int.add_mul_ediv_left _ _ h_le_hyp_2190
  rw [h1]
  exact ⟨Y / ((P * M : ℕ) : ℤ), by ring⟩

theorem zmod_eq_lem_996 {n : ℕ} [NeZero n] {z : ℤ} (h0 : 0 ≤ z) (h1 : z < n) :
    (((z : ZMod n).val : ℕ) : ℤ) = z := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 h1]

theorem sum_exists_lem_184 {ι : Type} (s : Finset ι) (B : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, B i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (B i) := by
  have h : {ω | ∃ i ∈ s, B i ω} = ⋃ i ∈ s, {ω | B i ω} := by
    ext ω
    simp
  unfold card_abs_prod_le_lem
  rw [h]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem convex_measure_le_lem_3630 (j : ℕ) (ω : towerBound) (c : D) : 0 ≤ L.IsAbsEqZeroPred22 j ω c := by
  unfold CoreArithmeticNs2822.IsAbsEqZeroPred22
  split_ifs <;> positivity

theorem combinatorics_graph_eq_lem_1956 (j : ℕ) (hj : j < S.r) (ω : towerBound) (c : D) :
    L.IsAbsEqZeroPred22 (j + 1) ω c = ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by
  rw [CoreArithmeticNs2822.IsAbsEqZeroPred22, dif_neg (Nat.succ_ne_zero j), dif_pos (by omega)]
  rfl

theorem convex_measure_eq_lem_2616 (j : ℕ) (ω : towerBound) (c : D) (h0 : 0 ≤ L.IsAbsEqZeroPred22 (j + 1) ω c + TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c)
    (h1 : L.IsAbsEqZeroPred22 (j + 1) ω c + TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c < S.N (j + 1)) :
    abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (L.X' j ω) c = L.H j ω c := by
  have hP : (0 : ℤ) < S.P := by exact_mod_cast MatrixLinearNs116.core_arithmetic_lt_lem_72 S
  obtain ⟨t, ht⟩ : ∃ t, t = IsCombinatoricsGraphIffPred S.P j (L.IsAbsEqZeroPred22 j ω c) (L.T j ω c) := ⟨_, rfl⟩
  have hdvd : (S.P : ℤ) ∣ L.T j ω c - t := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [ht, Int.sub_emod, MatrixLinearNs116.core_arithmetic_eq_lem_3888, sub_self, Int.zero_emod]
  have hT' : L.T (j + 1) ω c = (L.T j ω c - t) / S.P := by
    rw [ht]
    rfl
  have h_tendsto_hyp_58 : L.T j ω c = t + S.P * L.T (j + 1) ω c := by
    rw [hT', Int.mul_ediv_cancel' hdvd]
    ring
  have hsg : TensorLiouvilleStruct26 (j + 1) = - TensorLiouvilleStruct26 j := by simp [TensorLiouvilleStruct26, pow_succ]
  have hcell : (L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * t) / S.P = L.IsAbsEqZeroPred22 j ω c / S.P := by
    rw [ht]
    exact MatrixLinearNs116.abs_lt_lem_170 S j _ _
  have core_arithmetic_eq_lem_15176 : (((L.X (j + 1) ω c).val : ℕ) : ℤ) = L.IsAbsEqZeroPred22 (j + 1) ω c + TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c :=
    zmod_eq_lem_996 (n := S.N (j + 1)) h0 h1
  have hv' : (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) =
      ((L.IsAbsEqZeroPred22 (j + 1) ω c + TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [← Int.cast_natCast, core_arithmetic_eq_lem_15176]
  have hY : L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * L.T j ω c + (S.P : ℤ) * (L.IsAbsEqZeroPred22 (j + 1) ω c + TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c) =
      L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * t + S.P * L.IsAbsEqZeroPred22 (j + 1) ω c := by
    rw [h_tendsto_hyp_58, hsg]
    ring
  have hX' : L.X' j ω c = ((L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * t + S.P * L.IsAbsEqZeroPred22 (j + 1) ω c : ℤ) : ZMod (S.N j)) := by
    rw [show L.X' j ω c = L.X j ω c + (S.P : ZMod (S.N j)) * (((L.X (j + 1) ω c).val : ℕ) : ZMod (S.N j)) from rfl,
      hv', ← hY]
    show ((L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * L.T j ω c : ℤ) : ZMod (S.N j)) + _ = _
    push_cast
    ring
  have hq : (L.IsAbsEqZeroPred22 j ω c + TensorLiouvilleStruct26 j * t + S.P * L.IsAbsEqZeroPred22 (j + 1) ω c) / S.P = L.IsAbsEqZeroPred22 j ω c / S.P + L.IsAbsEqZeroPred22 (j + 1) ω c := by
    rw [Int.add_mul_ediv_left _ _ hP.ne', hcell]
  show ((((L.X' j ω c).val / S.P : ℕ)) : ZMod (S.IsSubmoduleIffPred60 j)) =
    ((L.IsAbsEqZeroPred22 j ω c / S.P + L.IsAbsEqZeroPred22 (j + 1) ω c : ℤ) : ZMod (S.IsSubmoduleIffPred60 j))
  rw [hX']
  exact zmod_eq_lem_792 (MatrixLinearNs116.core_arithmetic_lt_lem_72 S) (MatrixLinearNs116.core_arithmetic_lt_lem_248 S j) hq

theorem convex_measure_eq_lem_5760 (j : ℕ) (hj : j < S.r) (c : D) : MatrixLinearNs1134 fun ω => L.A ω ⟨j, hj⟩ c := by
  let f : (convexMeasureDef_696 D S.Ω × convexMeasureDef_696 D S.cardSumZmodDef × ((i : Fin S.r) → convexMeasureDef_696 D (S.N (i + 1))) × (Fin S.r → convexMeasureDef_696 D S.IsDetNormEqPred)) →+
      ZMod (S.N (j + 1)) :=
    { toFun := fun x => x.2.2.1 ⟨j, hj⟩ c, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun y =>
    ⟨(0, 0, Pi.single (M := fun i : Fin S.r => convexMeasureDef_696 D (S.N (i + 1))) ⟨j, hj⟩ (Pi.single c y), 0), by simp [f]⟩
  exact MatrixLinearNs1134.comp L.deriv_norm_eventually_lem (convex_measure_prop_of_surj_lem_8 f hf)

theorem convex_measure_le_lem_4040 (j : ℕ) (hj : j < S.r) (c : D) :
    card_abs_prod_le_lem (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) ≤
      2 * (S.Ω : ℝ) / S.N (j + 1) := by
  rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 (convex_measure_eq_lem_5760 L j hj c)
    (fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω)]
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [ZMod.card]
  have hN : (0 : ℝ) < S.N (j + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  rw [div_le_div_iff_of_pos_right hN]
  have hcard : (Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card ≤
      2 * S.Ω := by
    calc _ ≤ (Finset.range S.Ω ∪ Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := by
          apply Finset.card_le_card_of_injOn ZMod.val
          · intro y hy
            have := ZMod.val_lt y
            simp only [Finset.coe_filter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
            simp only [Finset.coe_union, Finset.coe_range, Finset.coe_Ico, Set.mem_union, Set.mem_Iio,
              Set.mem_Ico, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
            omega
          · intro y _ y' _ h
            exact ZMod.val_injective _ h
      _ ≤ (Finset.range S.Ω).card + (Finset.Ico (S.N (j + 1) - S.Ω) (S.N (j + 1))).card := Finset.card_union_le _ _
      _ ≤ 2 * S.Ω := by
          rw [Finset.card_range, Nat.card_Ico]
          omega
  have h_card_le_hyp_260 : ((Finset.univ.filter fun y : ZMod (S.N (j + 1)) => y.val < S.Ω ∨ S.N (j + 1) ≤ y.val + S.Ω).card : ℝ) ≤
      2 * S.Ω := by exact_mod_cast hcard
  convert h_card_le_hyp_260

end CombinatoricsGraphNs26

open CombinatoricsGraphNs26

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D] (L : CoreArithmeticNs2822 S D)

theorem card_ne_lem_8 (j : ℕ) (hj : j < S.r) :
    card_abs_prod_le_lem (fun ω => abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (L.X' j ω) ≠ L.H j ω) ≤
      2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
  have hsub : ∀ ω, abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (L.X' j ω) ≠ L.H j ω → ∃ c ∈ (Finset.univ : Finset D),
      (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω := by
    intro ω coeff_ne_zero_of_val_lem
    by_contra hno
    simp only [Finset.mem_univ, true_and, not_exists, not_or, not_lt, not_le] at hno
    apply coeff_ne_zero_of_val_lem
    funext c
    obtain ⟨hA1, hA2⟩ := hno c
    have h_step_hyp_56554 : (S.Ω : ℤ) ≤ ((L.A ω ⟨j, hj⟩ c).val : ℤ) := by exact_mod_cast hA1
    have h_step_hyp_28804 : ((L.A ω ⟨j, hj⟩ c).val : ℤ) + S.Ω < S.N (j + 1) := by exact_mod_cast hA2
    have hs : |TensorLiouvilleStruct26 (j + 1) * L.T (j + 1) ω c| ≤ S.Ω := by
      rw [abs_mul, show |TensorLiouvilleStruct26 (j + 1)| = 1 by simp [TensorLiouvilleStruct26], one_mul]
      exact MatrixLinearNs116.abs_le_lem_2142 L (j + 1) ω c
    obtain ⟨hs1, det_eq_lem_132⟩ := abs_le.mp hs
    apply convex_measure_eq_lem_2616 L j ω c <;> rw [combinatorics_graph_eq_lem_1956 L j hj ω c] <;> linarith
  calc card_abs_prod_le_lem (fun ω => abelian_heights_ne_zero_lem_374 S.P (S.IsSubmoduleIffPred60 j) (L.X' j ω) ≠ L.H j ω)
      ≤ card_abs_prod_le_lem (fun ω => ∃ c ∈ (Finset.univ : Finset D),
          (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) := ConvexMeasureNs72.convex_measure_iff_lem_124 hsub
    _ ≤ ∑ c : D, card_abs_prod_le_lem (fun ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω) :=
        sum_exists_lem_184 _ (fun c ω => (L.A ω ⟨j, hj⟩ c).val < S.Ω ∨ S.N (j + 1) ≤ (L.A ω ⟨j, hj⟩ c).val + S.Ω)
    _ ≤ ∑ _c : D, 2 * (S.Ω : ℝ) / S.N (j + 1) := Finset.sum_le_sum fun c _ => convex_measure_le_lem_4040 L j hj c
    _ = 2 * (Fintype.card D : ℝ) * S.Ω / S.N (j + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinDedekindLSeries.Local2.CoreArithmeticNs3248.Quot
