module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic986Part2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticNs1902Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2166ArtinGalois40Part2
import Proofs.CoreArithmetic.CoreArithmeticNs2166IntegersPatternPart2
import Proofs.CoreArithmetic.CoreArithmeticNs726AbsEqZeroPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V : Type} {MatrixLinearNs2716 Wo h_step_hyp_9390 h_step_hyp_10630 : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)]
  [∀ v, Fintype (Wo v)] [∀ v, Fintype (h_step_hyp_9390 v)] [∀ v, Fintype (h_step_hyp_10630 v)]

theorem CoreArithmeticNs1902.coreArithmeticDef_1680 {S : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {T : (∀ v, h_step_hyp_9390 v × h_step_hyp_10630 v) → ℚ} {ord : V → ℕ}
    {h h' : ℝ} (hS : CoreArithmeticNs1902 S ord h) (hT : CoreArithmeticNs1902 T ord h') : CoreArithmeticNs1902 (coreArithmeticDef_1680 S T) ord (h + h') :=
  CoreArithmeticNs2166.core_arithmetic_prop_lem_3488 hS hT

theorem CoreArithmeticNs1902.IsProdEqPred10 {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {ord : V → ℕ} {h : ℝ} (hT : CoreArithmeticNs1902 T ord h)
    (n : ℕ) : CoreArithmeticNs1902 (IsProdEqPred10 n T) ord (n * h) :=
  CoreArithmeticNs2166.core_arithmetic_prop_lem_1752 hT n

theorem core_arithmetic_prop_of_exp_inj_lem {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {ord : V → ℕ} (h_step_hyp_30152 : Function.Injective ord)
    (t : V) (ht : ∀ v ≠ t, ord t < ord v) [Subsingleton (MatrixLinearNs2716 t)] (hW : ∀ v ≠ t, Subsingleton (Wo v))
    {h : ℝ} (hh : ∀ a, open Classical in ∑ x with x t = a, |(T x : ℝ)| ≤ Real.exp h) :
    CoreArithmeticNs1902 T ord h :=
  CoreArithmeticNs2166.core_arithmetic_prop_of_exp_inj_lem h_step_hyp_30152 t ht hW hh

variable {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {m R ν : ℕ}
  {u : (V → Fin m) → (Fin ν → (∀ v, MatrixLinearNs2716 v) × Fin R) → Fin ν → ∀ v, Wo v}
  {θ : (V → Fin m) → (Fin ν → (∀ v, MatrixLinearNs2716 v) × Fin R) → ℚ}

theorem core_arithmetic_prop_lem_1840 (hT : Integral T) (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) :
    Integral (((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ) := fun x => by
  rw [CoreArithmeticNs2166.core_arithmetic_eq_lem_22632]
  simpa using CoreArithmeticNs2166.sum_eq_lem_1272 _ hθ (G := fun _ => tensorPower ν T) (N := 1) (e := fun _ => 0)
    (fun _ w => (hT.tensorPower ν w).imp fun n h => by simp [h]) x

theorem log_exp_card_le_lem_22 {ord : V → ℕ} {h : ℝ} (hT : CoreArithmeticNs1902 T ord h) (hR : 0 < R)
    (hθ : ∀ b z, θ b z = 0 ∨ θ b z = 1) (x) :
    |((((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ x : ℚ) : ℝ)| ≤
      Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  rw [CoreArithmeticNs2166.core_arithmetic_eq_lem_18620]
  refine (le_of_eq (by congr!)).trans ((CoreArithmeticNs2166.exp_card_le_of_sum_prod_lem (c := (R : ℝ) ^ ν)
    (CoreArithmeticNs2166.core_arithmetic_prop_lem_1752 hT ν) (by positivity)
    (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) hθ (fun _ => CoreArithmeticNs2166.core_arithmetic_eq_of_sum_lem_6)
    fun s => (fun i => (x s i).1, fun i => (x s i).2)).trans ?_)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by exact_mod_cast hR))
    (Nat.pow_le_pow_left m.le_succ _)) (by positivity)).trans_eq ?_
  rw [← mul_pow, ← Real.exp_log (pow_pos (Nat.cast_pos.2 hR) ν), ← Real.exp_add,
    ← Real.exp_nat_mul, Real.log_pow]
  push_cast
  ring_nf

set_option linter.unusedVariables false in
theorem exp_abs_exists_lem_8 (F : Flat) (y : V → EuclideanPlaneR2) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n)
    {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν : ℕ) u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) →
      ∃ a : (∀ s : WittSubspaceNs64 V m, Fin ν → MatrixLinearNs2716 s.1.2 × Wo s.1.2) → ℚ, Integral a ∧
        (∀ x, |(a x : ℝ)| ≤ Real.exp (H * ν)) ∧
        (∀ x, ∃ n : ℤ, ((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ x - a x =
          N ^ ⌊(1 - κ) * (ν * (m + 1) ^ Fintype.card V)⌋₊ * n) ∧
        (a ≠ 0 → F.val (core_arithmetic_eq_lem_4396 a fun s => IsSumEqPred34 y s.1) ≤
          ν * (m + 1) ^ Fintype.card V * (F.val (core_arithmetic_eq_lem_4396 T y) + Flat.PolynomialRingsNs1990 y * Real.log 4 - κ * η) +
            (Flat.PolynomialRingsNs1990 fun s : WittSubspaceNs64 V m => IsSumEqPred34 y s.1) *
              ((m + 1) ^ Fintype.card V * Real.log (ν + 1))) := by
  classical
  have hE : Integral (T - Y) := fun x => (hN x).imp' (N * ·) fun n h => by simp [h]
  have hg0 := mul_nonneg (F.log_le_lem_16 y) (Real.log_nonneg one_le_two)
  set f := fun x => |(Y x : ℝ)| + |((T - Y) x : ℝ)|
  set D : ℝ := (Fintype.card ((∀ v, MatrixLinearNs2716 v) × Fin R) : ℝ) ^ m ^ Fintype.card V *
    (2 * ∑ x, f x) ^ (m + 1) ^ Fintype.card V
  refine ⟨Real.log (D + 1), fun ν u θ hθ => ⟨CoreArithmeticNs2166.IsSumExistsPred118 Y (T - Y)
    (fun q a v i => ((a i).1 v, u q a i v)) θ (κ * (ν * (m + 1) ^ Fintype.card V)),
    CoreArithmeticNs2166.core_arithmetic_eq_lem_14058 _ hθ hY hE _, fun x => ?_, fun x => ?_, fun ha => ?_⟩⟩
  · refine (CoreArithmeticNs2166.card_abs_le_lem_92 _ hθ (fun x => single_le_sum (f := f)
      (fun _ _ => by positivity) (mem_univ x)) (sum_nonneg fun _ _ => by positivity) _ x).trans ?_
    rw [← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < D + 1), Real.rpow_natCast]
    calc _ = D ^ ν := by simp only [Fintype.card_fun, Fintype.card_fin, D]; push_cast; ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) ν
  · refine (CoreArithmeticNs2166.core_arithmetic_prop_of_card_lem_44 _ hθ hY (E := T - Y) hN ?_ x).imp fun n hn => by
      rw [CoreArithmeticNs2166.core_arithmetic_eq_lem_22632, ← hn, add_sub_cancel]
    linarith [Nat.floor_le (mul_nonneg (sub_nonneg.2 hκ.2)
      (by positivity : (0 : ℝ) ≤ ν * (m + 1) ^ Fintype.card V))]
  · refine (CoreArithmeticNs2166.log_card_le_lem_202 _ F y hη (fun h => (hF h).trans (by linarith))
      (CoreArithmeticNs2166.log_le_lem_948 _ y fun h => (hF h).trans (by linarith)) ha).trans_eq ?_
    simp only [CoreArithmeticNs726.abs_eq_zero_lem_252, ← convex_measure_eq_lem_5086, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction
