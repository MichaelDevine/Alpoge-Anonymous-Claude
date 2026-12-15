module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
import Proofs.ConvexMeasure.ConvexMeasureNs56WindowSumEq2612

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1222
open Closed2 ConvexMeasureNs56

theorem mono_integral_le_lem {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 := fun x y h => by
  by_cases hy : y < 0
  · simp [hy, h.trans_lt hy]
  · simp only [hy, ite_false]
    positivity

theorem integral_le_of_mono_lem_2 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have int : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have convex_measure_eq_lem_2568 : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    Monotone.intervalIntegrable fun _ _ h => mono (sub_le_sub_right h φ)
  have sum := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((int a c).sub convex_measure_eq_lem_2568) fun t _ => inc t
  rw [intervalIntegral.integral_sub (int a c) convex_measure_eq_lem_2568, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm (int _ _) (int _ _) (int _ _),
    intervalIntegral.integral_symm (a - φ) a, intervalIntegral.integral_symm (c - φ) c] at sum
  have top := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hφ) (int _ _) intervalIntegrable_const
    fun t _ => le t
  have IsPrimeCoeffLtPred := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self a hφ) intervalIntegrable_const
    (int _ _) fun t ht => mono ht.1
  rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at top IsPrimeCoeffLtPred
  linarith

theorem integral_le_of_integrable_tendsto_lem_2 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have lim := intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id
  have lim' := (tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ)
  rw [sub_zero] at lim'
  refine sub_le_iff_le_add.2 (le_of_tendsto_of_tendsto lim lim' ((eventually_ge_atTop 0).mono fun c hc => ?_))
  have hc' : -c ≤ 0 := neg_nonpos.2 hc
  have main := integral_le_of_mono_lem_2 mono le hφ.le anti inc (hc'.trans hc)
  rw [← div_le_iff₀' hφ, ← neg_add'] at main
  simp only [id, Function.comp_apply]
  rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (mono_integral_le_lem hm).intervalIntegrable,
    sum_integral_mem_lem_10 hc' hc (mono_integral_le_lem hm), intervalIntegral.integral_div]
  linarith

variable {T : Closed2} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def convexMeasureDef_584 (n : T.Sub ι) (t : ℝ) : ℝ := T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ T.tensorPower (-t) (T.o.pow ι))

private theorem mono_mem_lem_10 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.tensorPower t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (tendsto_mem_lem_8 t (T.matrix_mem_lem_52 ι))

private theorem mono_le_lem_38 (hn : n ∈ T.L ι) : Monotone (convexMeasureDef_584 n) := fun _ _ h =>
  tendsto_mono_exists_lem_4 (mono_mem_lem_10 hn _) (mono_mem_lem_10 hn _) (inf_le_inf_left n (convex_measure_le_lem_3892 (neg_le_neg h) convex_measure_le_lem_3976))

private theorem convex_measure_le_lem_3822 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.tensorPower (-t) S ≤ n) (hφ : 0 ≤ φ) : T.coeffAbsSumDef S φ ≤ convexMeasureDef_584 n t - convexMeasureDef_584 n (t - φ) := by
  have low : T.tensorPower (-(t - φ)) (T.o.pow ι) ≤ T.tensorPower (-t) (T.o.pow ι) := convex_measure_le_lem_3892 (by linarith) convex_measure_le_lem_3976
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (mono_le_lem_38 hn (sub_le_self t hφ))) ?_
  rw [convexMeasureDef_584, convexMeasureDef_584, ← core_arithmetic_eq_lem_16428 (mono_mem_lem_10 hn _) (mono_mem_lem_10 hn _) (inf_le_inf_left n low),
    ← convex_measure_eq_lem_4098 (-t) hS (convex_measure_mem_lem_228 φ), card_le_lem_38, show -t + φ = -(t - φ) by ring]
  refine (T.convex_measure_le_lem_2076 (le_inf le ((submodule_abs_le_lem_32 _ hS convex_measure_le_lem_3976).2 ho)) _).trans_eq (T.matrix_linear_le_lem_34 ?_)
  rw [← inf_assoc, inf_right_comm n _ n, inf_idem]

private theorem tendsto_card_eq_lem_10 (hn : n ∈ T.L ι) :
    Tendsto (fun t => convexMeasureDef_584 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (T.tails n hn) (fun _ => zero_le)
      fun _ => le_add_self)
  simpa only [ENNReal.toReal_zero, neg_zero] using lim.neg.congr fun t => by
    have ht := tendsto_mem_lem_8 t (T.matrix_mem_lem_52 ι)
    rw [Function.comp_apply, ← T.prop_fld_2318, inf_comm, core_arithmetic_eq_lem_16428 ht (mono_mem_lem_10 hn t) inf_le_right,
      ENNReal.toReal_ofReal (sub_nonneg.2 (tendsto_mono_exists_lem_4 ht (mono_mem_lem_10 hn t) inf_le_right)), card_eq_lem_554 t (T.matrix_mem_lem_52 ι),
      ConvexMeasureNs1682.convex_measure_eq_zero_lem_570, convexMeasureDef_584, neg_neg]
    ring

theorem card_integral_le_of_integrable_lem (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.tensorPower (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.coeffAbsSumDef (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.coeffAbsSumDef (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n :=
  integral_le_of_integrable_tendsto_lem_2 (mono_le_lem_38 hn) (fun _ => tendsto_mono_exists_lem_4 hn (mono_mem_lem_10 hn _) inf_le_left) hφ
    (Nat.cast_nonneg _) (tendsto_card_eq_lem_10 hn) (fun x _ h => core_arithmetic_le_lem_2394 (ho x) (anti h) hφ.le)
    (fun b => convex_measure_le_lem_3822 hn (hA b) (ho b) (le b) hφ.le) int

end PlacedTensorLiouville.ConvexMeasureNs1222
