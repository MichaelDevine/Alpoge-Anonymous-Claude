module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart36
import Proofs.ConvexMeasure.ConvexMeasureNs56WindowSumEq2612Part2

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs1222
open Closed2 ConvexMeasureNs56

theorem mono_integral_le_lem {m : ℝ} (hm : 0 ≤ m) : Antitone fun b : ℝ => if b < 0 then m else 0 :=
  fun _ _ _ => by dsimp only; split_ifs <;> linarith

theorem integral_le_of_mono_lem_2 {V l : ℝ → ℝ} {B φ : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B) (hφ : 0 ≤ φ)
    (anti : Antitone l) (inc : ∀ t, l t ≤ V t - V (t - φ)) {a c : ℝ} (h : a ≤ c) :
    ∫ t in a..c, l t ≤ φ * (B - V (a - φ)) := by
  have hV : ∀ x y, IntervalIntegrable V volume x y := fun _ _ => mono.intervalIntegrable
  have hV' : IntervalIntegrable (fun t => V (t - φ)) volume a c :=
    (mono.comp fun _ _ h => sub_le_sub_right h φ).intervalIntegrable
  have h₁ := intervalIntegral.integral_mono_on h anti.intervalIntegrable ((hV a c).sub hV') fun t _ => inc t
  rw [intervalIntegral.integral_sub (hV a c) hV', intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_interval_sub_interval_comm' (hV _ _) (hV _ _) (hV _ _)] at h₁
  have up := intervalIntegral.integral_mono_on (by linarith : c - φ ≤ c) (hV _ _) intervalIntegrable_const
    fun t _ => le t
  have low := intervalIntegral.integral_mono_on (by linarith : a - φ ≤ a) intervalIntegrable_const (hV _ _)
    fun _ ht => mono ht.1
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at up low
  nlinarith

theorem integral_le_of_integrable_tendsto_lem_2 {V l : ℝ → ℝ} {B φ m : ℝ} (mono : Monotone V) (le : ∀ t, V t ≤ B)
    (hφ : 0 < φ) (hm : 0 ≤ m) (tail : Tendsto (fun t => V (-t) + t * m) atTop (𝓝 0)) (anti : Antitone l)
    (inc : ∀ t, l t ≤ V t - V (t - φ)) (int : Integrable fun t => l t / φ - if t < 0 then m else 0) :
    (∫ t, (l t / φ - if t < 0 then m else 0)) - m * φ ≤ B := by
  have key : ∀ s, 0 ≤ s → ∫ t in (-s)..s, (l t / φ - if t < 0 then m else 0) ≤
      B + m * φ - (V (-(s + φ)) + (s + φ) * m) := fun s hs => by
    rw [intervalIntegral.integral_sub (anti.intervalIntegrable.div_const φ) (mono_integral_le_lem hm).intervalIntegrable,
      intervalIntegral.integral_div, sum_integral_mem_lem_10 (by linarith) hs (mono_integral_le_lem hm)]
    have h := integral_le_of_mono_lem_2 mono le hφ.le anti inc (by linarith : -s ≤ s)
    rw [show -s - φ = -(s + φ) by ring] at h
    linarith [(div_le_iff₀ hφ).2 (by linarith : ∫ t in (-s)..s, l t ≤ (B - V (-(s + φ))) * φ)]
  have := le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral int tendsto_neg_atTop_atBot tendsto_id)
    ((tail.comp (tendsto_atTop_add_const_right _ φ tendsto_id)).const_sub (B + m * φ))
    ((eventually_ge_atTop 0).mono key)
  linarith

variable {T : Closed2} {ι : Type} [Fintype ι] {n S : T.Sub ι}

private def convexMeasureDef_584 (n : T.Sub ι) (t : ℝ) : ℝ := T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (n ⊓ T.tensorPower (-t) (T.o.pow ι))

private theorem mono_mem_lem_10 (hn : n ∈ T.L ι) (t : ℝ) : n ⊓ T.tensorPower t (T.o.pow ι) ∈ T.L ι :=
  (T.L ι).inf_mem hn (tendsto_mem_lem_8 t (T.matrix_mem_lem_52 ι))

private theorem mono_le_lem_38 (hn : n ∈ T.L ι) : Monotone (convexMeasureDef_584 n) := fun _ _ h =>
  tendsto_mono_exists_lem_4 (mono_mem_lem_10 hn _) (mono_mem_lem_10 hn _) (inf_le_inf_left n (convex_measure_le_lem_3892 (neg_le_neg h) convex_measure_le_lem_3976))

private theorem convex_measure_le_lem_3822 (hn : n ∈ T.L ι) (hS : S ∈ T.C ι) (ho : S ≤ T.o.pow ι) {t φ : ℝ}
    (le : T.tensorPower (-t) S ≤ n) (hφ : 0 ≤ φ) : T.coeffAbsSumDef S φ ≤ convexMeasureDef_584 n t - convexMeasureDef_584 n (t - φ) := by
  have sub : T.tensorPower (-(t - φ)) (T.o.pow ι) ≤ T.tensorPower (-t) (T.o.pow ι) := convex_measure_le_lem_3892 (by linarith) convex_measure_le_lem_3976
  refine ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 (mono_le_lem_38 hn (by linarith))) ?_
  rw [convexMeasureDef_584, convexMeasureDef_584, ← core_arithmetic_eq_lem_16428 (mono_mem_lem_10 hn _) (mono_mem_lem_10 hn _) (inf_le_inf_left n sub)]
  calc T.rel S (T.tensorPower φ (T.o.pow ι)) = T.rel (T.tensorPower (-t) S) (T.tensorPower (-(t - φ)) (T.o.pow ι)) := by
        rw [← convex_measure_eq_lem_4098 (-t) hS (convex_measure_mem_lem_228 φ), card_le_lem_38, show -t + φ = -(t - φ) by ring]
    _ ≤ T.rel (n ⊓ T.tensorPower (-t) (T.o.pow ι)) (T.tensorPower (-(t - φ)) (T.o.pow ι)) :=
        T.toCoreArithmeticNs3730.convex_measure_le_lem_2076 (le_inf le ((submodule_abs_le_lem_32 (-t) hS convex_measure_le_lem_3976).2 ho)) _
    _ = _ := T.toCoreArithmeticNs3730.matrix_linear_le_lem_34 (by rw [inf_eq_right.2 (inf_le_inf_left n sub), inf_assoc, inf_eq_right.2 sub])

private theorem tendsto_card_eq_lem_10 (hn : n ∈ T.L ι) :
    Tendsto (fun t => convexMeasureDef_584 n (-t) + t * Fintype.card ι) atTop (𝓝 0) := by
  have key : ∀ t : ℝ, convexMeasureDef_584 n (-t) + t * Fintype.card ι = -(T.rel (T.tensorPower t (T.o.pow ι)) n).toReal := fun t => by
    have hW := tendsto_mem_lem_8 t (T.matrix_mem_lem_52 ι)
    have e' : T.rel (T.tensorPower t (T.o.pow ι)) n = T.rel (T.tensorPower t (T.o.pow ι)) (n ⊓ T.tensorPower t (T.o.pow ι)) := by
      rw [← T.toCoreArithmeticNs3730.prop_fld_2318 _ n, inf_comm]
    rw [convexMeasureDef_584, neg_neg, e', core_arithmetic_eq_lem_16428 hW (mono_mem_lem_10 hn t) inf_le_right, ENNReal.toReal_ofReal (sub_nonneg.2 (tendsto_mono_exists_lem_4 hW (mono_mem_lem_10 hn t) inf_le_right)),
      card_eq_lem_554 t (T.matrix_mem_lem_52 ι), T.toConvexMeasureNs1682.convex_measure_eq_zero_lem_570 ι]
    ring
  simpa [key] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_nhds_bot_mono' (T.tails n hn) fun _ => le_add_self)).neg

theorem card_integral_le_of_integrable_lem (hn : n ∈ T.L ι) {A : ℝ → T.Sub ι} (hA : ∀ b, A b ∈ T.C ι)
    (ho : ∀ b, A b ≤ T.o.pow ι) (anti : Antitone A) (le : ∀ b, T.tensorPower (-b) (A b) ≤ n) {φ : ℝ} (hφ : 0 < φ)
    (int : Integrable fun b => T.coeffAbsSumDef (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    (∫ b, (T.coeffAbsSumDef (A b) φ / φ - if b < 0 then (Fintype.card ι : ℝ) else 0)) - Fintype.card ι * φ ≤
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n :=
  integral_le_of_integrable_tendsto_lem_2 (V := convexMeasureDef_584 n) (mono_le_lem_38 hn)
    (fun _ => tendsto_mono_exists_lem_4 hn (mono_mem_lem_10 hn _) inf_le_left) hφ (Nat.cast_nonneg _) (tendsto_card_eq_lem_10 hn)
    (fun _ _ h => core_arithmetic_le_lem_2394 (ho _) (anti h) hφ.le) (fun t => convex_measure_le_lem_3822 hn (hA t) (ho t) (le t) hφ.le) int

end PlacedTensorLiouville.ConvexMeasureNs1222
