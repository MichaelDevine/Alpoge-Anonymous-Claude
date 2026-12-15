module

public import Proofs.CoreArithmetic.ConvexMeasureNs56CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart28

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs56
open Closed2
variable {T : Closed2} {ι : Type} [Fintype ι] {A : ℝ → T.Sub ι}

def sum_eq_lem_2612 (A : ℝ → T.Sub ι) (a c : ℝ) : Set (T.Sub ι) :=
  insert (T.tensorPower (-a) (T.o.pow ι)) ((fun b => T.tensorPower (-b) (A b)) '' Set.Iic c)

theorem convex_measure_iff_lem_248 {a c : ℝ} {U : T.Sub ι} :
    U ∈ upperBounds (sum_eq_lem_2612 A a c) ↔ T.tensorPower (-a) (T.o.pow ι) ≤ U ∧ ∀ b ≤ c, T.tensorPower (-b) (A b) ≤ U := by
  simp only [sum_eq_lem_2612, mem_upperBounds, Set.forall_mem_insert, Set.forall_mem_image, Set.mem_Iic]

theorem convex_measure_mem_lem_372 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.tensorPower (-d) (T.o.pow ι) ∈ upperBounds (sum_eq_lem_2612 A a c) :=
  convex_measure_iff_lem_248.2 ⟨convex_measure_le_lem_3892 (neg_le_neg ha) convex_measure_le_lem_3976, fun b hb =>
    ((submodule_abs_le_lem_32 _ (hA b).1 convex_measure_le_lem_3976).2 (hA b).2.1).trans (convex_measure_le_lem_3892 (neg_le_neg (hb.trans hc)) convex_measure_le_lem_3976)⟩

theorem mono_abs_exists_lem_6 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (sum_eq_lem_2612 A a c) N := by
  refine core_arithmetic_exists_lem_18 ?_ (Set.mem_insert _ _) (tendsto_mem_lem_8 _ (T.matrix_mem_lem_52 ι))
    (convex_measure_mem_lem_372 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [convex_measure_mem_lem_228 _, T.submodule_lt_lem_10 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem mono_le_lem (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) : Monotone N := fun _ y h =>
  (hN _).mono (hN y) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem convex_measure_le_lem_2532 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.artinGaloisDef_56 (A y)) ≤ T.rel (N y) (N x) := by
  rw [← convex_measure_eq_lem_3168 (hA y) (sub_nonneg.2 h), ← convex_measure_eq_lem_1364 (hA y) (sub_nonneg.2 h),
    ← convex_measure_eq_lem_4098 (-y) (hA y).1 (convex_measure_mem_lem_228 _), card_le_lem_38, show -y + (y - x) = -x by ring]
  exact (T.convex_measure_le_lem_2076 ((convex_measure_iff_lem_248.1 (hN y).1).2 y le_rfl) _).trans
    (T.convex_measure_le_lem_3936 _ ((hN x).2 (convex_measure_mem_lem_372 hA hx le_rfl)))

theorem convex_measure_le_lem_410 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.artinGaloisDef_56 (A x)) := by
  obtain ⟨h₁, h₂⟩ := convex_measure_iff_lem_248.1 (hN x).1
  have le : N y ≤ N x ⊔ T.tensorPower (-y) (A x) := by
    refine (hN y).2 (convex_measure_iff_lem_248.2 ⟨le_sup_of_le_left h₁, fun b hb => ?_⟩)
    rcases le_total b x with hbx | hbx
    · exact le_sup_of_le_left (h₂ b hbx)
    · exact le_sup_of_le_right
        (((submodule_abs_le_lem_32 _ (hA b).1 (hA x).1).2 (anti hbx)).trans (convex_measure_le_lem_3892 (neg_le_neg hb) (hA x).1))
  rw [← convex_measure_eq_lem_3168 (hA x) (sub_nonneg.2 h), ← convex_measure_eq_lem_4098 (-y) (hA x).1 (T.submodule_lt_lem_10 _ _ (hA x).1),
    ← core_arithmetic_eq_lem_15122 _ _ (hA x).1, show -y + (y - x) = -x by ring]
  exact (T.convex_measure_le_lem_2076 le _).trans ((T.core_arithmetic_eq_lem_5254 _ _).trans_le (T.convex_measure_le_lem_3936 _ (h₂ x le_rfl)))

theorem card_integral_le_lem_10 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) : Antitone fun b => T.artinGaloisDef_56 (A b) :=
  fun x _ h => core_arithmetic_le_lem_2394 (hA x).2.1 (anti h) zero_le_one

theorem card_integral_eq_lem (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (N c) = a * Fintype.card ι + ∫ b in a..c, T.artinGaloisDef_56 (A b) := by
  have start : N a = T.tensorPower (-a) (T.o.pow ι) :=
    le_antisymm ((hN a).2 (convex_measure_mem_lem_372 hA le_rfl le_rfl)) ((hN a).1 (Set.mem_insert _ _))
  have main := integral_eq_lem_318 (V := fun c => T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (N c)) (card_integral_le_lem_10 hA anti) hc
    fun x y hx h => by
      have h₁ := convex_measure_le_lem_2532 hA hN hx h
      have h₂ := convex_measure_le_lem_410 hA anti hN h
      rw [core_arithmetic_eq_lem_16428 (hL y) (hL x) (mono_le_lem hN h)] at h₁ h₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (tendsto_mono_exists_lem_4 (hL y) (hL x) (mono_le_lem hN h)))).1 h₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 h₂⟩
  rw [start, card_eq_lem_554 _ (T.matrix_mem_lem_52 ι), ConvexMeasureNs1682.convex_measure_eq_zero_lem_570] at main
  linarith
end Window

theorem sum_integral_mem_lem_10 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in a..0, (if b < 0 then m else 0) = ∫ _ in a..0, m :=
    intervalIntegral.integral_congr_ae ((Measure.ae_ne volume (0 : ℝ)).mono fun b hb hb' => by
      rw [Set.uIoc_of_le ha] at hb'
      exact ite_eq_left (lt_of_le_of_ne hb'.2 hb))
  have h₂ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ _ in (0 : ℝ)..c, (0 : ℝ) :=
    intervalIntegral.integral_congr fun b hb => by
      rw [Set.uIcc_of_le hc] at hb
      exact ite_eq_right hb.1.not_gt
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0) anti.intervalIntegrable anti.intervalIntegrable,
    h₁, h₂]
  simp

theorem card_integral_exists_of_integrable_lem_2 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.tensorPower (-a) (T.o.pow ι)) (Set.range fun b => T.tensorPower (-b) (A b))) M ∧
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 M = ∫ b in Set.Ioi a, (T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using mono_abs_exists_lem_6 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun x y h => by
    by_cases hy : y < 0
    · simp [hy, h.trans_lt hy]
    · simp only [hy, ite_false]
      positivity
  have lim := intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop
  obtain ⟨M, hM, lub, convex_measure_eq_lem_7024⟩ := core_arithmetic_exists_of_tendsto_mono_lem (a := fun j : ℕ => N j) (fun j => hL j)
    ((mono_le_lem hN).comp Nat.mono_cast) (lim.congr fun j => by
      rw [card_integral_eq_lem hA anti hL hN (ha.trans j.cast_nonneg), intervalIntegral.integral_sub
        (card_integral_le_lem_10 hA anti).intervalIntegrable step.intervalIntegrable, sum_integral_mem_lem_10 ha j.cast_nonneg step]
      ring)
  refine ⟨M, hM, ⟨?_, fun U hU => lub.2 (Set.forall_mem_range.2 fun j => (hN j).2
    (upperBounds_mono_set (Set.insert_subset_insert (Set.image_subset_range _ _)) hU))⟩, convex_measure_eq_lem_7024⟩
  rintro _ (rfl | ⟨b, rfl⟩)
  · exact ((hN (0 : ℕ)).1 (Set.mem_insert _ _)).trans (lub.1 ⟨0, rfl⟩)
  · exact ((convex_measure_iff_lem_248.1 (hN ⌈b⌉₊).1).2 b (Nat.le_ceil b)).trans (lub.1 ⟨_, rfl⟩)

theorem card_integral_exists_of_integrable_lem (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) n ∧
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = ∫ b, (T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hL hM convex_measure_eq_lem_7024 using fun k : ℕ => card_integral_exists_of_integrable_lem_2 hA anti int (neg_nonpos.2 k.cast_nonneg)
  simp only [neg_neg] at hM
  have up : ∀ k b, T.tensorPower (-b) (A b) ≤ M k := fun k b => (hM k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  have h_eq_hyp_5032 : Antitone M := fun k k' h => (hM k').2 <| by
    rintro _ (rfl | ⟨b, rfl⟩)
    exacts [(convex_measure_le_lem_3892 (Nat.cast_le.2 h) convex_measure_le_lem_3976).trans ((hM k).1 (Set.mem_insert _ _)), up k b]
  have lim := (aecover_Ioi (μ := volume) (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).integral_tendsto_of_countably_generated int
  obtain ⟨n, hn, cont_mem_lem_26, h_step_hyp_9654⟩ := core_arithmetic_exists_of_tendsto_lem hL h_eq_hyp_5032 (lim.congr fun k => (convex_measure_eq_lem_7024 k).symm)
  refine ⟨n, hn, ⟨T.prop_fld_1106 ι hn, Set.forall_mem_range.2 fun b => cont_mem_lem_26.2 (Set.forall_mem_range.2 fun k => up k b),
    fun B hB le => convex_measure_le_lem_3230 (T.prop_fld_1106 ι hn) hB fun k => (cont_mem_lem_26.1 ⟨k, rfl⟩).trans ((hM k).2 ?_)⟩, h_step_hyp_9654⟩
  rintro _ (rfl | hb)
  exacts [le_sup_right, le_sup_of_le_left (le _ hb)]

end PlacedTensorLiouville.ConvexMeasureNs56
