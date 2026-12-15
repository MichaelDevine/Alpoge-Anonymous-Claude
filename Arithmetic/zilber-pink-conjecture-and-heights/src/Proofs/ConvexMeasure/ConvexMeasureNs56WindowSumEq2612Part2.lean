module
public import Proofs.CoreArithmetic.ConvexMeasureNs56CoreArithmeticEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart59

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
  simp [sum_eq_lem_2612, upperBounds_insert, mem_upperBounds]

theorem convex_measure_mem_lem_372 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) {a c d : ℝ} (ha : a ≤ d) (hc : c ≤ d) :
    T.tensorPower (-d) (T.o.pow ι) ∈ upperBounds (sum_eq_lem_2612 A a c) :=
  convex_measure_iff_lem_248.2 ⟨convex_measure_le_lem_3892 (neg_le_neg ha) convex_measure_le_lem_3976, fun b hb =>
    ((submodule_abs_le_lem_32 _ (hA b).1 convex_measure_le_lem_3976).2 (hA b).2.1).trans (convex_measure_le_lem_3892 (neg_le_neg (hb.trans hc)) convex_measure_le_lem_3976)⟩

theorem mono_abs_exists_lem_6 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (a c : ℝ) : ∃ N ∈ T.L ι, IsLUB (sum_eq_lem_2612 A a c) N := by
  refine core_arithmetic_exists_lem_18 (φ := -a) ?_ (Set.mem_insert _ _) (tendsto_mem_lem_8 _ (T.matrix_mem_lem_52 ι))
    (convex_measure_mem_lem_372 hA (le_max_left a c) (le_max_right a c))
  rintro _ (rfl | ⟨b, -, rfl⟩)
  exacts [convex_measure_mem_lem_228 _, T.submodule_lt_lem_10 _ _ (hA b).1]

section Window
variable {a : ℝ} {N : ℝ → T.Sub ι}

theorem mono_le_lem (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) : Monotone N := fun _ _ h =>
  (hN _).mono (hN _) (Set.insert_subset_insert (Set.image_mono (Set.Iic_subset_Iic.2 h)))

theorem convex_measure_le_lem_2532 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {x y : ℝ} (hx : a ≤ x)
    (h : x ≤ y) : ENNReal.ofReal ((y - x) * T.artinGaloisDef_56 (A y)) ≤ T.rel (N y) (N x) := by
  have e : T.tensorPower (-x) (T.o.pow ι) = T.tensorPower (-y) (T.tensorPower (y - x) (T.o.pow ι)) := by rw [card_le_lem_38]; ring_nf
  calc ENNReal.ofReal ((y - x) * T.artinGaloisDef_56 (A y)) = T.rel (T.tensorPower (-y) (A y)) (T.tensorPower (-x) (T.o.pow ι)) := by
        rw [e, convex_measure_eq_lem_4098 _ (hA y).1 (convex_measure_mem_lem_228 _), convex_measure_eq_lem_1364 (hA y) (sub_nonneg.2 h),
          convex_measure_eq_lem_3168 (hA y) (sub_nonneg.2 h)]
    _ ≤ T.rel (N y) (N x) := (T.convex_measure_le_lem_2076 ((hN y).1 (Set.mem_insert_of_mem _ ⟨y, le_rfl, rfl⟩)) _).trans
        (T.convex_measure_le_lem_3936 _ ((hN x).2 (convex_measure_mem_lem_372 hA hx le_rfl)))

theorem convex_measure_le_lem_410 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {x y : ℝ}
    (h : x ≤ y) : T.rel (N y) (N x) ≤ ENNReal.ofReal ((y - x) * T.artinGaloisDef_56 (A x)) := by
  have term : ∀ b ≤ x, T.tensorPower (-b) (A b) ≤ N x := fun b hb => (hN x).1 (Set.mem_insert_of_mem _ ⟨b, hb, rfl⟩)
  have up : N y ≤ N x ⊔ T.tensorPower (-y) (A x) := (hN y).2 <| convex_measure_iff_lem_248.2
    ⟨((hN x).1 (Set.mem_insert _ _)).trans le_sup_left, fun b hb => (le_or_gt b x).elim
      (fun hbx => (term b hbx).trans le_sup_left) fun hxb => le_sup_of_le_right <|
        ((submodule_abs_le_lem_32 _ (hA b).1 (hA x).1).2 (anti hxb.le)).trans (convex_measure_le_lem_3892 (neg_le_neg hb) (hA x).1)⟩
  have e : T.tensorPower (-x) (A x) = T.tensorPower (-y) (T.tensorPower (y - x) (A x)) := by rw [← core_arithmetic_eq_lem_15122 _ _ (hA x).1]; ring_nf
  calc T.rel (N y) (N x) ≤ T.rel (N x ⊔ T.tensorPower (-y) (A x)) (N x) := T.convex_measure_le_lem_2076 up _
    _ = T.rel (T.tensorPower (-y) (A x)) (N x) := T.core_arithmetic_eq_lem_5254 _ _
    _ ≤ T.rel (T.tensorPower (-y) (A x)) (T.tensorPower (-x) (A x)) := T.convex_measure_le_lem_3936 _ (term x le_rfl)
    _ = _ := by rw [e, convex_measure_eq_lem_4098 _ (hA x).1 (T.submodule_lt_lem_10 _ _ (hA x).1), convex_measure_eq_lem_3168 (hA x) (sub_nonneg.2 h)]

theorem card_integral_le_lem_10 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) : Antitone fun b => T.artinGaloisDef_56 (A b) := fun b _ h =>
  ENNReal.toReal_mono (core_arithmetic_ne_lem_116 (hA b).2.1 zero_le_one) (T.convex_measure_le_lem_2076 (anti h) _)

theorem card_integral_eq_lem (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A) (hL : ∀ c, N c ∈ T.L ι)
    (hN : ∀ c, IsLUB (sum_eq_lem_2612 A a c) (N c)) {c : ℝ} (hc : a ≤ c) :
    T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (N c) = a * Fintype.card ι + ∫ b in a..c, T.artinGaloisDef_56 (A b) := by
  have h_step_hyp_62530 : N a = T.tensorPower (-a) (T.o.pow ι) :=
    (hN a).unique (IsGreatest.isLUB ⟨Set.mem_insert _ _, convex_measure_mem_lem_372 hA le_rfl le_rfl⟩)
  have key : T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (N c) - T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 (N a) = _ :=
    integral_eq_lem_318 (card_integral_le_lem_10 hA anti) hc fun x y hx h => by
      have l₁ := convex_measure_le_lem_2532 hA hN hx h
      have l₂ := convex_measure_le_lem_410 hA anti hN h
      rw [core_arithmetic_eq_lem_16428 (hL y) (hL x) (mono_le_lem hN h)] at l₁ l₂
      exact ⟨(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (tendsto_mono_exists_lem_4 (hL y) (hL x) (mono_le_lem hN h)))).1 l₁,
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sub_nonneg.2 h) ENNReal.toReal_nonneg)).1 l₂⟩
  rw [h_step_hyp_62530, card_eq_lem_554 _ (T.matrix_mem_lem_52 ι), ConvexMeasureNs1682.convex_measure_eq_zero_lem_570] at key
  linarith
end Window

theorem sum_integral_mem_lem_10 {a c m : ℝ} (ha : a ≤ 0) (hc : 0 ≤ c) (anti : Antitone fun b : ℝ => if b < 0 then m else 0) :
    ∫ b in a..c, (if b < 0 then m else 0) = -a * m := by
  have h₁ : ∫ b in (0 : ℝ)..c, (if b < 0 then m else 0) = ∫ b in (0 : ℝ)..c, 0 :=
    intervalIntegral.integral_congr fun x hx => by simp [(Set.uIcc_of_le hc ▸ hx).1]
  rw [← intervalIntegral.integral_add_adjacent_intervals anti.intervalIntegrable anti.intervalIntegrable, h₁,
    intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun (g := fun _ => m) measurableSet_Ioo fun x hx => by simp [hx.2]]
  simp [ha]

theorem card_integral_exists_of_integrable_lem_2 (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) {a : ℝ} (ha : a ≤ 0) :
    ∃ M ∈ T.L ι, IsLUB (insert (T.tensorPower (-a) (T.o.pow ι)) (Set.range fun b => T.tensorPower (-b) (A b))) M ∧
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 M = ∫ b in Set.Ioi a, (T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose N hL hN using mono_abs_exists_lem_6 hA a
  have step : Antitone fun b : ℝ => if b < 0 then (Fintype.card ι : ℝ) else 0 := fun b b' h => by
    dsimp only; split_ifs <;> first | exact le_rfl | positivity | linarith
  obtain ⟨M, hM, lub, convex_measure_eq_lem_7024⟩ := core_arithmetic_exists_of_tendsto_mono_lem (fun n : ℕ => hL n) (fun _ _ h => mono_le_lem hN (Nat.cast_le.2 h))
    ((intervalIntegral_tendsto_integral_Ioi a int.integrableOn tendsto_natCast_atTop_atTop).congr fun n => by
      rw [intervalIntegral.integral_sub (card_integral_le_lem_10 hA anti).intervalIntegrable step.intervalIntegrable,
        sum_integral_mem_lem_10 ha n.cast_nonneg step, card_integral_eq_lem hA anti hL hN (ha.trans n.cast_nonneg)]
      ring)
  have ub : upperBounds (Set.range fun n : ℕ => N n) =
      upperBounds (insert (T.tensorPower (-a) (T.o.pow ι)) (Set.range fun b => T.tensorPower (-b) (A b))) := by
    ext U; refine ⟨fun hU => ?_, fun hU => ?_⟩
    · rintro _ (rfl | ⟨b, rfl⟩)
      exacts [((hN 0).1 (Set.mem_insert _ _)).trans (by simpa using hU (Set.mem_range_self 0)),
        ((hN _).1 (Set.mem_insert_of_mem _ ⟨b, Nat.le_ceil b, rfl⟩)).trans (hU (Set.mem_range_self _))]
    · rintro _ ⟨n, rfl⟩
      exact (hN n).2 fun x hx => hU (Set.insert_subset_insert (Set.image_subset_range _ _) hx)
  exact ⟨M, hM, by unfold IsLUB; rw [← ub]; exact lub, convex_measure_eq_lem_7024⟩

theorem card_integral_exists_of_integrable_lem (hA : ∀ b, T.ConvexMeasureNs26 (A b)) (anti : Antitone A)
    (int : Integrable fun b => T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) :
    ∃ n ∈ T.L ι, T.ConvexMeasureNs488 (Set.range fun b => T.tensorPower (-b) (A b)) n ∧
      T.toConvexMeasureNs1682.convex_measure_eq_lem_7024 n = ∫ b, (T.artinGaloisDef_56 (A b) - if b < 0 then (Fintype.card ι : ℝ) else 0) := by
  choose M hM lub convex_measure_eq_lem_7024 using fun k : ℕ => card_integral_exists_of_integrable_lem_2 hA anti int (neg_nonpos.2 k.cast_nonneg)
  have h_step_hyp_40740 : Antitone M := fun k k' h => (lub k').2 <| by
    rintro _ (rfl | hx)
    exacts [(convex_measure_le_lem_3892 (by simpa using h) convex_measure_le_lem_3976).trans ((lub k).1 (Set.mem_insert _ _)),
      (lub k).1 (Set.mem_insert_of_mem _ hx)]
  have U : (⋃ k : ℕ, Set.Ioi (-(k : ℝ))) = Set.univ :=
    Set.iUnion_eq_univ_iff.2 fun x => (exists_nat_gt (-x)).imp fun n hn => by simp; linarith
  have lim := tendsto_setIntegral_of_monotone (s := fun k : ℕ => Set.Ioi (-(k : ℝ))) (fun _ => measurableSet_Ioi)
    (fun _ _ h => Set.Ioi_subset_Ioi (by simpa using h)) int.integrableOn
  rw [U, setIntegral_univ] at lim
  obtain ⟨n, hn, cont_mem_lem_26, h_step_hyp_44474⟩ := core_arithmetic_exists_of_tendsto_lem hM h_step_hyp_40740 (lim.congr fun k => (convex_measure_eq_lem_7024 k).symm)
  refine ⟨n, hn, ⟨T.prop_fld_1106 ι hn, ?_, fun B hB ub => convex_measure_le_lem_3230 (T.prop_fld_1106 ι hn) hB fun k => ?_⟩, h_step_hyp_44474⟩
  · rintro _ ⟨b, rfl⟩
    exact cont_mem_lem_26.2 (by rintro _ ⟨k, rfl⟩; exact (lub k).1 (Set.mem_insert_of_mem _ ⟨b, rfl⟩))
  refine (cont_mem_lem_26.1 ⟨k, rfl⟩).trans ((lub k).2 ?_)
  rintro _ (rfl | hx)
  exacts [by rw [neg_neg]; exact le_sup_right, (ub _ hx).trans le_sup_left]

end PlacedTensorLiouville.ConvexMeasureNs56
