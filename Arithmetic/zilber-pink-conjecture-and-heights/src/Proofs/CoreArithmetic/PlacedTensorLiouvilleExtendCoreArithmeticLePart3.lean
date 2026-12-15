module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticEq

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L L' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L']

theorem core_arithmetic_le_lem_6650 (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by
  linarith [convex_measure_le_lem_906 a b, convex_measure_le_lem_3808 b a]

theorem abs_exists_lem_126 (a b a' b' : L) : rel a b ≤ rel a' b' + convexMeasureDef_34 a a' + convexMeasureDef_34 b b' := by
  linarith [convex_measure_le_lem_2974 a a' b, convex_measure_le_lem_2974 a' b' b, core_arithmetic_le_lem_6650 a a', core_arithmetic_le_lem_6650 b' b,
    convex_measure_le_lem_2826 b' b]

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'})
include short

theorem core_arithmetic_exists_lem_1194 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : convexMeasureDef_34 a' b' ≤ convexMeasureDef_34 a b := by
  linarith [convex_measure_le_lem_906 a b, convex_measure_le_lem_906 a' b', short ha hb, short hb ha]

include dense

theorem tendsto_le_lem_18 (a : L) : ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose b hP hb using fun n : ℕ => dense a _ (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  choose b' hP using hP
  have polynomial_rings_eq_lem_496 : Tendsto (fun n => convexMeasureDef_34 a (b n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => (hb n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := tendsto_eq_lem_416 b' fun ε hε => by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [core_arithmetic_exists_lem_1194 short (hP m) (hP n), convex_measure_eq_zero_lem_780 (b m) a (b n), convex_measure_le_lem_2826 (b m) a, hb m,
      hb n, Nat.one_div_le_one_div (α := ℝ) hm, Nat.one_div_le_one_div (α := ℝ) hn]
  refine ⟨c, fun x x' hx =>
    ge_of_tendsto' (by simpa using (hc.add polynomial_rings_eq_lem_496).add_const (convexMeasureDef_34 a x)) fun n => ?_⟩
  linarith [convex_measure_eq_zero_lem_780 c (b' n) x', convex_measure_le_lem_2826 c (b' n), core_arithmetic_exists_lem_1194 short (hP n) hx,
    convex_measure_eq_zero_lem_780 (b n) a x, convex_measure_le_lem_2826 (b n) a]

theorem core_arithmetic_eq_lem_14648 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose g hg using tendsto_le_lem_18 short dense
  have sum_ne_zero_of_abs_lem : ∀ a {ε : ℝ}, 0 < ε → ∃ x x', P x x' ∧ convexMeasureDef_34 a x < ε ∧ convexMeasureDef_34 (g a) x' < ε := fun a ε hε => by
    obtain ⟨x, ⟨x', hx⟩, h⟩ := dense a ε hε
    exact ⟨x, x', hx, h, (hg a x x' hx).trans_lt h⟩
  have hrel : ∀ a b, rel (g a) (g b) ≤ rel a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, x', hx, h1, h2⟩ := sum_ne_zero_of_abs_lem a (by positivity : 0 < ε / 4)
    obtain ⟨y, y', hy, h3, h4⟩ := sum_ne_zero_of_abs_lem b (by positivity : 0 < ε / 4)
    linarith [abs_exists_lem_126 (g a) (g b) x' y', short hx hy, abs_exists_lem_126 x y a b, convex_measure_le_lem_2826 x a,
      convex_measure_le_lem_2826 y b]
  have zmodDef_48 : ∀ a, val (g a) = val a := fun a => sub_eq_zero.mp <| abs_nonpos_iff.mp <|
    le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨x, x', hx, h1, h2⟩ := sum_ne_zero_of_abs_lem a (by positivity : 0 < ε / 2)
      have e := abs_le_lem_772 (g a) x'
      rw [val_eq hx] at e
      linarith [abs_sub_le (val (g a)) (val x) (val a), abs_sub_comm (val x) (val a),
        abs_le_lem_772 a x]
  exact ⟨⟨g, fun a b h => convex_measure_le_lem_1886 ((hrel a b).trans (convex_measure_eq_zero_lem_766 h).le)⟩, fun a a' ha =>
    convex_measure_eq_lem_270 (le_antisymm ((hg a a a' ha).trans (convex_measure_eq_zero_lem_548 a).le) (convex_measure_le_lem_3026 _ _)), zmodDef_48⟩
end Extend

theorem core_arithmetic_le_lem_3214 {s : Set L} (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, convexMeasureDef_34 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c)
    (a : L) : f a ≤ c := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, matrix_eq_lem_2288⟩ := hf a ε hε
  obtain ⟨b, hb, hab⟩ := dense a δ hδ
  linarith [matrix_eq_lem_2288 b hab, h b hb]

end ConvexMeasureNs2062

namespace CoreArithmeticExtendNs4
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

theorem core_arithmetic_eq_of_mono_disjoint_lem {f : L → L'} (hf : Monotone f) (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) {x a b : L}
    (ha : a ≤ x) (hb : b ≤ x) (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) :
    f x = f a ⊔ f b := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (hf ha) (hf hb)) ?_).symm
  have hm := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (f a) (f b)
  rw [disjoint_iff.mp ind, CoreArithmeticExtendNs4.val_bot] at hm
  linarith [core_arithmetic_eq_lem_15176 a, core_arithmetic_eq_lem_15176 b, core_arithmetic_eq_lem_15176 x]

end CoreArithmeticExtendNs4

end PlacedTensorLiouville
