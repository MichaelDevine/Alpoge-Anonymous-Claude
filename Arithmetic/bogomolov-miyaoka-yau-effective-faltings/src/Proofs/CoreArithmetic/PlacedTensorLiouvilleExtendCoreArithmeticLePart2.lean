module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExtendCoreArithmeticLe

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L L' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L']

theorem core_arithmetic_le_lem_6650 (a b : L) : rel a b ≤ convexMeasureDef_34 a b := by linarith [convex_measure_le_lem_906 a b, convex_measure_le_lem_3808 b a]

theorem abs_exists_lem_126 (a b a' b' : L) : rel a b ≤ rel a' b' + convexMeasureDef_34 a a' + convexMeasureDef_34 b b' := by
  linarith [convex_measure_le_lem_2974 a a' b, convex_measure_le_lem_2974 a' b' b, core_arithmetic_le_lem_6650 a a', core_arithmetic_le_lem_6650 b' b, convex_measure_le_lem_2826 b b']

section Extend
variable {P : L → L' → Prop} (short : ∀ {a a' b b'}, P a a' → P b b' → rel a' b' ≤ rel a b)
  (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'})
include short

theorem core_arithmetic_exists_lem_1194 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : convexMeasureDef_34 a' b' ≤ convexMeasureDef_34 a b := by
  rw [convex_measure_le_lem_906, convex_measure_le_lem_906]
  exact add_le_add (short ha hb) (short hb ha)

include dense

theorem tendsto_le_lem_18 (a : L) : ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose b hb sum_ne_zero_of_abs_lem using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := tendsto_eq_lem_416 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    linarith [core_arithmetic_exists_lem_1194 short (hb' m) (hb' n), convex_measure_eq_zero_lem_780 (b m) a (b n), convex_measure_le_lem_2826 (b m) a, sum_ne_zero_of_abs_lem m, sum_ne_zero_of_abs_lem n,
      hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (convexMeasureDef_34 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [core_arithmetic_exists_lem_1194 short (hb' n) hx, convex_measure_eq_zero_lem_780 c (b' n) x', convex_measure_le_lem_2826 c (b' n), convex_measure_eq_zero_lem_780 (b n) a x,
    convex_measure_le_lem_2826 (b n) a, sum_ne_zero_of_abs_lem n]

theorem core_arithmetic_eq_lem_14648 (val_eq : ∀ {a a'}, P a a' → val a' = val a) :
    ∃ f : L →o L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  choose f hf using tendsto_le_lem_18 short dense
  refine ⟨⟨f, fun a b hab => convex_measure_le_lem_1886 (le_of_forall_pos_le_add fun ε hε => ?_)⟩, fun a a' h =>
    convex_measure_eq_lem_270 (le_antisymm ((hf a a a' h).trans_eq (convex_measure_eq_zero_lem_548 a)) (convex_measure_le_lem_3026 _ _)), fun a => ?_⟩
  · obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, mvpoly_poly_val_iff_lem_2⟩ := dense b (ε / 4) (by positivity)
    linarith [abs_exists_lem_126 (f a) (f b) x' y', short hx hy, abs_exists_lem_126 x y a b, convex_measure_eq_zero_lem_766 hab, hf a x x' hx,
      hf b y y' hy, convex_measure_le_lem_2826 x a, convex_measure_le_lem_2826 y b]
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_le_lem_772 (f a) x')
    have h₂ := abs_le.1 (abs_le_lem_772 a x)
    change |val (f a) - val a| ≤ _
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
end Extend

theorem core_arithmetic_le_lem_3214 {s : Set L} (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 s) {f : L → ℝ} {c : ℝ}
    (hf : ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ b, convexMeasureDef_34 a b < δ → f a ≤ f b + ε) (h : ∀ a ∈ s, f a ≤ c) (a : L) : f a ≤ c :=
  le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨δ, hδ, sum_ne_zero_of_abs_lem⟩ := hf a ε hε
    obtain ⟨b, hb, hab⟩ := dense a δ hδ
    linarith [sum_ne_zero_of_abs_lem b hab, h b hb]

end ConvexMeasureNs2062

namespace CoreArithmeticExtendNs4
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L']

theorem core_arithmetic_eq_of_mono_disjoint_lem {f : L → L'} (hf : Monotone f) (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) {x a b : L} (ha : a ≤ x) (hb : b ≤ x)
    (sum : val x ≤ val a + val b) (ind : Disjoint (f a) (f b)) : f x = f a ⊔ f b := by
  refine (ConvexMeasureNs2062.convex_measure_le_lem_460 (sup_le (hf ha) (hf hb)) ?_).symm
  have := ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (f a) (f b)
  rw [ind.eq_bot, val_bot, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176] at this
  rw [core_arithmetic_eq_lem_15176]
  linarith

end CoreArithmeticExtendNs4

end PlacedTensorLiouville
