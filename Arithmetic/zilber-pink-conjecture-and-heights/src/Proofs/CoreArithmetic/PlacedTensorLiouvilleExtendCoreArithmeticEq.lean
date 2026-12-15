module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L L' L'' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L'] [Lattice L'']
  [ConvexMeasureNs2062 L'']

private theorem core_arithmetic_eq_lem_12628 {a b : L} (h : ∀ ε > 0, convexMeasureDef_34 a b ≤ ε) : a = b :=
  letI := convexMeasureDef_22 (L := L); eq_of_forall_dist_le h

private theorem core_arithmetic_le_lem_4044 (a b c d : L) : convexMeasureDef_34 (a ⊓ b) (c ⊓ d) ≤ convexMeasureDef_34 a c + convexMeasureDef_34 b d := by
  linarith [core_arithmetic_le_lem_3204 a c b d, convex_measure_le_lem_3026 (a ⊔ b) (c ⊔ d)]

theorem core_arithmetic_le_of_mono_lem_8 {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) :
    convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b := by
  unfold convexMeasureDef_34
  linarith [convex_measure_le_lem_2072 (le_inf (hf inf_le_left) (hf inf_le_right) : f (a ⊓ b) ≤ f a ⊓ f b),
    convex_measure_le_lem_2072 (sup_le (hf le_sup_left) (hf le_sup_right) : f a ⊔ f b ≤ f (a ⊔ b)),
    core_arithmetic_eq_lem_15176 (a ⊔ b) (a ⊓ b) (inf_le_left.trans le_sup_left)]

theorem core_arithmetic_eq_lem_12112 {s : Set L} (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 s) {f g : L → L'}
    (hf : ∀ a b, convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b)
    (hg : ∀ a b, convexMeasureDef_34 (g a) (g b) ≤ convexMeasureDef_34 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine core_arithmetic_eq_lem_12628 fun ε hε => ?_
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (by positivity)
  linarith [convex_measure_eq_zero_lem_780 (f a) (f b) (g a), hf a b, (h b hb).symm ▸ hg b a, convex_measure_le_lem_2826 b a]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b'))
  (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'})
include val_eq inf

theorem core_arithmetic_exists_lem_808 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') :
    convexMeasureDef_34 a' b' = convexMeasureDef_34 a b := by
  rw [core_arithmetic_eq_lem_2424, core_arithmetic_eq_lem_2424, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem tendsto_le_lem_62 (a : L) : ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose y hy hd using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) (by positivity)
  choose y' hy using hy
  have ht : Tendsto (fun n : ℕ => convexMeasureDef_34 a (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => convex_measure_le_lem_3026 _ _) (fun n => (hd n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := tendsto_eq_lem_416 y' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hε)))
    exact ⟨k, fun m hm n hn => by
      linarith [core_arithmetic_exists_lem_808 val_eq inf (hy m) (hy n), hk m hm, hk n hn,
        convex_measure_eq_zero_lem_780 (y m) a (y n), convex_measure_le_lem_2826 (y m) a]⟩
  refine ⟨c, fun x x' hxx => ?_⟩
  simpa using le_of_tendsto_of_tendsto' tendsto_const_nhds ((hc.add ht).add_const (convexMeasureDef_34 a x))
    fun n => by linarith [convex_measure_eq_zero_lem_780 c (y' n) x', convex_measure_le_lem_2826 c (y' n), convex_measure_eq_zero_lem_780 (y n) a x,
      core_arithmetic_exists_lem_808    val_eq inf (hy n) hxx, convex_measure_le_lem_2826 (y n) a]

theorem convex_measure_nonempty_lem : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using tendsto_le_lem_62 val_eq inf dense
  refine ⟨f, fun a a' h => ?_, fun a => ?_, fun a b => ?_⟩
  · exact convex_measure_eq_lem_270 (le_antisymm (by simpa [convex_measure_eq_zero_lem_548] using hf a a a' h) (convex_measure_le_lem_3026 _ _))
  · refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 2) (by positivity)
    rw [Real.dist_eq]
    linarith [val_eq hx ▸ abs_le_lem_772 (f a) x', abs_sub_le (val (f a)) (val x) (val a),
      abs_le_lem_772 x a, hf a x x' hx, convex_measure_le_lem_2826 x a]
  · refine core_arithmetic_eq_lem_12628 fun ε hε => ?_
    obtain ⟨x, ⟨x', hx⟩, hax⟩ := dense a (ε / 4) (by positivity)
    obtain ⟨y, ⟨y', hy⟩, hby⟩ := dense b (ε / 4) (by positivity)
    linarith [hf (a ⊓ b) _ _ (inf hx hy), core_arithmetic_le_lem_4044 a b x y, hf a x x' hx, hf b y y' hy,
      core_arithmetic_le_lem_4044 (f a) (f b) x' y', convex_measure_eq_zero_lem_780 (f (a ⊓ b)) (x' ⊓ y') (f a ⊓ f b),
      convex_measure_le_lem_2826 (x' ⊓ y') (f a ⊓ f b)]
end Extend
end ConvexMeasureNs2062

end PlacedTensorLiouville
