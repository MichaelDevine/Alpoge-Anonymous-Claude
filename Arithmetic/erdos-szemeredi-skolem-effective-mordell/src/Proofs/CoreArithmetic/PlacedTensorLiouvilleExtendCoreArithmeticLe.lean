module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart4

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville

namespace ConvexMeasureNs2062
variable {L L' L'' : Type*} [Lattice L] [ConvexMeasureNs2062 L] [Lattice L'] [ConvexMeasureNs2062 L'] [Lattice L''] [ConvexMeasureNs2062 L'']

theorem core_arithmetic_le_of_mono_lem_8 {f : L → L'} (hf : Monotone f)
    (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ val a - val b) (a b : L) : convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b :=
  (sub_le_sub (convex_measure_le_lem_2072 (hf.le_map_sup a b)) (convex_measure_le_lem_2072 (hf.map_inf_le a b))).trans (core_arithmetic_eq_lem_15176 _ _ inf_le_sup)

theorem core_arithmetic_eq_lem_12112 {s : Set L} (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 s) {f g : L → L'} (hf : ∀ a b, convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b)
    (hg : ∀ a b, convexMeasureDef_34 (g a) (g b) ≤ convexMeasureDef_34 a b) (h : ∀ a ∈ s, f a = g a) (a : L) : f a = g a := by
  refine convex_measure_eq_lem_270 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (convex_measure_le_lem_3026 _ _))
  obtain ⟨b, hb, hab⟩ := dense a (ε / 2) (half_pos hε)
  have h₁ := convex_measure_eq_zero_lem_780 (f a) (f b) (g a)
  have h₂ := hg a b
  rw [← h b hb, convex_measure_le_lem_2826] at h₂
  linarith [hf a b]

section Extend
variable {P : L → L' → Prop} (val_eq : ∀ {a a'}, P a a' → val a' = val a)
  (inf : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊓ b) (a' ⊓ b')) (dense : ∀ a, a ∈ core_arithmetic_eq_lem_154 {b | ∃ b', P b b'})
include val_eq inf

theorem core_arithmetic_exists_lem_808 {a b : L} {a' b' : L'} (ha : P a a') (hb : P b b') : convexMeasureDef_34 a' b' = convexMeasureDef_34 a b := by
  rw [core_arithmetic_eq_lem_2424, core_arithmetic_eq_lem_2424, val_eq ha, val_eq hb, val_eq (inf ha hb)]

include dense

theorem tendsto_le_lem_62 (a : L) : ∃ c : L', ∀ x x', P x x' → convexMeasureDef_34 c x' ≤ convexMeasureDef_34 a x := by
  choose b hb sum_ne_zero_of_abs_lem using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := tendsto_eq_lem_416 b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [core_arithmetic_exists_lem_808 val_eq inf (hb' m) (hb' n)]
    linarith [convex_measure_eq_zero_lem_780 (b m) a (b n), convex_measure_le_lem_2826 (b m) a, sum_ne_zero_of_abs_lem m, sum_ne_zero_of_abs_lem n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (convexMeasureDef_34 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  have e := core_arithmetic_exists_lem_808 val_eq inf (hb' n) hx
  linarith [convex_measure_eq_zero_lem_780 c (b' n) x', convex_measure_le_lem_2826 c (b' n), convex_measure_eq_zero_lem_780 (b n) a x, convex_measure_le_lem_2826 (b n) a, sum_ne_zero_of_abs_lem n]

theorem convex_measure_nonempty_lem : ∃ f : L → L', (∀ a a', P a a' → f a = a') ∧ (∀ a, val (f a) = val a) ∧
    ∀ a b, f (a ⊓ b) = f a ⊓ f b := by
  choose f hf using tendsto_le_lem_62 val_eq inf dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    convex_measure_eq_lem_270 (le_antisymm ((hf a a a' h).trans_eq (convex_measure_eq_zero_lem_548 a)) (convex_measure_le_lem_3026 _ _))
  have IsSumZmodLePred8 : ∀ a b, convexMeasureDef_34 (f a) (f b) ≤ convexMeasureDef_34 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense b (ε / 2) (half_pos hε)
    linarith [convex_measure_eq_zero_lem_780 (f a) x' (f b), convex_measure_le_lem_2826 x' (f b), hf a x x' hx, hf b x x' hx, convex_measure_eq_zero_lem_780 a b x]
  refine ⟨f, ext, fun a => ?_, fun a b => ?_⟩
  · refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, sum_ne_zero_of_abs_lem⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_le_lem_772 (f a) x')
    have h₂ := abs_le.1 (abs_le_lem_772 a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  · refine core_arithmetic_eq_lem_12112 dense (f := fun a => f (a ⊓ b)) (g := fun a => f a ⊓ f b)
      (fun _ _ => (IsSumZmodLePred8 _ _).trans (mono_le_lem_122 ..)) (fun _ _ => (mono_le_lem_122 ..).trans (IsSumZmodLePred8 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [inf_comm a, inf_comm (f a)]
    refine core_arithmetic_eq_lem_12112 dense (f := fun b => f (b ⊓ a)) (g := fun b => f b ⊓ f a)
      (fun _ _ => (IsSumZmodLePred8 _ _).trans (mono_le_lem_122 ..)) (fun _ _ => (mono_le_lem_122 ..).trans (IsSumZmodLePred8 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (inf hb ha), ext _ _ ha, ext _ _ hb]
end Extend
end ConvexMeasureNs2062

end PlacedTensorLiouville
