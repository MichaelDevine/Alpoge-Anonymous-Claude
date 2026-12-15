module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176

namespace FilteredRingGrading
variable {L L' : Type*} [CoreArithmeticExtendNs4 L] [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

def ConvexMeasureNs226 (x y : FilteredRingGrading L) : Prop := ∀ a b, val (f (x.step a) ⊓ f (y.step b)) = val (x.step a ⊓ y.step b)

variable {f}
theorem ConvexMeasureNs226.convex_measure_eq_lem_124 {x y : FilteredRingGrading L} (h : ConvexMeasureNs226 f x y) :
    dist (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = dist x y := by
  have h' : ∀ a b, val (f (y.step a) ⊓ f (x.step b)) = val (y.step a ⊓ x.step b) := fun a b => by
    rw [inf_comm, h b a, inf_comm]
  simp only [integral_eq_lem_128, coeffAbsSumDef, ConvexMeasureNs2062.rel, convex_measure_eq_lem_466, core_arithmetic_eq_lem_15176, h _ _, h']

theorem ConvexMeasureNs226.convex_measure_eq_lem_5756 {x y : FilteredRingGrading L} (h : ConvexMeasureNs226 f x y) :
    convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (x ⊞₂ y) = convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y :=
  convex_measure_eq_lem_4706 f core_arithmetic_eq_lem_15176 ht (h.convex_measure_eq_lem_124 core_arithmetic_eq_lem_15176 ht)

include core_arithmetic_eq_lem_15176 ht in
theorem ConvexMeasureNs226.abs_eq_lem_10 {x y : FilteredRingGrading L} (h : ConvexMeasureNs226 f x y) (t : ℝ≥0) : ConvexMeasureNs226 f (t • x) y := fun a b => by
  rcases eq_or_ne t 0 with rfl | ne
  · rw [convex_measure_eq_lem_14, convex_measure_eq_lem_2218, convex_measure_le_lem_3048]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, core_arithmetic_eq_lem_15176]
    · rw [convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176, bot_inf_eq, bot_inf_eq, CoreArithmeticExtendNs4.val_bot, CoreArithmeticExtendNs4.val_bot]
  · rw [convex_measure_eq_lem_7182 ne, h]
end FilteredRingGrading

namespace ConvexMeasureNs210
variable {K K' : Type} [Field K] [Field K'] (A : ConvexMeasureNs210 K)

structure ConvexMeasureNs68 (N : ConvexMeasureNs826.{0} K') (f : A.M.Sub Unit →o N.Sub Unit) (b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N) : Prop where
  matrixLinearDef_900 : ∀ S, ConvexMeasureNs826.matrixLinearDef_900 (f S) = ConvexMeasureNs826.matrixLinearDef_900 S
  top : f ⊤ = ⊤
  act : ∀ g S, (b.hom g).app Unit (f S) = f ((A.act.hom g).app Unit S)
  pair : ∀ x x' : ConvexMeasureNs406 CombinatoricsGraphNs16, x.CombinatoricsGraphNs34 → x'.CombinatoricsGraphNs34 → FilteredRingGrading.ConvexMeasureNs226 f (A.F x) (A.F x')
  power : ∀ {m} (c : ConvexMeasureNs2000 m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K')
    (x : κ → Fin m → ConvexMeasureNs406 CombinatoricsGraphNs16) (a : κ → ℝ), (∀ i j, (x i j).ConvexMeasureNs1992 (c.I j)) →
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i) (f ((A.F (c.pow (x i))).step (a i)))) =
      ConvexMeasureNs826.matrixLinearDef_900 (M := N) (⨆ i, CoreArithmeticNs170.Sub.suppSumDef (fun r => v r i)
        (f ((A.F (ConvexMeasureNs406.convexMeasureDef_762 (List.ofFn (x i)))).step (a i))))

variable {A} {N : ConvexMeasureNs826.{0} K'} {f : A.M.Sub Unit →o N.Sub Unit} {b : ConvexMeasureNs826.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16) N} (h : A.ConvexMeasureNs68 N f b)

def ConvexMeasureNs68.convexMeasureDef_26 : ConvexMeasureNs210 K' where
  M := N
  mass := by rw [ConvexMeasureNs826.mass_2, ← h.top, h.matrixLinearDef_900, ← A.mass, ConvexMeasureNs826.mass_2]
  F x := FilteredRingGrading.convex_measure_prop_lem_10 f h.matrixLinearDef_900 h.top (A.F x)
  act := b.toConvexMeasureNs1594
  prop_fld_1460 := b.matrixLinearDef_900
  core_arithmetic_eq_lem_21950 g x a hx := (h.act g _).trans (congrArg f (A.core_arithmetic_eq_lem_21950 g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a a' => (h.pair x x' hx hx' a a').trans (e a a')⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  add I I' x x' hx hx' hd := by rw [A.add I I' x x' hx hx' hd, (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).convex_measure_eq_lem_5756]
  lift ϱ I x hx := by
    rw [A.lift ϱ I x hx, ((h.pair _ x ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩ ⟨I, hx⟩).abs_eq_lem_10 h.matrixLinearDef_900 h.top ϱ).convex_measure_eq_lem_5756,
      FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  convex_measure_eq_lem_3520 ϱ I x x' hx hx' := by
    rw [(h.pair _ _ ⟨I, hx.lift ϱ.coe_nonneg⟩ ⟨I, hx'.lift ϱ.coe_nonneg⟩).convex_measure_eq_lem_124 h.matrixLinearDef_900 h.top,
      (h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).convex_measure_eq_lem_124 h.matrixLinearDef_900 h.top,
      A.convex_measure_eq_lem_3520 ϱ I x x' hx hx']
  power := h.power

end ConvexMeasureNs210

end PlacedTensorLiouville
