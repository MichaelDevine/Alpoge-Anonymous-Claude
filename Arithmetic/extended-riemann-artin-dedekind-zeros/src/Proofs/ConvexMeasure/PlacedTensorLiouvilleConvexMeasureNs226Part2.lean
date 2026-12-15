module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureNs210Part2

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
  have e : complex_analytic_eq_lem_698 (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y) = complex_analytic_eq_lem_698 x y :=
    convex_measure_eq_lem_4326 _ _ fun a b => by
      rw [tendsto_eq_lem_66]
      exact (h a b).symm
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by rw [FilteredRingGrading.integral_eq_lem_174, FilteredRingGrading.integral_eq_lem_174, e])

theorem ConvexMeasureNs226.convex_measure_eq_lem_5756 {x y : FilteredRingGrading L} (h : ConvexMeasureNs226 f x y) :
    convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (x ⊞₂ y) = convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x ⊞₂ convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht y :=
  convex_measure_eq_lem_4706 f core_arithmetic_eq_lem_15176 ht (h.convex_measure_eq_lem_124 core_arithmetic_eq_lem_15176 ht)

include core_arithmetic_eq_lem_15176 ht in
theorem ConvexMeasureNs226.abs_eq_lem_10 {x y : FilteredRingGrading L} (h : ConvexMeasureNs226 f x y) (t : ℝ≥0) : ConvexMeasureNs226 f (t • x) y := by
  intro a b
  rcases eq_or_ne t 0 with rfl | t0
  · simp only [convex_measure_eq_lem_14, convex_measure_eq_zero_lem_1130, ↓reduceIte, convex_measure_le_lem_3048]
    split_ifs
    · rw [ht, top_inf_eq, top_inf_eq, core_arithmetic_eq_lem_15176]
    · rw [convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176, bot_inf_eq, bot_inf_eq, CoreArithmeticExtendNs4.val_bot, CoreArithmeticExtendNs4.val_bot]
  · rw [convex_measure_eq_lem_7182 t0]
    exact h _ b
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
  mass := by
    show ConvexMeasureNs826.matrixLinearDef_900 (⊤ : N.Sub Unit) = 1
    rw [← h.top, h.matrixLinearDef_900]
    exact A.mass
  F x := FilteredRingGrading.convex_measure_prop_lem_10 f h.matrixLinearDef_900 h.top (A.F x)
  act := b.toConvexMeasureNs1594
  prop_fld_1460 := b.matrixLinearDef_900
  core_arithmetic_eq_lem_21950 g x a hx := (h.act g _).trans (congrArg f (A.core_arithmetic_eq_lem_21950 g x a hx))
  chain I x x' hx hx' hc p q r hp hq hr a a' :=
    (h.pair x x' hx hx' a a').trans (A.chain I x x' hx hx' hc p q r hp hq hr a a')
  normal x x' hx hx' :=
    let ⟨p, q, r, e⟩ := A.normal x x' hx hx'
    ⟨p, q, r, fun a b => (h.pair x x' hx hx' a b).trans (e a b)⟩
  scale ξ x hξ hx := by rw [A.scale ξ x hξ hx, FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  add I I' x x' hx hx' hd := by
    rw [A.add I I' x x' hx hx' hd]
    exact (h.pair x x' ⟨I, hx⟩ ⟨I', hx'⟩).convex_measure_eq_lem_5756 h.matrixLinearDef_900 h.top
  lift ϱ I x hx := by
    have k := (h.pair _ x ⟨I, ConvexMeasureNs406.convex_measure_eq_lem_6660 le_rfl⟩ ⟨I, hx⟩).abs_eq_lem_10 h.matrixLinearDef_900 h.top ϱ
    rw [A.lift ϱ I x hx, k.convex_measure_eq_lem_5756 h.matrixLinearDef_900 h.top, FilteredRingGrading.convex_measure_eq_zero_lem_1044]
  convex_measure_eq_lem_3520 ϱ I x x' hx hx' :=
    ((h.pair _ _ ⟨I, hx.lift ϱ.2⟩ ⟨I, hx'.lift ϱ.2⟩).convex_measure_eq_lem_124 h.matrixLinearDef_900 h.top).trans
      ((A.convex_measure_eq_lem_3520 ϱ I x x' hx hx').trans ((h.pair x x' ⟨I, hx⟩ ⟨I, hx'⟩).convex_measure_eq_lem_124 h.matrixLinearDef_900 h.top).symm)
  power := h.power

end ConvexMeasureNs210

end PlacedTensorLiouville
