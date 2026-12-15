module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618FamilyAbsLe1040
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart58
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem convex_measure_eq_lem_7346 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (c : Core W) {ι : Type} (s : Finset ι)
    (u : ι → c.W'.M.F) : c.convexMeasureDef_4 (core_arithmetic_prop_lem_1546 s u) = core_arithmetic_prop_lem_1546 s fun i => c.convexMeasureDef_4 (u i) := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => simp [c.convex_measure_eq_zero_lem_332]
  | cons x l ih => simp [c.convex_measure_eq_lem_510, ih]

private theorem convex_measure_eq_zero_lem_208 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type} (s : Finset ι) {u : ι → X}
    (h : ∀ i, u i = 0) : core_arithmetic_prop_lem_1546 s u = 0 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons x l ih => simp [h x, ih]

namespace CombinatoricsGraphNs232
variable (w : CombinatoricsGraphNs232) (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) {n : ℕ}
include hP

theorem convex_measure_eq_of_zmod_lem_160 (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → towerBound → ZMod ((P : ℕ) ^ n)) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = (w.core P).convexMeasureDef_4 (Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n a fun o α => E α o) := by
  unfold CombinatoricsGraphNs232.ideal_mem_of_mvpoly_poly_lem Cone.ideal_mem_of_mvpoly_poly_lem
  rw [convex_measure_eq_lem_7346]
  congr 1
  funext α
  simp [CombinatoricsGraphNs232.cone_2, hP]

theorem convex_measure_eq_lem_3290 {a b : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (hb : ∀ α, ConvexMeasureNs1910 n (b α))
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n (a + b) E = w.ideal_mem_of_mvpoly_poly_lem P n a E ⊞₂ w.ideal_mem_of_mvpoly_poly_lem P n b E := by
  rw [convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, Cone.convex_measure_eq_lem_3290 (w.sys P hP) ha hb hE,
    Core.convex_measure_eq_lem_510]

theorem convex_measure_eq_of_zmod_lem_190 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (t : ℝ≥0)
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n (t • a) E = t • w.ideal_mem_of_mvpoly_poly_lem P n a E := by
  rw [convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, Cone.convex_measure_eq_of_zmod_lem_190 (w.sys P hP) ha t hE, Core.convex_measure_eq_zero_lem_566]

theorem convex_measure_eq_zero_of_zmod_lem_26 {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n (0 : σ → ℕ → ℝ → ℝ≥0) E = 0 := by
  rw [convex_measure_eq_of_zmod_lem_160 w P hP]
  have h0 : Cone.ideal_mem_of_mvpoly_poly_lem (w.sys P hP) n (0 : σ → ℕ → ℝ → ℝ≥0) (fun o α => E α o) = 0 := by
    unfold Cone.ideal_mem_of_mvpoly_poly_lem
    exact convex_measure_eq_zero_lem_208 _ fun α => Cone.artin_galois_eq_zero_lem_536 (w.sys P hP) ((convex_measure_iff_lem_316.1 hE).1 α)
  rw [h0, Core.convex_measure_eq_zero_lem_332]

theorem convex_measure_eq_of_zmod_lem_664 {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α)) (g : convexMeasureDef_312)
    {E : σ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    g • w.ideal_mem_of_mvpoly_poly_lem P n a E = w.ideal_mem_of_mvpoly_poly_lem P n a fun α => convex_measure_eq_lem_1760 g (E α) := by
  rw [convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, ← Core.convex_measure_eq_lem_3386]
  congr 1
  exact (Cone.convex_measure_eq_lem_2708 (w.sys P hP) ha).eqv g _ hE

theorem convex_measure_eq_of_zmod_lem_238 {τ : Type} [Fintype τ] [DecidableEq τ] {a : σ ⊕ τ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, ConvexMeasureNs1910 n (a α))
    {E : σ ⊕ τ → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 fun o α => E α o) :
    w.ideal_mem_of_mvpoly_poly_lem P n a E = w.ideal_mem_of_mvpoly_poly_lem P n (fun α => a (Sum.inl α)) (fun α => E (Sum.inl α)) ⊞₂
      w.ideal_mem_of_mvpoly_poly_lem P n (fun α => a (Sum.inr α)) (fun α => E (Sum.inr α)) := by
  rw [convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, convex_measure_eq_of_zmod_lem_160 w P hP, Cone.convex_measure_eq_of_zmod_lem_238 (w.sys P hP) ha hE,
    Core.convex_measure_eq_lem_510]

end CombinatoricsGraphNs232

end AnalyticZeroFree
