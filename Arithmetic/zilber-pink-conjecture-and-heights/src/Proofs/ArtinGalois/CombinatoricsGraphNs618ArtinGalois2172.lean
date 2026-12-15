module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureNs1206
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart9
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureNe
public import Proofs.ConvexMeasure.EqvModelMvpolyPolyEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

theorem artin_galois_prop_lem_2172 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {ι Γ : Type} (Z : towerBound → Γ) (l : List ι)
    (u : ι → W.M.F) (hu : ∀ i ∈ l, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact (closed_abs_eq_lem_2 (X := W.M.F) Z).1.zero
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons]
    exact (closed_abs_eq_lem_2 (X := W.M.F) Z).1.box _ (hu i List.mem_cons_self) _
      (ih fun j hj => hu j (List.mem_cons_of_mem _ hj))

theorem sum_mem_of_prime_zmod_lem (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) {a : ι → ℕ → ℝ → ℝ≥0} (ha : ∀ i ∈ s, ConvexMeasureNs1910 n (a i))
    {E : ι → towerBound → ZMod ((P : ℕ) ^ n)} (hE : MatrixLinearNs1134 (fun o i => E i o)) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i)) ^ 2 = ∑ i ∈ s, Cone.matrixMatrixDef_4 P n (a i) (a i) := by
  have hcone : (fun i => w.combinatoricsGraphDef_32.cone_2 P n (a i) (E i)) =
      fun i => (w.combinatoricsGraphDef_32.core P).convexMeasureDef_4 (primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a i) (E i)) := by
    funext i
    unfold AnalyticZeroFree.CombinatoricsGraphNs232.cone_2
    rw [dif_pos h7]
  rw [hcone, ← Core.convex_measure_eq_lem_4208 (w.combinatoricsGraphDef_32.core P) s fun i => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a i) (E i), ((w.combinatoricsGraphDef_32.core P).convex_measure_eq_lem_6734 _ 0).2,
    ← Finset.sum_map_toList s fun i => Cone.matrixMatrixDef_4 P n (a i) (a i)]
  unfold core_arithmetic_prop_lem_1546
  have hl : ∀ i ∈ s.toList, ConvexMeasureNs1910 n (a i) := fun i hi => ha i (Finset.mem_toList.1 hi)
  have hnd := s.nodup_toList
  generalize s.toList = l at hl hnd
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.foldr_cons, List.map_cons, List.sum_cons, convex_measure_le_lem_3988]
    have hi : i ∉ l := (List.nodup_cons.1 hnd).1
    have hN := ((w.combinatoricsGraphDef_32.sys P h7).abs_prop_lem_10 (MatrixLinearNs1134.mvpoly_poly_eq_lem hE i)).2 _
      (Cone.abs_mem_lem_258 (w.combinatoricsGraphDef_32.sys P h7) (E := E i) (hl i List.mem_cons_self))
    have hind : Indep (E i) fun o (t : {j // j ∈ l}) => E t.1 o :=
      MatrixLinearNs1134.convex_measure_eq_lem_4506 hE fun t h => hi (h ▸ t.2)
    have hfix := artin_galois_prop_lem_2172 (fun o (t : {j // j ∈ l}) => E t.1 o) l
      (fun j => primeZmodDef_20 (w.combinatoricsGraphDef_32.sys P h7) n (a j) (E j)) fun j hj =>
        (((w.combinatoricsGraphDef_32.sys P h7).abs_prop_lem_10 (MatrixLinearNs1134.mvpoly_poly_eq_lem hE j)).2 _
          (Cone.abs_mem_lem_258 (w.combinatoricsGraphDef_32.sys P h7) (E := E j) (hl j (List.mem_cons_of_mem _ hj)))).2.mono
          fun o o' h => congrFun h ⟨j, hj⟩
    rw [convex_measure_eq_zero_lem_192 hind hN.1 hN.2 hfix, ← convex_measure_eq_zero_lem_266,
      Cone.convex_measure_eq_lem_6076 (w.combinatoricsGraphDef_32.sys P h7) (hl i List.mem_cons_self) (hl i List.mem_cons_self) (MatrixLinearNs1134.mvpoly_poly_eq_lem hE i),
      ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)) (List.nodup_cons.1 hnd).2]
    ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104.ArtinGaloisNs2398
