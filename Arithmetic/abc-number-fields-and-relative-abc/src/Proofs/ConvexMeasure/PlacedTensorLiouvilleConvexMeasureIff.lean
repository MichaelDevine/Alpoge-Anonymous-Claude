module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMono
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphEqPart3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176 CombinatoricsGraphNs900
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [CoreArithmeticNs176 X] [MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X]

abbrev IsConvexMeasureIffPred14 (X : Type) [MulAction (SchemesCurvesNs400 CombinatoricsGraphNs16) X] (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) : Set X := MulAction.fixedPoints (artin_galois_exists_of_submodule_lem Z) X

omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
private theorem convex_measure_iff_lem_118 {H : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
private theorem convex_measure_subset_lem_12 {H H' : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => convex_measure_iff_lem_118.2 fun g hg => convex_measure_iff_lem_118.1 hp g (h hg)

private theorem convex_measure_prop_lem_1642 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (H : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)) :
    ConvexMeasureNs650 (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  abs_le_lem_1574 (h.imp fun _ hp g => hp g.1)

private theorem convex_measure_eq_lem_4016 {K K' : Set X} (hK : ConvexMeasureNs650 K) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (convex_measure_eq_lem_1548 (isometry_smul X g) hK p).symm

private theorem convex_measure_eq_lem_198 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) {H : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)}
    {s : SchemesCurvesNs400 CombinatoricsGraphNs16} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← convex_measure_eq_lem_4016 (K' := MulAction.fixedPoints H X) (convex_measure_prop_lem_1642 h H) s, hp]
  intro y
  refine convex_measure_iff_lem_118.trans (.trans (forall₂_congr fun g hg => ?_) convex_measure_iff_lem_118.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [CoreArithmeticNs176 X] in
private theorem convex_measure_le_lem_38 {g s : SchemesCurvesNs400 CombinatoricsGraphNs16} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have sum_ne_zero_of_abs_lem : dist (s • q) q ≤ 2 * dist q'' q := by
    have det_eq_lem_342 := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at det_eq_lem_342
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have det_eq_lem_342 := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at det_eq_lem_342
  linarith

private theorem convex_measure_mem_lem_214 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) {I I' : Finset CombinatoricsGraphNs16} {p : X}
    (hp : p ∈ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I')) :
    proj (⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X) p ∈ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => convex_measure_prop_lem_1642 h (core_arithmetic_prop_of_tendsto_lem_2 I I' S)
  have lim := tendsto_eq_lem_24 cc (fun _ _ le => convex_measure_subset_lem_12 (mono_le_lem_90 le)) ne p
  have mem := Set.mem_iInter.1 (abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureNs650.convex_measure_eq_lem_38 cc ne) p)
  refine convex_measure_iff_lem_118.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, polynomial_rings_prop_lem_2038, comm, S', conj⟩ := combinatorics_graph_exists_lem_150 S hg
  exact convex_measure_le_lem_38 (convex_measure_iff_lem_118.1 (mem S') _ conj) (convex_measure_eq_lem_198 h comm (convex_measure_iff_lem_118.1 hp s polynomial_rings_prop_lem_2038))

theorem convex_measure_eq_lem_1982 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty)
    (I I' : Finset CombinatoricsGraphNs16) (p : X) (hp : p ∈ MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I')) X) :
    proj (MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I)) X) p =
      proj (MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I'))) X) p := by
  have small : IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) ⊆ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I) :=
    convex_measure_subset_lem_12 (combinatorics_graph_le_lem_1474 (combinatorics_graph_le_lem_1876 Finset.inter_subset_left))
  have abs_le_lem_2164 : IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I) ⊆ ⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X :=
    Set.subset_iInter fun S => convex_measure_subset_lem_12 (combinatorics_graph_le_lem_2686 S)
  have cc := ConvexMeasureNs650.convex_measure_eq_lem_38 (fun S => convex_measure_prop_lem_1642 h (core_arithmetic_prop_of_tendsto_lem_2 I I' S)) ((convex_measure_prop_lem_1642 h _).ne.mono abs_le_lem_2164)
  have mem := convex_measure_mem_lem_214 (I := I) h hp
  rw [convex_measure_eq_lem_2110 (convex_measure_prop_lem_1642 h _) cc abs_le_lem_2164 (small mem),
    convex_measure_eq_lem_2110 (convex_measure_prop_lem_1642 h _) cc (small.trans abs_le_lem_2164) mem]
theorem convex_measure_le_lem_196 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) : ConvexMeasureNs650 (IsConvexMeasureIffPred14 X Z) :=
  convex_measure_prop_lem_1642 h _
omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
theorem convex_measure_subset_lem_16 {Z Z' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Z ≤ Z') : IsConvexMeasureIffPred14 X Z' ⊆ IsConvexMeasureIffPred14 X Z := convex_measure_subset_lem_12 (combinatorics_graph_le_lem_1474 h)
omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
theorem convex_measure_eq_lem_684 : IsConvexMeasureIffPred14 X (coreArithmeticDef_826 ∅) = MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem convex_measure_eq_lem_7468 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (I I' : Finset CombinatoricsGraphNs16) :
    IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I) ∩ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I') = IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (convex_measure_subset_lem_16 (combinatorics_graph_le_lem_1876 Finset.inter_subset_left)) (convex_measure_subset_lem_16 (combinatorics_graph_le_lem_1876 Finset.inter_subset_right)))
  rw [← convex_measure_mem_lem_500 (convex_measure_le_lem_196 h _) hp.1, convex_measure_eq_lem_1982 h I I' p hp.2]
  exact abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 h _) p
theorem convex_measure_le_lem_876 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (I I' : Finset CombinatoricsGraphNs16) (p : X) :
    dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I)) p) ^ 2 + dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I')) p) ^ 2 :=
  convex_measure_le_lem_3658 (K := fun I => IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I))
    ⟨fun _ => convex_measure_le_lem_196 h _, convex_measure_eq_lem_7468 h,
      fun S T y hy => (convex_measure_eq_lem_1982 h S T y hy).symm ▸ abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 h _) y⟩ p I I'
theorem convex_measure_le_lem_1494 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) (p : X) (r : ℝ)
    (hr : ∀ g ∈ artin_galois_exists_of_submodule_lem Z, dist (g • p) p ≤ r) : dist p (proj (IsConvexMeasureIffPred14 X Z) p) ≤ r := by
  have : IsIsometricSMul (artin_galois_exists_of_submodule_lem Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := convex_measure_exists_lem_512 (G := artin_galois_exists_of_submodule_lem Z) p r fun g => hr g.1 g.2
  exact (convex_measure_le_lem_2912 (convex_measure_le_lem_196 h Z) p hy).trans (dist_comm y p ▸ hd)

end PlacedTensorLiouville
