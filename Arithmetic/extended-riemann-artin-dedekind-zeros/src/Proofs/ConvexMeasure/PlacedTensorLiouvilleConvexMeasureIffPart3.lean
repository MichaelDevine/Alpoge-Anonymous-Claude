module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart34
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMonoPart2
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraph10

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
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
private theorem convex_measure_subset_lem_12 {H H' : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => convex_measure_iff_lem_118.2 fun g hg => convex_measure_iff_lem_118.1 hp g (h hg)
private theorem convex_measure_prop_lem_1642 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (H : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)) :
    ConvexMeasureNs650 (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : SchemesCurvesNs400 CombinatoricsGraphNs16)⟩
  exact abs_le_lem_1574 (let ⟨x, hx⟩ := h; ⟨x, convex_measure_iff_lem_118.2 fun g _ => hx g⟩)
private theorem convex_measure_eq_lem_4016 {K K' : Set X} (hK : ConvexMeasureNs650 K) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [convex_measure_eq_lem_1548 (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem convex_measure_eq_lem_198 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) {H : Subgroup (SchemesCurvesNs400 CombinatoricsGraphNs16)}
    {s : SchemesCurvesNs400 CombinatoricsGraphNs16} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [convex_measure_iff_lem_118]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← convex_measure_eq_lem_4016 (convex_measure_prop_lem_1642 h H) s e p, hp]
omit [CoreArithmeticNs176 X] in
private theorem convex_measure_le_lem_38 {g s : SchemesCurvesNs400 CombinatoricsGraphNs16} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem convex_measure_mem_lem_214 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) {I I' : Finset CombinatoricsGraphNs16} {p : X}
    (hp : p ∈ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I')) :
    proj (⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X) p ∈ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => convex_measure_iff_lem_118.2 fun g _ => hx g⟩
  have hq := abelian_heights_mem_of_submodule_lem_2 (ConvexMeasureNs650.convex_measure_eq_lem_38 (fun S => convex_measure_prop_lem_1642 h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendsto_eq_lem_24 (fun S => convex_measure_prop_lem_1642 h _) (fun _ _ hST => convex_measure_subset_lem_12 (mono_le_lem_90 hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine convex_measure_iff_lem_118.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := combinatorics_graph_exists_lem_150 S hg
  exact convex_measure_le_lem_38 (convex_measure_iff_lem_118.1 (Set.mem_iInter.1 hq S') _ hS')
    (convex_measure_eq_lem_198 h comm (convex_measure_iff_lem_118.1 hp s hs))
theorem convex_measure_eq_lem_1982 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty)
    (I I' : Finset CombinatoricsGraphNs16) (p : X) (hp : p ∈ MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I')) X) :
    proj (MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 I)) X) p =
      proj (MulAction.fixedPoints (artin_galois_exists_of_submodule_lem (coreArithmeticDef_826 (I ∩ I'))) X) p := by
  have core_arithmetic_prop_lem_2620 := convex_measure_mem_lem_214 (I := I) h hp
  have h_step_hyp_25290 : IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (core_arithmetic_prop_of_tendsto_lem_2 I I' S) X :=
    Set.subset_iInter fun S => convex_measure_subset_lem_12 inf_le_left
  have hK := ConvexMeasureNs650.convex_measure_eq_lem_38 (fun S => convex_measure_prop_lem_1642 h _) ⟨_, h_step_hyp_25290 core_arithmetic_prop_lem_2620⟩
  exact (convex_measure_eq_lem_2110 (convex_measure_prop_lem_1642 h _) hK (Set.subset_iInter fun S => convex_measure_subset_lem_12 (combinatorics_graph_le_lem_2686 S))
    (convex_measure_subset_lem_12 (combinatorics_graph_le_lem_1474 (combinatorics_graph_le_lem_1876 Finset.inter_subset_left)) core_arithmetic_prop_lem_2620)).trans
    (convex_measure_eq_lem_2110 (convex_measure_prop_lem_1642 h _) hK h_step_hyp_25290 core_arithmetic_prop_lem_2620).symm
theorem convex_measure_le_lem_196 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) : ConvexMeasureNs650 (IsConvexMeasureIffPred14 X Z) :=
  convex_measure_prop_lem_1642 h (artin_galois_exists_of_submodule_lem Z)
omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
theorem convex_measure_subset_lem_16 {Z Z' : ConvexMeasureNs106 CombinatoricsGraphNs16} (h : Z ≤ Z') : IsConvexMeasureIffPred14 X Z' ⊆ IsConvexMeasureIffPred14 X Z := convex_measure_subset_lem_12 (combinatorics_graph_le_lem_1474 h)
omit [MetricSpace X] [CoreArithmeticNs176 X] [IsIsometricSMul (SchemesCurvesNs400 CombinatoricsGraphNs16) X] in
theorem convex_measure_eq_lem_684 : IsConvexMeasureIffPred14 X (coreArithmeticDef_826 ∅) = MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => convex_measure_iff_lem_118.2 fun g _ => hp g⟩
theorem convex_measure_eq_lem_7468 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (I I' : Finset CombinatoricsGraphNs16) :
    IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I) ∩ IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I') = IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (convex_measure_subset_lem_16 (combinatorics_graph_le_lem_1876 Finset.inter_subset_left)) (convex_measure_subset_lem_16 (combinatorics_graph_le_lem_1876 Finset.inter_subset_right)))
  rw [← convex_measure_mem_lem_500 (convex_measure_le_lem_196 h (coreArithmeticDef_826 I)) h1, convex_measure_eq_lem_1982 h I I' p h2]
  exact abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 h _) p
theorem convex_measure_le_lem_876 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (I I' : Finset CombinatoricsGraphNs16) (p : X) :
    dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I)) p) ^ 2 + dist p (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I')) p) ^ 2 := by
  have hb := abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 h (coreArithmeticDef_826 (I ∩ I'))) (proj (IsConvexMeasureIffPred14 X (coreArithmeticDef_826 I')) p)
  rw [← convex_measure_eq_lem_1982 h I I' _ (abelian_heights_mem_of_submodule_lem_2 (convex_measure_le_lem_196 h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (convex_measure_le_lem_2912 (convex_measure_le_lem_196 h _) p hb) 2).trans
    (convex_measure_le_lem_3612 (convex_measure_le_lem_196 h (coreArithmeticDef_826 I)) p _)
theorem convex_measure_le_lem_1494 (h : (MulAction.fixedPoints (SchemesCurvesNs400 CombinatoricsGraphNs16) X).Nonempty) (Z : ConvexMeasureNs106 CombinatoricsGraphNs16) (p : X) (r : ℝ)
    (hr : ∀ g ∈ artin_galois_exists_of_submodule_lem Z, dist (g • p) p ≤ r) : dist p (proj (IsConvexMeasureIffPred14 X Z) p) ≤ r := by
  have : IsIsometricSMul (artin_galois_exists_of_submodule_lem Z) X := ⟨fun g => isometry_smul X (g : SchemesCurvesNs400 CombinatoricsGraphNs16)⟩
  obtain ⟨q, hq, hd⟩ := convex_measure_exists_lem_512 (G := artin_galois_exists_of_submodule_lem Z) p r fun g => hr g g.2
  exact (convex_measure_le_lem_2912 (convex_measure_le_lem_196 h Z) p hq).trans ((dist_comm p q).trans_le hd)

end PlacedTensorLiouville
