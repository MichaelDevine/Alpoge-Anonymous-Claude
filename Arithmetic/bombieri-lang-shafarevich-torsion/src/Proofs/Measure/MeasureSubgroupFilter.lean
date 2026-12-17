module

public import Proofs.General.AuxModule46
public import Proofs.Measure.MeasureSubgroupFilter3
import Proofs.Finset.SubgroupFinsetEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 SubgroupFinsetNs2
set_option warn.classDefReducibility false
universe u

variable {X : Type} [MetricSpace X] [AuxNs355 X] [MulAction (aux_sym_4202 aux_sym_247) X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X]

abbrev aux_decl_759 (X : Type) [MulAction (aux_sym_4202 aux_sym_247) X] (Z : aux_sym_384 aux_sym_247) : Set X := MulAction.fixedPoints (aux_sym_472 Z) X

omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
private theorem aux_lem_10803 {H : Subgroup (aux_sym_4202 aux_sym_247)} {p : X} :
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p := ⟨fun h g hg => h ⟨g, hg⟩, fun h g => h g.1 g.2⟩

omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
private theorem subset_of_subgroup_lem_2 {H H' : Subgroup (aux_sym_4202 aux_sym_247)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => aux_lem_10803.2 fun g hg => aux_lem_10803.1 hp g (h hg)

private theorem aux_lem_29839 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (H : Subgroup (aux_sym_4202 aux_sym_247)) :
    AuxNs2133 (MulAction.fixedPoints H X) :=
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X g.1⟩
  aux_lem_21884 (h.imp fun _ hp g => hp g.1)

private theorem aux_eq_lem_8886 {K K' : Set X} (hK : AuxNs2133 K) (g : aux_sym_4202 aux_sym_247) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  have image : (g • ·) '' K = K' := by
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => hy ▸ (e z).2 hz, fun hy => ⟨g⁻¹ • y, (e _).1 (by simpa using hy), by simp⟩⟩
  rw [← image]
  exact (aux_eq_lem_3332 (isometry_smul X g) hK p).symm

private theorem eq_of_subgroup_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) {H : Subgroup (aux_sym_4202 aux_sym_247)}
    {s : aux_sym_4202 aux_sym_247} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  rw [← aux_eq_lem_8886 (K' := MulAction.fixedPoints H X) (aux_lem_29839 h H) s, hp]
  intro y
  refine aux_lem_10803.trans (.trans (forall₂_congr fun g hg => ?_) aux_lem_10803.symm)
  rw [← mul_smul, ← comm g hg, mul_smul, smul_left_cancel_iff]

omit [AuxNs355 X] in
private theorem dist_le_lem_2 {g s : aux_sym_4202 aux_sym_247} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have aux_sym_3679 : dist (s • q) q ≤ 2 * dist q'' q := by
    have aux_sym_9805 := dist_triangle (s • q) (s • q'') q
    rw [_root_.dist_smul, dist_comm q q'', hs] at aux_sym_9805
    linarith
  have first : dist (s • g • q) q = dist (s • q) q :=
    calc dist (s • g • q) q = dist ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) := by
          rw [hq]; simp [mul_smul]
      _ = dist (s • q) q := _root_.dist_smul _ _ _
  have aux_sym_9805 := dist_triangle (s • g • q) q (s • q)
  rw [_root_.dist_smul, first, dist_comm q] at aux_sym_9805
  linarith

private theorem i_inter_mem_of_finset_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) {I I' : Finset aux_sym_247} {p : X}
    (hp : p ∈ aux_decl_759 X (aux_sym_3124 I')) :
    proj (⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X) p ∈ aux_decl_759 X (aux_sym_3124 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X).Nonempty :=
    h.imp fun _ hy => Set.mem_iInter.2 fun _ g => hy g.1
  have cc := fun S => aux_lem_29839 h (aux_decl_445 I I' S)
  have lim := tendsto_nhds_lem_21 cc (fun _ _ le => subset_of_subgroup_lem_2 (aux_mono_lem_114 le)) ne p
  have mem := Set.mem_iInter.1 (aux_sym_5184 (AuxNs2133.i_inter_lem cc ne) p)
  refine aux_lem_10803.2 fun g hg => dist_le_zero.1 ?_
  have zero := (tendsto_iff_dist_tendsto_zero.1 lim).const_mul 4
  rw [mul_zero] at zero
  refine ge_of_tendsto' zero fun S => ?_
  obtain ⟨s, aux_sym_10934, comm, S', conj⟩ := eq_of_finset_lem_154 S hg
  exact dist_le_lem_2 (aux_lem_10803.1 (mem S') _ conj) (eq_of_subgroup_lem_2 h comm (aux_lem_10803.1 hp s aux_sym_10934))

theorem of_finset_lem_94 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty)
    (I I' : Finset aux_sym_247) (p : X) (hp : p ∈ MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 I')) X) :
    proj (MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 I)) X) p =
      proj (MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 (I ∩ I'))) X) p := by
  have small : aux_decl_759 X (aux_sym_3124 (I ∩ I')) ⊆ aux_decl_759 X (aux_sym_3124 I) :=
    subset_of_subgroup_lem_2 (aux_le_lem_5082 (aux_le_lem_6321 Finset.inter_subset_left))
  have aux_sym_9646 : aux_decl_759 X (aux_sym_3124 I) ⊆ ⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X :=
    Set.subset_iInter fun S => subset_of_subgroup_lem_2 (le_of_finset_lem_126 S)
  have cc := AuxNs2133.i_inter_lem (fun S => aux_lem_29839 h (aux_decl_445 I I' S)) ((aux_lem_29839 h _).ne.mono aux_sym_9646)
  have mem := i_inter_mem_of_finset_lem_2 (I := I) h hp
  rw [aux_eq_lem_4651 (aux_lem_29839 h _) cc aux_sym_9646 (small mem),
    aux_eq_lem_4651 (aux_lem_29839 h _) cc (small.trans aux_sym_9646) mem]
theorem aux_lem_1412 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (Z : aux_sym_384 aux_sym_247) : AuxNs2133 (aux_decl_759 X Z) :=
  aux_lem_29839 h _
omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
theorem aux_subset_lem_74 {Z Z' : aux_sym_384 aux_sym_247} (h : Z ≤ Z') : aux_decl_759 X Z' ⊆ aux_decl_759 X Z := subset_of_subgroup_lem_2 (aux_le_lem_5082 h)
omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
theorem aux_eq_lem_1435 : aux_decl_759 X (aux_sym_3124 ∅) = MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X :=
  Set.ext fun _ => ⟨fun H g => H ⟨g, fun _ => funext fun n => absurd n.2 (Finset.notMem_empty _)⟩, fun H g => H g.1⟩
theorem eq_of_finset_lem_433 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (I I' : Finset aux_sym_247) :
    aux_decl_759 X (aux_sym_3124 I) ∩ aux_decl_759 X (aux_sym_3124 I') = aux_decl_759 X (aux_sym_3124 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p hp => ?_) (Set.subset_inter
    (aux_subset_lem_74 (aux_le_lem_6321 Finset.inter_subset_left)) (aux_subset_lem_74 (aux_le_lem_6321 Finset.inter_subset_right)))
  rw [← aux_eq_lem_16652 (aux_lem_1412 h _) hp.1, of_finset_lem_94 h I I' p hp.2]
  exact aux_sym_5184 (aux_lem_1412 h _) p
theorem dist_le_of_finset_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (I I' : Finset aux_sym_247) (p : X) :
    dist p (proj (aux_decl_759 X (aux_sym_3124 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (aux_decl_759 X (aux_sym_3124 I)) p) ^ 2 + dist p (proj (aux_decl_759 X (aux_sym_3124 I')) p) ^ 2 :=
  dist_le_of_finset_lem_11 (K := fun I => aux_decl_759 X (aux_sym_3124 I))
    ⟨fun _ => aux_lem_1412 h _, eq_of_finset_lem_433 h,
      fun S T y hy => (of_finset_lem_94 h S T y hy).symm ▸ aux_sym_5184 (aux_lem_1412 h _) y⟩ p I I'
theorem dist_le_lem_135 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (Z : aux_sym_384 aux_sym_247) (p : X) (r : ℝ)
    (hr : ∀ g ∈ aux_sym_472 Z, dist (g • p) p ≤ r) : dist p (proj (aux_decl_759 X Z) p) ≤ r := by
  have : IsIsometricSMul (aux_sym_472 Z) X := ⟨fun g => isometry_smul X g.1⟩
  obtain ⟨y, hy, hd⟩ := aux_lem_31132 (G := aux_sym_472 Z) p r fun g => hr g.1 g.2
  exact (dist_le_lem_261 (aux_lem_1412 h Z) p hy).trans (dist_comm y p ▸ hd)

end aux_sym_4249
