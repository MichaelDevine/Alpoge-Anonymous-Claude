module
public import Proofs.General.AuxModule46
public import Proofs.Measure.MeasureSubgroupFilter6
import Proofs.Finset.SubgroupFinset3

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
    p ∈ MulAction.fixedPoints H X ↔ ∀ g ∈ H, g • p = p :=
  ⟨fun hp g hg => hp ⟨g, hg⟩, fun hp g => hp g g.2⟩
omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
private theorem subset_of_subgroup_lem_2 {H H' : Subgroup (aux_sym_4202 aux_sym_247)} (h : H ≤ H') :
    MulAction.fixedPoints H' X ⊆ MulAction.fixedPoints H X :=
  fun _ hp => aux_lem_10803.2 fun g hg => aux_lem_10803.1 hp g (h hg)
private theorem aux_lem_29839 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (H : Subgroup (aux_sym_4202 aux_sym_247)) :
    AuxNs2133 (MulAction.fixedPoints H X) := by
  have : IsIsometricSMul H X := ⟨fun g => isometry_smul X (g : aux_sym_4202 aux_sym_247)⟩
  exact aux_lem_21884 (let ⟨x, hx⟩ := h; ⟨x, aux_lem_10803.2 fun g _ => hx g⟩)
private theorem aux_eq_lem_8886 {K K' : Set X} (hK : AuxNs2133 K) (g : aux_sym_4202 aux_sym_247) (e : ∀ y, g • y ∈ K' ↔ y ∈ K)
    (p : X) : proj K' (g • p) = g • proj K p := by
  rw [aux_eq_lem_3332 (isometry_smul X g) hK p]
  congr 1
  ext y
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, ← e, smul_inv_smul]
private theorem eq_of_subgroup_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) {H : Subgroup (aux_sym_4202 aux_sym_247)}
    {s : aux_sym_4202 aux_sym_247} (comm : ∀ g ∈ H, s * g = g * s) {p : X} (hp : s • p = p) :
    s • proj (MulAction.fixedPoints H X) p = proj (MulAction.fixedPoints H X) p := by
  have e : ∀ y, s • y ∈ MulAction.fixedPoints H X ↔ y ∈ MulAction.fixedPoints H X := fun y => by
    simp only [aux_lem_10803]
    exact ⟨fun hy g hg => smul_left_cancel s (by rw [← mul_smul, comm g hg, mul_smul, hy g hg]),
      fun hy g hg => by rw [← mul_smul, ← comm g hg, mul_smul, hy g hg]⟩
  rw [← aux_eq_lem_8886 (aux_lem_29839 h H) s e p, hp]
omit [AuxNs355 X] in
private theorem dist_le_lem_2 {g s : aux_sym_4202 aux_sym_247} {q q'' : X} (hq : (s * g * s⁻¹) • q = q) (hs : s • q'' = q'') :
    dist (g • q) q ≤ 4 * dist q'' q := by
  have h1 := dist_triangle (s • q) (s • q'') q
  have h2 := dist_triangle ((s * g * s⁻¹) • s • q) ((s * g * s⁻¹) • q) (s • q)
  rw [_root_.dist_smul, hs, dist_comm q] at h1
  rw [_root_.dist_smul, hq, ← mul_smul, inv_mul_cancel_right, mul_smul, _root_.dist_smul, dist_comm q] at h2
  linarith
private theorem i_inter_mem_of_finset_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) {I I' : Finset aux_sym_247} {p : X}
    (hp : p ∈ aux_decl_759 X (aux_sym_3124 I')) :
    proj (⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X) p ∈ aux_decl_759 X (aux_sym_3124 (I ∩ I')) := by
  have ne : (⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X).Nonempty :=
    let ⟨x, hx⟩ := h; ⟨x, Set.mem_iInter.2 fun S => aux_lem_10803.2 fun g _ => hx g⟩
  have hq := aux_sym_5184 (AuxNs2133.i_inter_lem (fun S => aux_lem_29839 h _) ne) p
  have lim := (tendsto_iff_dist_tendsto_zero.1
    (tendsto_nhds_lem_21 (fun S => aux_lem_29839 h _) (fun _ _ hST => subset_of_subgroup_lem_2 (aux_mono_lem_114 hST)) ne p)).const_mul (4 : ℝ)
  rw [mul_zero] at lim
  refine aux_lem_10803.2 fun g hg => dist_le_zero.1 (ge_of_tendsto' lim fun S => ?_)
  obtain ⟨s, hs, comm, S', hS'⟩ := eq_of_finset_lem_154 S hg
  exact dist_le_lem_2 (aux_lem_10803.1 (Set.mem_iInter.1 hq S') _ hS')
    (eq_of_subgroup_lem_2 h comm (aux_lem_10803.1 hp s hs))
theorem of_finset_lem_94 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty)
    (I I' : Finset aux_sym_247) (p : X) (hp : p ∈ MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 I')) X) :
    proj (MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 I)) X) p =
      proj (MulAction.fixedPoints (aux_sym_472 (aux_sym_3124 (I ∩ I'))) X) p := by
  have aux_sym_7472 := i_inter_mem_of_finset_lem_2 (I := I) h hp
  have h_step_22377 : aux_decl_759 X (aux_sym_3124 (I ∩ I')) ⊆ ⋂ S, MulAction.fixedPoints (aux_decl_445 I I' S) X :=
    Set.subset_iInter fun S => subset_of_subgroup_lem_2 inf_le_left
  have hK := AuxNs2133.i_inter_lem (fun S => aux_lem_29839 h _) ⟨_, h_step_22377 aux_sym_7472⟩
  exact (aux_eq_lem_4651 (aux_lem_29839 h _) hK (Set.subset_iInter fun S => subset_of_subgroup_lem_2 (le_of_finset_lem_126 S))
    (subset_of_subgroup_lem_2 (aux_le_lem_5082 (aux_le_lem_6321 Finset.inter_subset_left)) aux_sym_7472)).trans
    (aux_eq_lem_4651 (aux_lem_29839 h _) hK h_step_22377 aux_sym_7472).symm
theorem aux_lem_1412 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (Z : aux_sym_384 aux_sym_247) : AuxNs2133 (aux_decl_759 X Z) :=
  aux_lem_29839 h (aux_sym_472 Z)
omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
theorem aux_subset_lem_74 {Z Z' : aux_sym_384 aux_sym_247} (h : Z ≤ Z') : aux_decl_759 X Z' ⊆ aux_decl_759 X Z := subset_of_subgroup_lem_2 (aux_le_lem_5082 h)
omit [MetricSpace X] [AuxNs355 X] [IsIsometricSMul (aux_sym_4202 aux_sym_247) X] in
theorem aux_eq_lem_1435 : aux_decl_759 X (aux_sym_3124 ∅) = MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X :=
  Set.ext fun _ => ⟨fun hp g => hp ⟨g, fun _ => funext fun n => (Finset.notMem_empty _ n.2).elim⟩,
    fun hp => aux_lem_10803.2 fun g _ => hp g⟩
theorem eq_of_finset_lem_433 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (I I' : Finset aux_sym_247) :
    aux_decl_759 X (aux_sym_3124 I) ∩ aux_decl_759 X (aux_sym_3124 I') = aux_decl_759 X (aux_sym_3124 (I ∩ I')) := by
  refine Set.Subset.antisymm (fun p ⟨h1, h2⟩ => ?_) (Set.subset_inter
    (aux_subset_lem_74 (aux_le_lem_6321 Finset.inter_subset_left)) (aux_subset_lem_74 (aux_le_lem_6321 Finset.inter_subset_right)))
  rw [← aux_eq_lem_16652 (aux_lem_1412 h (aux_sym_3124 I)) h1, of_finset_lem_94 h I I' p h2]
  exact aux_sym_5184 (aux_lem_1412 h _) p
theorem dist_le_of_finset_lem_2 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (I I' : Finset aux_sym_247) (p : X) :
    dist p (proj (aux_decl_759 X (aux_sym_3124 (I ∩ I'))) p) ^ 2 ≤
      dist p (proj (aux_decl_759 X (aux_sym_3124 I)) p) ^ 2 + dist p (proj (aux_decl_759 X (aux_sym_3124 I')) p) ^ 2 := by
  have hb := aux_sym_5184 (aux_lem_1412 h (aux_sym_3124 (I ∩ I'))) (proj (aux_decl_759 X (aux_sym_3124 I')) p)
  rw [← of_finset_lem_94 h I I' _ (aux_sym_5184 (aux_lem_1412 h _) p)] at hb
  exact (pow_le_pow_left₀ dist_nonneg (dist_le_lem_261 (aux_lem_1412 h _) p hb) 2).trans
    (dist_le_lem_324 (aux_lem_1412 h (aux_sym_3124 I)) p _)
theorem dist_le_lem_135 (h : (MulAction.fixedPoints (aux_sym_4202 aux_sym_247) X).Nonempty) (Z : aux_sym_384 aux_sym_247) (p : X) (r : ℝ)
    (hr : ∀ g ∈ aux_sym_472 Z, dist (g • p) p ≤ r) : dist p (proj (aux_decl_759 X Z) p) ≤ r := by
  have : IsIsometricSMul (aux_sym_472 Z) X := ⟨fun g => isometry_smul X (g : aux_sym_4202 aux_sym_247)⟩
  obtain ⟨q, hq, hd⟩ := aux_lem_31132 (G := aux_sym_472 Z) p r fun g => hr g g.2
  exact (dist_le_lem_261 (aux_lem_1412 h Z) p hq).trans ((dist_comm p q).trans_le hd)

end aux_sym_4249
