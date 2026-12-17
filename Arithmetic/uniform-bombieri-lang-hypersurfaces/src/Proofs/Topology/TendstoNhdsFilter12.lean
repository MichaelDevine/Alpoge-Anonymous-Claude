module

public import Proofs.Topology.EventuallyFilterDistLe
public import Proofs.Topology.FilterDistEnnrealEq
public import Proofs.Measure.MeasureTendstoNhdsLe4

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4383
open aux_sym_8508 AuxNs355
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, AuxNs355 (X i)]

omit [∀ i, AuxNs355 (X i)] in
theorem tendsto_nhds_lem_69 (x y : AuxNs5997 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendsto_nhds_lem_268 x y).pow 2

theorem aux_lem_28189 (x y : AuxNs5997 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : AuxNs5997 𝒰 X o s, ∀ i, z.val i = aux_sym_3431 (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => aux_sym_3431 (x.val i) (y.val i) t,
    eventually_filter_le_lem_46 x ((eventually_filter_le_lem_17 x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist_eq_lem_81 _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem dist_le_lem_27 (x y z : AuxNs5997 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = aux_sym_3431 (x.val i) (y.val i) t) (p : aux_sym_8508 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_69 w z) ((((tendsto_nhds_lem_69 w x).const_mul (1 - t)).add
    ((tendsto_nhds_lem_69 w y).const_mul t)).sub ((tendsto_nhds_lem_69 x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (dist_le_lem_306 (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem aux_lem_19061 : AuxNs355 (aux_sym_8508 𝒰 X o s) where
  toCompleteSpace := aux_lem_13657
  fld_1023 p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := aux_lem_28189 x y ht
    exact ⟨mk z, fun w => (dist_le_lem_27 x y z ht hz w).trans_eq (by ring)⟩

end aux_sym_4249.AuxNs4383
