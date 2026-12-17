module

public import Proofs.Topology.EventuallyFilterDistLe5
public import Proofs.Topology.FilterDistEnnrealEq2
public import Proofs.Measure.MeasureTendstoNhdsLe6

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4383
open aux_sym_8508 AuxNs355
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, AuxNs355 (X i)]

omit [∀ i, AuxNs355 (X i)] in
theorem tendsto_nhds_lem_69 (x y : AuxNs5997 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((tendsto_nhds_lem_268 x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem aux_lem_28189 (x y : AuxNs5997 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : AuxNs5997 𝒰 X o s, ∀ i, z.val i = aux_sym_3431 (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => aux_sym_3431 (x.val i) (y.val i) t,
    eventually_filter_le_lem_46 x (D := dist (mk x) (mk y) + 1) ((eventually_filter_le_lem_17 x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, dist_eq_lem_81 _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem dist_le_lem_27 (x y z : AuxNs5997 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = aux_sym_3431 (x.val i) (y.val i) t) (p : aux_sym_8508 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : AuxNs5997 𝒰 X o s, aux_sym_8508.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_69 w z)
    ((((tendsto_nhds_lem_69 w x).const_mul (1 - t)).add ((tendsto_nhds_lem_69 w y).const_mul t)).sub
      ((tendsto_nhds_lem_69 x y).const_mul (t * (1 - t)))) fun i => ?_
  have aux_sym_7077 := dist_le_lem_306 (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at aux_sym_7077
  have := mul_le_mul_of_nonneg_left aux_sym_7077 (sq_nonneg (s i))
  linarith

theorem aux_lem_19061 : AuxNs355 (aux_sym_8508 𝒰 X o s) := by
  refine { toCompleteSpace := aux_lem_13657, fld_1023 := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : AuxNs5997 𝒰 X o s, aux_sym_8508.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : AuxNs5997 𝒰 X o s, aux_sym_8508.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := aux_lem_28189 x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := dist_le_lem_27 x y z ht hz p
  linarith

end aux_sym_4249.AuxNs4383
