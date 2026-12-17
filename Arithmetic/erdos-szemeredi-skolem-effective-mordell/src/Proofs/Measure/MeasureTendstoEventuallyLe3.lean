module

public import Proofs.Measure.MeasureTendstoEventuallyEq2
public import Proofs.Measure.MeasureFilterContinuousEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_8508
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, aux_sym_10020 (X i)] {s : I → ℝ}
theorem eventually_filter_le_of_nnreal_lem (a : ℝ≥0) (x : AuxNs5997 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := aux_sym_10020.aux_eq_lem_14871 a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def nnrealDef_26 (a : ℝ≥0) (x : AuxNs5997 𝒰 X (fun _ => 0) s) : AuxNs5997 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, eventually_filter_le_of_nnreal_lem a x⟩
private theorem dist_eq_of_nnreal_lem_14 (a : ℝ≥0) (x y : AuxNs5997 𝒰 X (fun _ => 0) s) :
    dist (mk (nnrealDef_26 a x)) (mk (nnrealDef_26 a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendsto_nhds_lem_268 _ _) (((tendsto_nhds_lem_268 x y).const_mul (a : ℝ)).congr fun i => by
    simp only [nnrealDef_26, aux_sym_10020.dist_eq_of_nnreal_lem]; ring)
theorem eq_of_nnreal_lem_139 (a : ℝ≥0) (x y : AuxNs5997 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (nnrealDef_26 a x) = mk (nnrealDef_26 a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [dist_eq_of_nnreal_lem_14, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : aux_sym_8508 𝒰 X (fun _ => 0) s → aux_sym_8508 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (nnrealDef_26 a x)) (eq_of_nnreal_lem_139 a)
def aux_sym_256 : aux_sym_8508 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem aux_eq_lem_8059 (x : aux_sym_8508 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := aux_sym_11 x
  exact aux_eq_lem_217 (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem eq_of_nnreal_lem_7 (a b : ℝ≥0) (x : aux_sym_8508 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := aux_sym_11 x
  exact aux_eq_lem_217 (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : aux_sym_8508 𝒰 X (fun _ => 0) s) : smul 0 x = aux_sym_256 := by
  obtain ⟨x, rfl⟩ := aux_sym_11 x
  exact aux_eq_lem_217 (.of_forall fun i => aux_sym_10020.nnreal_eq_zero_lem_2 (x.val i))
theorem aux_sym_9889 (a : ℝ≥0) (x y : aux_sym_8508 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := aux_sym_11 x
  obtain ⟨y, rfl⟩ := aux_sym_11 y
  exact dist_eq_of_nnreal_lem_14 a x y
theorem dist_eq_of_nnreal_lem_17 (a b : ℝ≥0) (x : aux_sym_8508 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x aux_sym_256 := by
  obtain ⟨x, rfl⟩ := aux_sym_11 x
  exact tendsto_nhds_unique (tendsto_nhds_lem_268 (nnrealDef_26 a x) (nnrealDef_26 b x))
    (((tendsto_nhds_lem_268 x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [nnrealDef_26, aux_sym_10020.dist_nnreal_fld]; ring)
end aux_sym_8508
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, aux_sym_10020 (X i)]
    (s : I → ℝ) : aux_sym_10020 (aux_sym_8508 𝒰 X (fun _ => 0) s) where
  zero := aux_sym_8508.aux_sym_256
  smul := aux_sym_8508.smul
  one_smul := aux_sym_8508.aux_eq_lem_8059
  mul_smul := aux_sym_8508.eq_of_nnreal_lem_7
  zero_smul' := aux_sym_8508.zero_smul'
  aux_sym_9889 := aux_sym_8508.aux_sym_9889
  dist_nnreal_fld := aux_sym_8508.dist_eq_of_nnreal_lem_17
namespace aux_sym_8508
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, aux_sym_10020 (X i)] {s : I → ℝ}
open aux_sym_10020
theorem aux_eq_lem_191 (a : ℝ≥0) (x : AuxNs5997 𝒰 X (fun _ => 0) s) : a • mk x = mk (nnrealDef_26 a x) := rfl
theorem aux_eq_lem_274 : (0 : aux_sym_8508 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendsto_nhds_lem_254 (x : AuxNs5997 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * aux_sym_2804 (x.val i)) 𝒰 (𝓝 (aux_sym_2804 (mk x))) := tendsto_nhds_lem_268 x ⟨fun _ => 0, 0, by simp⟩
theorem tendsto_nhds_lem_260 (x y : AuxNs5997 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * aux_sym_6129 (x.val i) (y.val i)) 𝒰 (𝓝 (aux_sym_6129 (mk x) (mk y))) := by
  refine (((((tendsto_nhds_lem_254 x).pow 2).add ((tendsto_nhds_lem_254 y).pow 2)).sub ((tendsto_nhds_lem_268 x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [aux_sym_6129, mul_pow, sq_abs]
  ring
theorem aux_eq_lem_15624 [∀ i, AuxNs355 (X i)] (x y : AuxNs5997 𝒰 X (fun _ => 0) s) :
    ∃ z : AuxNs5997 𝒰 X (fun _ => 0) s, (∀ i, z.val i = x.val i ⊞₂ y.val i) ∧ mk x ⊞₂ mk y = mk z := by
  obtain ⟨m, hm⟩ := aux_lem_28189 x y (t := 1 / 2) (by norm_num)
  refine ⟨nnrealDef_26 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, AuxNs355.mid, aux_eq_lem_7311 x y m (by norm_num) hm, aux_eq_lem_191]
end aux_sym_8508

end aux_sym_4249
