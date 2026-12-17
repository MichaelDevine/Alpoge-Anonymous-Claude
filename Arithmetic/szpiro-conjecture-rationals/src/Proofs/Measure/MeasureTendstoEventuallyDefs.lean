module

public import Proofs.Measure.MeasureTendstoEventually12
public import Proofs.Measure.MeasureFilterDistLe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

structure AuxNs5997 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace AuxNs5997
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def distDef_19 (x y : AuxNs5997 𝒰 X o s) : ℝ := aux_sym_10758 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_nhds_lem_74 (x y : AuxNs5997 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (distDef_19 x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_nhds_lem_109 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem aux_eq_zero_lem_509 (x : AuxNs5997 𝒰 X o s) : distDef_19 x x = 0 := by simp [distDef_19]
theorem aux_eq_lem_12830 (x y : AuxNs5997 𝒰 X o s) : distDef_19 x y = distDef_19 y x := by simp only [distDef_19, dist_comm]
theorem aux_le_lem_3218 (x y z : AuxNs5997 𝒰 X o s) : distDef_19 x z ≤ distDef_19 x y + distDef_19 y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_nhds_lem_74 x z) ((tendsto_nhds_lem_74 x y).add (tendsto_nhds_lem_74 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end AuxNs5997
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (AuxNs5997 𝒰 X o s) where
  dist x y := aux_sym_10758 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := AuxNs5997.aux_eq_zero_lem_509
  dist_comm := AuxNs5997.aux_eq_lem_12830
  dist_triangle := AuxNs5997.aux_le_lem_3218
abbrev aux_sym_8508 {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (AuxNs5997 𝒰 X o s)
namespace aux_sym_8508
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : AuxNs5997 𝒰 X o s) : aux_sym_8508 𝒰 X o s := SeparationQuotient.mk x
theorem dist_eq_lem_2 (x y : AuxNs5997 𝒰 X o s) :
    dist (mk x) (mk y) = aux_sym_10758 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end aux_sym_8508

end aux_sym_4249
