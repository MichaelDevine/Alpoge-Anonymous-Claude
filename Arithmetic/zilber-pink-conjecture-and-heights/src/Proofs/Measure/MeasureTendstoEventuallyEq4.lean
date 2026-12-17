module

public import Proofs.Measure.MeasureTendstoEventuallyDefs4
public import Proofs.Measure.MeasureTendstoNhdsLe6
import Proofs.Topology.TendstoNhdsFilter32

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, AuxNs355 (X i)] (o : ∀ i, X i) (s : I → ℝ) : AuxNs355 (aux_sym_8508 𝒰 X o s) :=
  AuxNs4383.aux_lem_19061
namespace aux_sym_8508
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem aux_lem_12589 (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : aux_sym_8508 𝒰 X o s → aux_sym_8508 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : AuxNs5997 𝒰 X o s) (y : AuxNs5997 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, aux_sym_1068⟩ := AuxNs4383.eventually_filter_eq_of_dist_lem f K hf' ho
  exact ⟨F, hF, fun x y hxy => aux_sym_1068 x y (Eventually.of_forall hxy)⟩
theorem aux_eq_lem_7311 [∀ i, AuxNs355 (X i)] (x y z : AuxNs5997 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = AuxNs355.aux_sym_3431 (x.val i) (y.val i) t) :
    AuxNs355.aux_sym_3431 (mk x) (mk y) t = mk z :=
  (AuxNs4383.eq_of_dist_lem_6 ht fun p => AuxNs4383.dist_le_lem_27 x y z ht h p).symm
theorem aux_sym_11 : Function.Surjective (mk : AuxNs5997 𝒰 X o s → aux_sym_8508 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_nhds_lem_268 (x y : AuxNs5997 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  AuxNs4383.tendsto_nhds_lem_268 x y
theorem aux_lem_77 {x y : AuxNs5997 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  AuxNs4383.aux_lem_77
theorem aux_eq_lem_217 {x y : AuxNs5997 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  AuxNs4383.aux_eq_lem_217 h
theorem eventually_filter_eq_of_dist_lem {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : aux_sym_8508 𝒰 X o s → aux_sym_8508 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : AuxNs5997 𝒰 X o s, ∃ y : AuxNs5997 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : AuxNs5997 𝒰 X o s) (y : AuxNs5997 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  AuxNs4383.eventually_filter_eq_of_dist_lem f K hf ho
theorem aux_lem_28189 [∀ i, AuxNs355 (X i)] (x y : AuxNs5997 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : AuxNs5997 𝒰 X o s, ∀ i, z.val i = AuxNs355.aux_sym_3431 (x.val i) (y.val i) t :=
  AuxNs4383.aux_lem_28189 x y ht
end aux_sym_8508

end aux_sym_4249
