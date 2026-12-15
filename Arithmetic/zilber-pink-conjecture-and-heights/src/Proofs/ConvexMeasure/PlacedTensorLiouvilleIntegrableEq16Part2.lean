module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart74

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

private theorem integrable_eq_lem_16 (F H : Chain2 L) :
    IntegrableOn (fun β => val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (coeffAbsSumDef F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrable_eq_lem_38 F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : ConvexMeasureNs1242.shift β (ConvexMeasureNs1242.shift (-β) H.pt) = H.pt := by
    simpa using convex_measure_eq_lem_4456 (-β) H.pt
  simp only [coeffAbsSumDef]
  rw [← convex_measure_le_lem_1800 β F.pt, e, ConvexMeasureNs2062.rel, inf_comm]

private theorem integrable_eq_lem_146 (F H : Chain2 L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) (Ioi 0) :=
  integrable_eq_lem_38 H F

theorem integral_lt_lem_12 (F H H' : Chain2 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) -
      (val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((integrable_eq_lem_16 F H').sub (integrable_eq_lem_16 F H)).congr_fun lo.symm
    measurableSet_Iic
  have h_eq_hyp_4734 := ((integrable_eq_lem_146 F H').sub (integrable_eq_lem_146 F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL h_eq_hyp_4734, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (integrable_eq_lem_16 F H') (integrable_eq_lem_16 F H),
    integral_sub (integrable_eq_lem_146 F H') (integrable_eq_lem_146 F H)]
  have e := integral_eq_lem_338 F H
  have e' := integral_eq_lem_338 F H'
  linarith

end Chain2
end PlacedTensorLiouville
