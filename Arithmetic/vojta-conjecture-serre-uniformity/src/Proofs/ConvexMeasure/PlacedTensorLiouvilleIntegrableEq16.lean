module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart30

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace PlacedTensorLiouville
namespace Chain2
open ConvexMeasureNs1242
variable {L : Type*} [Lattice L] [ConvexMeasureNs1242 L]

private theorem integrable_eq_lem_16 (F H : Chain2 L) :
    IntegrableOn (fun β => val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (coeffAbsSumDef F H) (Ioi (-0)) := by rw [neg_zero]; exact integrable_eq_lem_38 F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : ConvexMeasureNs1242.shift β (ConvexMeasureNs1242.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, convex_measure_eq_lem_4136]
  dsimp only
  rw [coeffAbsSumDef, ← convex_measure_le_lem_1800 β, back, ConvexMeasureNs2062.rel, inf_comm]

theorem integral_lt_lem_12 (F H H' : Chain2 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : Chain2 L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) (Ioi 0) :=
    fun H => integrable_eq_lem_38 H F
  have e₁ : EqOn (fun β => (val (ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) -
      (val (ConvexMeasureNs1242.shift β F.pt) - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)))
      (fun β => val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt)))
      (fun β => val (H.pt ⊓ ConvexMeasureNs1242.shift β F.pt) - val (H'.pt ⊓ ConvexMeasureNs1242.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrable_eq_lem_16 F H').sub (integrable_eq_lem_16 F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrable_eq_lem_16 F H') (integrable_eq_lem_16 F H), integral_sub (high H') (high H), sub_div,
    integral_eq_lem_338, integral_eq_lem_338]
  ring

end Chain2
end PlacedTensorLiouville
