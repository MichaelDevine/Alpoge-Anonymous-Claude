module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero5

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L]

private theorem integrable_lem_5 (F H : AuxNs423 L) :
    IntegrableOn (fun β => val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt)) (Iic 0) := by
  have h : IntegrableOn (aux_sym_3447 F H) (Ioi (-0)) := by rw [neg_zero]; exact integrable_lem_15 F H
  refine (integrableOn_Iic_iff_integrableOn_Iio).2 (h.comp_neg_Iio.congr_fun (fun β _ => ?_) measurableSet_Iio)
  have back : AuxNs3889.shift β (AuxNs3889.shift (-β) H.pt) = H.pt := by
    rw [← shift_add, add_neg_cancel, aux_lem_18303]
  dsimp only
  rw [aux_sym_3447, ← aux_eq_lem_7064 β, back, AuxStruct315.rel, inf_comm]

theorem integral_dist_lt_lem (F H H' : AuxNs423 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  have high : ∀ H : AuxNs423 L, IntegrableOn (fun β => val H.pt - val (H.pt ⊓ AuxNs3889.shift β F.pt)) (Ioi 0) :=
    fun H => integrable_lem_15 H F
  have e₁ : EqOn (fun β => (val (AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt)) -
      (val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt)))
      (fun β => val (H.pt ⊓ AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Iic 0) := fun β hβ => by
    simp only [ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have e₂ : EqOn (fun β => (val H'.pt - val (H'.pt ⊓ AuxNs3889.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ AuxNs3889.shift β F.pt)))
      (fun β => val (H.pt ⊓ AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt) -
        if 0 < β then val H.pt - val H'.pt else 0) (Ioi 0) := fun β hβ => by
    simp only [ite_eq_left (mem_Ioi.1 hβ)]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi
      (((integrable_lem_5 F H').sub (integrable_lem_5 F H)).congr_fun e₁ measurableSet_Iic)
      (((high H').sub (high H)).congr_fun e₂ measurableSet_Ioi),
    ← setIntegral_congr_fun measurableSet_Iic e₁, ← setIntegral_congr_fun measurableSet_Ioi e₂,
    integral_sub (integrable_lem_5 F H') (integrable_lem_5 F H), integral_sub (high H') (high H), sub_div,
    integral_dist_lem_2, integral_dist_lem_2]
  ring

end AuxNs423
end aux_sym_4249
