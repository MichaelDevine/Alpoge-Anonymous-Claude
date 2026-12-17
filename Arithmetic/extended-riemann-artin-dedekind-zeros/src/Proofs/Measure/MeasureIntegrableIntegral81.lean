module

public import Proofs.Measure.MeasureIntegrableIntegralEqZero9

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace aux_sym_4249
namespace AuxNs423
open AuxNs3889
variable {L : Type*} [Lattice L] [AuxNs3889 L]

private theorem integrable_lem_5 (F H : AuxNs423 L) :
    IntegrableOn (fun β => val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (aux_sym_3447 F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrable_lem_15 F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : AuxNs3889.shift β (AuxNs3889.shift (-β) H.pt) = H.pt := by
    simpa using aux_eq_lem_9899 (-β) H.pt
  simp only [aux_sym_3447]
  rw [← aux_eq_lem_7064 β F.pt, e, AuxStruct315.rel, inf_comm]

private theorem integrable_lem_57 (F H : AuxNs423 L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ AuxNs3889.shift β F.pt)) (Ioi 0) :=
  integrable_lem_15 H F

theorem integral_dist_lt_lem (F H H' : AuxNs423 L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (AuxNs3889.shift β F.pt) - val (H'.pt ⊓ AuxNs3889.shift β F.pt)) -
      (val (AuxNs3889.shift β F.pt) - val (H.pt ⊓ AuxNs3889.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ AuxNs3889.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ AuxNs3889.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((integrable_lem_5 F H').sub (integrable_lem_5 F H)).congr_fun lo.symm
    measurableSet_Iic
  have h_step_27446 := ((integrable_lem_57 F H').sub (integrable_lem_57 F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL h_step_27446, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (integrable_lem_5 F H') (integrable_lem_5 F H),
    integral_sub (integrable_lem_57 F H') (integrable_lem_57 F H)]
  have e := integral_dist_lem_2 F H
  have e' := integral_dist_lem_2 F H'
  linarith

end AuxNs423
end aux_sym_4249
