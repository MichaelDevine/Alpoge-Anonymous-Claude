module
public import Proofs.MvPolynomial.MvpolyPolyIdeal15
public import Proofs.MvPolynomial.MvpolyLe
public import Proofs.MvPolynomial.MvpolyPolyComputable

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat TensorProduct

theorem aux_lem_14791 : auxDef_2929 := by
  intro G G' h_step_35702 hT aux_sym_10797 g M s T h_step_52168 hs
  obtain ⟨N, F, hN₀, h_step_38299, h_step_21078, hrank, aux_sym_4336, hcard, h_step_40667, ⟨hF⟩⟩ := aux_sym_10797 g M s T h_step_52168 hs
  obtain ⟨hg2, -⟩ := h_step_52168
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_step_38299 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := aux_le_lem_2769 h_step_35702 hgs h_step_38299 h_step_21078 hrank aux_sym_4336 hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := of_card_lem_70 h_step_35702.1 hT T hs hg hN hN₀ h_step_38299 hF h_step_40667 hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, aux_sym_9871⟩ := hs.sized
    have := aux_sym_9871.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.mvpolyPolyEvalDef_13 (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.aux_sym_10633
    refine AuxNs3439.of_mvpoly_poly_lem_24 hη fun y => ?_
    obtain ⟨q, hqm, hqb, h_step_22709⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) h_step_22709
  exact AuxNs3439.aux_lem_31401 (fun _ => hb.2) (AuxNs3439.aux_lem_32054 hg hA hc le_rfl)

end aux_sym_5167.aux_sym_6953.AuxNs5683
