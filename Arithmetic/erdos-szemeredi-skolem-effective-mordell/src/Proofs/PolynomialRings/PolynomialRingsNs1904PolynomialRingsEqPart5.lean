module
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRings1412
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsLePart2
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRings420

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.AbelianHeights Fintype
open scoped Nat TensorProduct

theorem polynomial_rings_eq_lem_3270 : IsWittSubspaceEqPred344 := by
  intro G G' h_step_hyp_40434 hT matrix_linear_le_lem_2438 g M s T h_step_hyp_58940 hs
  obtain ⟨N, F, hN₀, h_supp_mem_hyp_60, h_step_hyp_23802, hrank, sumDef_264, hcard, h_step_hyp_46074, ⟨hF⟩⟩ := matrix_linear_le_lem_2438 g M s T h_step_hyp_58940 hs
  obtain ⟨hg2, -⟩ := h_step_hyp_58940
  have hg : 0 < g := by omega
  have hN : 0 < N := Nat.pos_of_dvd_of_pos h_supp_mem_hyp_60 (Nat.factorial_pos _)
  have hgs : g ≤ s := by have := hs.level; omega
  have hb := polynomial_rings_le_lem_504 h_step_hyp_40434 hgs h_supp_mem_hyp_60 h_step_hyp_23802 hrank sumDef_264 hN₀
  refine ⟨_, hb.1, ?_⟩
  have hA := polynomial_rings_prop_lem_1412 h_step_hyp_40434.1 hT T hs hg hN hN₀ h_supp_mem_hyp_60 hF h_step_hyp_46074 hcard
  have hη : card T.cone.η ≤ s := by
    obtain ⟨_, _, _, _, sumDef_588⟩ := hs.sized
    have := sumDef_588.2.1
    simp only [Fintype.card_sum] at this
    omega
  have hc : T.cone.IsMvpolyPolyNatDegExistsPred12 (s * s) := by
    obtain ⟨f, hf, -, hq, -⟩ := hs.artin_galois_iff_of_mvpoly_poly_lem_72
    refine ExplicitInequalities.polynomial_rings_prop_of_mvpoly_poly_lem_288 hη fun y => ?_
    obtain ⟨q, hqm, hqb, h_step_hyp_25696⟩ := hq y
    refine ⟨q, hqm, hqb.1, ?_⟩
    exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1) h_step_hyp_25696
  exact ExplicitInequalities.linear_recurrence_prop_lem_182 (fun _ => hb.2) (ExplicitInequalities.polynomial_rings_eq_lem_7162 hg hA hc le_rfl)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
