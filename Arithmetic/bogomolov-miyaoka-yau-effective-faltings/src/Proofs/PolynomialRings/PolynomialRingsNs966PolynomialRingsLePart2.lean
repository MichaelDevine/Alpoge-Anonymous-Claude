import Proofs.CombinatoricsGraph.MatrixLinearNs110ProdMem338
import Proofs.CoreArithmetic.MatrixLinearNs110MvpolyPolyEq
import Proofs.CombinatoricsGraph.MatrixLinearNs110MvpolyPolyCoeff
import Proofs.ArtinGalois.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLePart2
import Proofs.WittSubspace.MatrixLinearNs110CoreArithmeticLe
import Proofs.CombinatoricsGraph.MatrixLinearNs110CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEq
import Proofs.PolynomialRings.MatrixLinearNs110InjProdExists
import Proofs.CombinatoricsGraph.MatrixLinearNs110InjProdExists
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsEqPart2
import Proofs.PolynomialRings.MatrixLinearNs110CoeffNatDeg
import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticLe
import Proofs.CoreArithmetic.MatrixLinearNs110DerivProdMem
import Proofs.ArtinGalois.MatrixLinearNs110IdealNormIdeal
import Proofs.WittSubspace.MatrixLinearNs110WittSubspaceIff
import Proofs.PolynomialRings.MatrixLinearNs110PolynomialRingsIff
import Proofs.WittSubspace.MatrixLinearNs110SumLeFin
import Proofs.ArtinGalois.MatrixLinearNs110LePrimeSpectrum
import Proofs.CoreArithmetic.CurvesWittSubspaceLe
import Proofs.PolynomialRings.CurvesMvpolyPolyCard
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart58
import Proofs.WittSubspace.PolynomialRingsNs966WittSubspaceNs38

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966

open NumberField Height Module Polynomial Arithmetic2.V.EffectiveForm
open MatrixLinearNs110

lemma polynomial_rings_le_lem_896 (d : ℕ) : ((d : ℝ) + 1) ^ (d + 1) ≤ convexMeasureDef_696 d := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : (d + 1) ^ (d + 1) ≤ 2 ^ (d + 2) ^ 3 :=
    calc (d + 1) ^ (d + 1) ≤ (2 ^ d) ^ (d + 1) := Nat.pow_le_pow_left h1 _
      _ = 2 ^ (d * (d + 1)) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (d + 2) ^ 3 := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        calc d * (d + 1) ≤ (d + 2) * (d + 2) := Nat.mul_le_mul (by omega) (by omega)
          _ ≤ (d + 2) * (d + 2) * (d + 2) := Nat.le_mul_of_pos_right _ (by omega)
          _ = (d + 2) ^ 3 := by ring
  unfold convexMeasureDef_696
  exact_mod_cast h2

theorem polynomial_rings_eq_lem_3900 : IsMvpolyPolyDiscrExistsPred10 := by
  intro d G L hG hsq hL
  set p : ℤ[X] := MvPolynomial.aeval ![X, (1 : ℤ[X])] G with h_step_hyp_13888
  have h_dvd_hyp_36 : p.homogenize d = G := homogenize_eq_of_isHomogeneous hG h_step_hyp_13888.symm
  have hpd : p.natDegree ≤ d := by
    have := CombinatoricsGraphNs856.mvpoly_poly_nat_deg_le_lem_54 p d
    rwa [h_dvd_hyp_36, ← h_step_hyp_13888] at this
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, homogenize_zero] at h_dvd_hyp_36
    rw [← h_dvd_hyp_36, map_zero] at hsq
    exact not_squarefree_zero hsq
  obtain ⟨t, htd, ht⟩ := CombinatoricsGraphNs856.coeff_sum_ne_zero_of_nat_deg_lem hp0 hpd
  have hfc : (CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff d ≠ 0 := by
    rw [CombinatoricsGraphNs856.coeff_sum_mem_lem_8]
    exact ht
  have hfd := natDegree_eq_of_le_of_coeff_ne_zero (CombinatoricsGraphNs856.nat_deg_le_lem_248 p d t) hfc
  have core_arithmetic_eq_zero_lem_46 : CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ) ≠ 0 := fun h => hfc (by rw [h, coeff_zero])
  have h_step_hyp_32776 : Squarefree ((CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).map (Int.castRingHom ℚ)) := by
    rw [CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3496]
    refine CombinatoricsGraphNs856.combinatorics_graph_prop_of_nat_deg_lem_4 (natDegree_map_le.trans hpd) ?_ ?_
    · rw [← CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3496,
        natDegree_map_eq_of_injective (RingHom.injective_int _), hfd]
    · rw [homogenize_map, h_dvd_hyp_36]
      exact hsq
  have hLp : ∀ i ≤ d, |(p.coeff i : ℝ)| ≤ L := by
    intro i hi
    have := hL (Finsupp.single 0 i + Finsupp.single 1 (d - i))
    rw [← h_dvd_hyp_36, coeff_homogenize, if_pos (by simp; omega)] at this
    simpa using this
  have h_le_hyp_4022 : 0 ≤ L := (abs_nonneg _).trans (hLp 0 (Nat.zero_le _))
  have hc : ((d : ℝ) + 1) ^ (d + 1) * L ≤ convexMeasureDef_696 d * L :=
    mul_le_mul_of_nonneg_right (polynomial_rings_le_lem_896 d) h_le_hyp_4022
  refine ⟨CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d t, t, htd, core_arithmetic_eq_zero_lem_46, hfd,
    CombinatoricsGraphNs856.discr_ne_zero_lem_2 h_step_hyp_32776, le_trans ?_ hc, ?_⟩
  · unfold size
    rcases (CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).support.eq_empty_or_nonempty with he | coeff_ne_zero_of_val_lem
    · have h0 : (0 : ℝ) ≤ ((d : ℝ) + 1) ^ (d + 1) * L := mul_nonneg (by positivity) h_le_hyp_4022
      rw [he]
      simpa using h0
    · obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem
        (fun i => ((CombinatoricsGraphNs856.mvpolyPolyCoeffDef_30 p d (t : ℤ)).coeff i).natAbs)
      rw [hk, Nat.cast_natAbs, Int.cast_abs]
      exact CombinatoricsGraphNs856.coeff_abs_le_lem_48 p d t htd L hLp k
  · intro x y
    rw [CombinatoricsGraphNs856.combinatorics_graph_eq_lem_3128, CombinatoricsGraphNs856.mvpoly_poly_eq_of_nat_deg_lem_12 hpd, h_dvd_hyp_36]

end Arithmetic2.MilnorWood.PolynomialRingsNs966
