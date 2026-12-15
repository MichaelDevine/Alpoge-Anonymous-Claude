import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs60CoeffEq124
import Proofs.AbelianHeights.AbelianHeightsNs60AbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights396
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.ArtinGalois.ArtinGaloisNs1436ArtinGaloisEq
import Proofs.AbelianHeights.CAbelianHeightsEqPart2

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.G.AbelianHeightsNs60

open Polynomial WeierstrassCurve.Affine

noncomputable section

theorem artin_galois_eq_lem_554 (convexMeasureDef_642 : algebraicClosure ℚ ℂ) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).map (algebraMap (algebraicClosure ℚ ℂ) ℂ) =
      AbelianHeightsNs446.CoreArithmeticNs2748 (algebraMap (algebraicClosure ℚ ℂ) ℂ convexMeasureDef_642) := by
  ext <;> simp [AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]

theorem artin_galois_exists_lem_1014 : PolynomialRingsNs360.G.IsArtinGaloisLtPred32 := by
  intro l L hl hc w N hN hw L' hL'
  obtain ⟨convexMeasureDef_642, rfl⟩ : ∃ convexMeasureDef_642 : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) ℂ convexMeasureDef_642 = l :=
    ⟨⟨l, mem_algebraicClosure_iff.2 hl⟩, rfl⟩
  set ι := algebraMap (algebraicClosure ℚ ℂ) ℂ with h_step_hyp_33100
  obtain ⟨m, h_inj_hyp_328, h_step_hyp_42388⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 (algebraicClosure ℚ ℂ) ℂ ι convexMeasureDef_642
  have hfin := abelian_heights_prop_lem_710 (ι convexMeasureDef_642) L hc w N hN hw
  have val_fld_2864 : ∃ MatrixLinearNs2180 : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Point, m MatrixLinearNs2180 = artinGaloisDef_824 L (ι convexMeasureDef_642) w := by
    cases hT : artinGaloisDef_824 L (ι convexMeasureDef_642) w with
    | zero => exact ⟨0, map_zero m⟩
    | some x y h =>
      have h_step_hyp_30152 : addOrderOf (Point.some x y h : (AbelianHeightsNs446.CoreArithmeticNs2748 (ι convexMeasureDef_642)).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_iff_lem_138 (ι convexMeasureDef_642) hl x y h h_step_hyp_30152
      obtain ⟨x0, rfl⟩ : ∃ x0 : algebraicClosure ℚ ℂ, ι x0 = x :=
        ⟨⟨x, mem_algebraicClosure_iff.2 hx⟩, rfl⟩
      obtain ⟨sumDef_200, rfl⟩ : ∃ sumDef_200 : algebraicClosure ℚ ℂ, ι sumDef_200 = y :=
        ⟨⟨y, mem_algebraicClosure_iff.2 hy⟩, rfl⟩
      have h0 : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x0 sumDef_200 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine ι.injective x0 sumDef_200).1 ?_
        convert h using 2
        exact artin_galois_eq_lem_554 convexMeasureDef_642
      obtain ⟨h', e⟩ := h_step_hyp_42388 x0 sumDef_200 h0
      exact ⟨_, e⟩
  obtain ⟨MatrixLinearNs2180, val_fld_2864⟩ := val_fld_2864
  have h_step_hyp_31564 : IsOfFinAddOrder MatrixLinearNs2180 := by
    rw [← addOrderOf_pos_iff, ← addOrderOf_injective m h_inj_hyp_328, val_fld_2864, addOrderOf_pos_iff]
    exact hfin
  have : Finite (AddSubgroup.zmultiples MatrixLinearNs2180) := h_step_hyp_31564.finite_zmultiples
  have core_arithmetic_eq_lem_15176 := (AbelianHeightsNs446.F.artin_galois_eq_lem_10422 (algebraicClosure ℚ ℂ) ℂ ι convexMeasureDef_642 m h_step_hyp_42388
    (AddSubgroup.zmultiples MatrixLinearNs2180)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, val_fld_2864] at core_arithmetic_eq_lem_15176
  have h_mem_hyp_3192 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2130 (ι convexMeasureDef_642) L L' hc h_mem_hyp_3192
  rw [abelian_heights_eq_lem_1262 (ι convexMeasureDef_642) L L' hc w hL'] at h1
  have h_step_hyp_7434 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L' (AbelianHeightsNs446.polynomial_rings_le_lem_2 (ι convexMeasureDef_642)) = (AbelianHeightsNs446.g convexMeasureDef_642 (AddSubgroup.zmultiples MatrixLinearNs2180)).map ι := by
    rw [h1]
    convert core_arithmetic_eq_lem_15176 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_step_hyp_7434
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_step_hyp_7434
  simp only [coeff_map, (coeff_eq_lem_124 L' _).1, (coeff_eq_lem_124 L' _).2] at c1 c0
  have ha : AbelianHeightsNs446.polynomial_rings_le_lem_2 (ι convexMeasureDef_642) = ι (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642) := by simp [AbelianHeightsNs446.polynomial_rings_le_lem_2]
  rw [ha] at c1 c0
  set witt_subspace_eq_lem_336 := (AbelianHeightsNs446.g convexMeasureDef_642 (AddSubgroup.zmultiples MatrixLinearNs2180)).coeff 1
  set q0 := (AbelianHeightsNs446.g convexMeasureDef_642 (AddSubgroup.zmultiples MatrixLinearNs2180)).coeff 0
  have hg2 : L'.g₂ = ι (4 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642 ^ 2 / 3 - witt_subspace_eq_lem_336)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι (4 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642 ^ 3 / 27 - 4 * (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642 ^ 2 / 3 - witt_subspace_eq_lem_336) * AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642 / 12 - q0)) := by
    simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c0 + (4 * ι (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642) / 3) * c1
  have hK : ∀ q : algebraicClosure ℚ ℂ, IsAlgebraic ℚ (ι q) := fun q =>
    mem_algebraicClosure_iff.1 (by rw [h_step_hyp_33100, IntermediateField.algebraMap_apply]; exact q.2)
  rw [hg2, hg3]
  exact ⟨hK _, hK _⟩

end

end PolynomialRingsNs360.G.AbelianHeightsNs60

namespace PolynomialRingsNs360.G

theorem matrix_linear_eq_lem_10956 : IsArtinGaloisLtPred32 := AbelianHeightsNs60.artin_galois_exists_lem_1014

theorem card_eq_lem_244 : CoreArithmeticNs3954 := ⟨matrix_linear_eq_lem_2762, card_eq_lem_362, matrix_linear_eq_lem_10956⟩

end PolynomialRingsNs360.G
