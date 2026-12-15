import Mathlib
import Proofs.CoreArithmetic.VCoreArithmeticEqPart5
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.AbelianHeights.AbelianHeightsNs468AbelianHeights396
import Proofs.MatrixLinear.MatrixLinearNs1150ArtinGalois52
import Proofs.MatrixLinear.ArtinGaloisMainNs2MatrixLinear1186
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10
import Proofs.WittSubspace.GInfPlaceProd
import Proofs.AbelianHeights.AbelianHeightsNs60AbelianHeightsEq
import Proofs.ArtinGalois.AbelianHeightsNs60ArtinGaloisEq
import Proofs.ArtinGalois.AbelianHeightsNs202ArtinGaloisEq
import Proofs.ArtinGalois.PolynomialRingsNs1996Zmod58
import Proofs.WittSubspace.WittSubspaceNs944LogHeightFinrank
import Proofs.ArtinGalois.ArtinGaloisNs2686ArtinGaloisLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.PolynomialRingsNs1996.AbelianHeightsNs328

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem log_height_le_lem_156 {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (AbelianHeightsNs446.V.abelianHeightsDef_836 l C i) ≤ Height.logHeight (AbelianHeightsNs446.V.abelianHeightsDef_836 l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![AbelianHeightsNs446.V.abelianHeightsDef_836 l C i, 1] = AbelianHeightsNs446.V.abelianHeightsDef_836 l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem log_height_finrank_log_le_lem_30 {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem coeff_eq_lem_788 {towerBound : Type} [Field towerBound] [CharZero towerBound] [DecidableEq towerBound] (l : towerBound)
    (C : AddSubgroup (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) :
    (AbelianHeightsNs446.g l C).coeff 1 = l - 5 * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C ∧
      (AbelianHeightsNs446.g l C).coeff 0 = -4 * AbelianHeightsNs446.polynomial_rings_le_lem_2 l * AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem l C - 7 * AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 l C := by
  constructor <;> simp [AbelianHeightsNs446.g, coeff_X, coeff_C, coeff_X_pow]

theorem abelian_heights_eq_lem_1236 {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (AbelianHeightsNs446.CoreArithmeticNs2748 l).map φ = AbelianHeightsNs446.CoreArithmeticNs2748 (φ l) := by
  ext <;> simp [AbelianHeightsNs446.CoreArithmeticNs2748, AbelianHeightsNs446.polynomial_rings_le_lem_2]

theorem matrix_linear_prop_of_matrix_lem (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (convexMeasureDef_642 : F)
    (h_ne_zero_hyp_608 : algebraMap F ℂ convexMeasureDef_642 ≠ 0) (val_fld_1682 : algebraMap F ℂ convexMeasureDef_642 ≠ 1) (L : PeriodPair)
    (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 (algebraMap F ℂ convexMeasureDef_642)) = AbelianHeightsNs446.f (algebraMap F ℂ convexMeasureDef_642))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_deg_tot_deg_le_hyp : (N : ℂ) * w ∈ L.lattice)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : PolynomialRingsNs360.G.IsArtinGaloisIffPred74 L L' w)
    (MatrixLinearNs2180 : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Point)
    (val_fld_2864 : ∀ m : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Point →+ (AbelianHeightsNs446.CoreArithmeticNs2748 (algebraMap F ℂ convexMeasureDef_642)).toAffine.Point,
      (∀ (x y : F) (h : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x y),
        ∃ h' : (AbelianHeightsNs446.CoreArithmeticNs2748 (algebraMap F ℂ convexMeasureDef_642)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m MatrixLinearNs2180 = PolynomialRingsNs360.G.artinGaloisDef_824 L (algebraMap F ℂ convexMeasureDef_642) w) :
    AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L') ≤ AbelianHeightsNs446.affineHeight (1728 : ℂ) + Real.log 2 +
      8 * (5 * AbelianHeightsNs446.affineHeight (algebraMap F ℂ convexMeasureDef_642) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with h_step_hyp_33100
  obtain ⟨m, h_inj_hyp_328, h_step_hyp_42388⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 F ℂ ι convexMeasureDef_642
  have h_le_hyp_7224 := val_fld_2864 m h_step_hyp_42388
  have hao : addOrderOf (PolynomialRingsNs360.G.artinGaloisDef_824 L (ι convexMeasureDef_642) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(PolynomialRingsNs360.G.AbelianHeightsNs60.matrix_linear_eq_lem_5508 (ι convexMeasureDef_642) L hc w N).1 h_deg_tot_deg_le_hyp, fun k hk core_arithmetic_exists_lem_758 h => ?_⟩
    exact absurd (artin_galois_exists_of_submodule_matrix_lem k core_arithmetic_exists_lem_758 ((PolynomialRingsNs360.G.AbelianHeightsNs60.matrix_linear_eq_lem_5508 (ι convexMeasureDef_642) L hc w k).2 h)) (not_le.2 hk)
  have h_step_hyp_28682 : addOrderOf MatrixLinearNs2180 = N := by
    rw [← addOrderOf_injective m h_inj_hyp_328, h_le_hyp_7224, hao]
  have h_step_hyp_31564 : IsOfFinAddOrder MatrixLinearNs2180 := addOrderOf_pos_iff.1 (h_step_hyp_28682 ▸ hN)
  have : Finite (AddSubgroup.zmultiples MatrixLinearNs2180) := h_step_hyp_31564.finite_zmultiples
  have h_step_hyp_30152 : AbelianHeightsNs446.nat_deg_exists_lem convexMeasureDef_642 (AddSubgroup.zmultiples MatrixLinearNs2180) = N := by
    unfold AbelianHeightsNs446.nat_deg_exists_lem
    rw [Nat.card_zmultiples, h_step_hyp_28682]
  have core_arithmetic_eq_lem_15176 := (AbelianHeightsNs446.F.artin_galois_eq_lem_10422 F ℂ ι convexMeasureDef_642 m h_step_hyp_42388 (AddSubgroup.zmultiples MatrixLinearNs2180)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, h_le_hyp_7224] at core_arithmetic_eq_lem_15176
  have h_mem_hyp_3192 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_eq_lem_2130 (ι convexMeasureDef_642) L L' hc h_mem_hyp_3192
  rw [PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_1262 (ι convexMeasureDef_642) L L' hc w hL'] at h1
  have h_step_hyp_7434 : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L' (AbelianHeightsNs446.polynomial_rings_le_lem_2 (ι convexMeasureDef_642)) = (AbelianHeightsNs446.g convexMeasureDef_642 (AddSubgroup.zmultiples MatrixLinearNs2180)).map ι := by
    rw [h1]
    convert core_arithmetic_eq_lem_15176 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_step_hyp_7434
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_step_hyp_7434
  simp only [coeff_map, (PolynomialRingsNs360.G.AbelianHeightsNs60.coeff_eq_lem_124 L' _).1, (PolynomialRingsNs360.G.AbelianHeightsNs60.coeff_eq_lem_124 L' _).2] at c1 c0
  have ha : AbelianHeightsNs446.polynomial_rings_le_lem_2 (ι convexMeasureDef_642) = ι (AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642) := by simp [AbelianHeightsNs446.polynomial_rings_le_lem_2]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples MatrixLinearNs2180 with val_fld_5594
  obtain ⟨e1, e0⟩ := coeff_eq_lem_788 convexMeasureDef_642 C0
  rw [e1] at c1
  rw [e0] at c0
  set A := AbelianHeightsNs446.polynomial_rings_le_lem_2 convexMeasureDef_642
  set t1 := AbelianHeightsNs446.lin_indep_iff_of_mvpoly_poly_lem convexMeasureDef_642 C0
  set t2 := AbelianHeightsNs446.matrix_linear_iff_of_mvpoly_poly_lem_2 convexMeasureDef_642 C0
  set G2 : F := 4 * (A ^ 2 / 3 - (convexMeasureDef_642 - 5 * t1)) with val_fld_4718
  set ArtinGaloisNs2546 : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (convexMeasureDef_642 - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with val_fld_4290
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [val_fld_4718, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι ArtinGaloisNs2546 := by
    simp only [val_fld_4290, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have h_ne_zero_hyp_980 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := AbelianHeightsNs446.Q convexMeasureDef_642 C0 with hq
  set r := AbelianHeightsNs446.R convexMeasureDef_642 C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, AbelianHeightsNs446.Q, h_step_hyp_30152, val_fld_4718]
    field_simp
    ring
  have hr' : ArtinGaloisNs2546 = -8 * (N : F) ^ 3 * r := by
    rw [hr, AbelianHeightsNs446.R, h_step_hyp_30152, val_fld_4290]
    field_simp
    ring
  have h_step_hyp_7800 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * ArtinGaloisNs2546 ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h_ne_zero_hyp_980)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold PolynomialRingsNs360.P.combinatoricsGraphDef_230
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * ArtinGaloisNs2546 ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι ArtinGaloisNs2546 ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have h_ne_zero_hyp_920 : convexMeasureDef_642 ≠ 0 := fun h => h_ne_zero_hyp_608 (by rw [h, map_zero])
  have h_ne_hyp_84 : convexMeasureDef_642 ≠ 1 := fun h => val_fld_1682 (by rw [h, map_one])
  have hV := AbelianHeightsNs446.V.core_arithmetic_eq_lem_19360 F convexMeasureDef_642 h_ne_zero_hyp_920 h_ne_hyp_84 C0
  rw [h_step_hyp_30152] at hV
  have hq4 := log_height_le_lem_156 convexMeasureDef_642 C0 4
  have h_eq_hyp_5682 := log_height_le_lem_156 convexMeasureDef_642 C0 5
  have h_log_height_le_hyp_10 : Height.logHeight₁ q ≤ Height.logHeight (AbelianHeightsNs446.V.abelianHeightsDef_836 convexMeasureDef_642 C0) := hq4
  have h_log_height_le_hyp_18 : Height.logHeight₁ r ≤ Height.logHeight (AbelianHeightsNs446.V.abelianHeightsDef_836 convexMeasureDef_642 C0) := h_eq_hyp_5682
  have hz := log_height_finrank_log_le_lem_30 q r
  have hd := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.finrank_lt_lem_70 F
  have h_step_hyp_52662 : AbelianHeightsNs446.affineHeight (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * AbelianHeightsNs446.affineHeight (ι convexMeasureDef_642) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_height_finrank_eq_lem_72 F, AbelianHeightsNs446.G.WittSubspaceStruct78 F ℂ ι convexMeasureDef_642]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [h_step_hyp_7800]
  have hm := TensorLiouvilleNs66.PolynomialRingsNs1996.artin_galois_eq_lem_2190 _ _ h1728 halg
  linarith

theorem log_le_lem_606 (l : ℂ) (hl : IsAlgebraic ℚ l) (h_ne_zero_hyp_608 : l ≠ 0) (val_fld_1682 : l ≠ 1) (L : PeriodPair)
    (hc : AbelianHeightsNs446.MatrixLinearNs1640.polyDef_8 L (AbelianHeightsNs446.polynomial_rings_le_lem_2 l) = AbelianHeightsNs446.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_deg_tot_deg_le_hyp : (N : ℂ) * w ∈ L.lattice)
    (artin_galois_exists_of_submodule_matrix_lem : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : PolynomialRingsNs360.G.IsArtinGaloisIffPred74 L L' w) :
    AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.P.combinatoricsGraphDef_230 L') ≤ AbelianHeightsNs446.affineHeight (1728 : ℂ) + Real.log 2 +
      8 * (5 * AbelianHeightsNs446.affineHeight l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_prop_lem_710 l L hc w N hN h_deg_tot_deg_le_hyp
  obtain ⟨S, hS, h_step_hyp_18126, h_eq_hyp_6464⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Nonsingular x y),
        PolynomialRingsNs360.G.artinGaloisDef_824 L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : PolynomialRingsNs360.G.artinGaloisDef_824 L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have h_step_hyp_30152 : addOrderOf (Point.some x y h : (AbelianHeightsNs446.CoreArithmeticNs2748 l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := AbelianHeightsNs446.MatrixLinearNs1640.abelian_heights_iff_lem_138 l hl x y h h_step_hyp_30152
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_mem_lem_220 S hS
  obtain ⟨convexMeasureDef_642, rfl⟩ : ∃ convexMeasureDef_642 : F, algebraMap F ℂ convexMeasureDef_642 = l := ⟨⟨l, hm l h_step_hyp_18126⟩, rfl⟩
  have val_fld_2864 : ∃ MatrixLinearNs2180 : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Point,
      ∀ m : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Point →+ (AbelianHeightsNs446.CoreArithmeticNs2748 (algebraMap F ℂ convexMeasureDef_642)).toAffine.Point,
        (∀ (x y : F) (h : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x y),
          ∃ h' : (AbelianHeightsNs446.CoreArithmeticNs2748 (algebraMap F ℂ convexMeasureDef_642)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m MatrixLinearNs2180 = PolynomialRingsNs360.G.artinGaloisDef_824 L (algebraMap F ℂ convexMeasureDef_642) w := by
    cases hT : PolynomialRingsNs360.G.artinGaloisDef_824 L (algebraMap F ℂ convexMeasureDef_642) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := h_eq_hyp_6464 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨sumDef_200, rfl⟩ : ∃ sumDef_200 : F, algebraMap F ℂ sumDef_200 = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine.Nonsingular x0 sumDef_200 := by
        refine (WeierstrassCurve.Affine.map_nonsingular (AbelianHeightsNs446.CoreArithmeticNs2748 convexMeasureDef_642).toAffine
          (algebraMap F ℂ).injective x0 sumDef_200).1 ?_
        convert h using 2
        exact abelian_heights_eq_lem_1236 (algebraMap F ℂ) convexMeasureDef_642
      refine ⟨.some x0 sumDef_200 h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 sumDef_200 h0
      rw [e]
  obtain ⟨MatrixLinearNs2180, val_fld_2864⟩ := val_fld_2864
  exact matrix_linear_prop_of_matrix_lem F convexMeasureDef_642 h_ne_zero_hyp_608 val_fld_1682 L hc w N hN h_deg_tot_deg_le_hyp artin_galois_exists_of_submodule_matrix_lem L' hL' MatrixLinearNs2180 val_fld_2864

def abelianHeightsDef_510 : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def IsAbelianHeightsExistsPred260 : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem abelian_heights_le_lem_788 : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → AbelianHeightsNs446.affineHeight l ≤ 7 * AbelianHeightsNs446.affineHeight x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + AbelianHeightsNs446.affineHeight ((abelianHeightsDef_510.coeff i : ℤ) : ℂ) +
    AbelianHeightsNs446.affineHeight (-((IsAbelianHeightsExistsPred260.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := abelianHeightsDef_510.map (Int.castRingHom ℂ) - C x * IsAbelianHeightsExistsPred260.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((abelianHeightsDef_510.coeff i : ℤ) : ℂ) + x * (-((IsAbelianHeightsExistsPred260.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have h_submodule_hyp_62 : ∀ i, IsAlgebraic ℚ ((abelianHeightsDef_510.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((IsAbelianHeightsExistsPred260.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have h_step_hyp_42886 : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (h_submodule_hyp_62 i).add (hx.mul (hBi i))
  have h_step_hyp_13654 : f.eval 0 = 256 := by
    simp [hf, abelianHeightsDef_510, IsAbelianHeightsExistsPred260]
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at h_step_hyp_13654
    norm_num at h_step_hyp_13654
  have h_step_hyp_5870 : f.eval l = 0 := by
    simp only [hf, abelianHeightsDef_510, IsAbelianHeightsExistsPred260, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : abelianHeightsDef_510.natDegree ≤ 6 := by
    unfold abelianHeightsDef_510
    compute_degree
  have hB : IsAbelianHeightsExistsPred260.natDegree ≤ 6 := by
    unfold IsAbelianHeightsExistsPred260
    compute_degree
    norm_num
  have IsPolyCoeffNatDegLePred6 : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.log_coeff_le_of_poly_lem f core_arithmetic_eq_zero_lem_46 h_step_hyp_42886 l h_step_hyp_5870
  have h_abs_hyp_36 : ∀ i, AbelianHeightsNs446.affineHeight (f.coeff i) ≤ AbelianHeightsNs446.affineHeight x + (Real.log 2 +
      AbelianHeightsNs446.affineHeight ((abelianHeightsDef_510.coeff i : ℤ) : ℂ) + AbelianHeightsNs446.affineHeight (-((IsAbelianHeightsExistsPred260.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := TensorLiouvilleNs66.PolynomialRingsNs1996.witt_subspace_eq_lem_296 _ _ (h_submodule_hyp_62 i) (hx.mul (hBi i))
    have h2 := TensorLiouvilleNs66.PolynomialRingsNs1996.artin_galois_eq_lem_2190 _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), AbelianHeightsNs446.affineHeight (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, AbelianHeightsNs446.affineHeight (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ (h_step_hyp_42886 i))
  have h_eq_hyp_1790 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => h_abs_hyp_36 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_eq_hyp_1790
  have diff_on_diff_exists_lem_8 : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast IsPolyCoeffNatDegLePred6)
  push_cast at h_eq_hyp_1790
  linarith

end

end TensorLiouvilleNs66.PolynomialRingsNs1996.AbelianHeightsNs328

namespace TensorLiouvilleNs66.PolynomialRingsNs1996

theorem abelian_heights_eq_lem_1458 : TensorLiouvilleNs66.PolynomialRingsNs1996.PolynomialRingsNs38 := by
  obtain ⟨c1, hc1⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.AbelianHeightsNs328.abelian_heights_le_lem_788
  set c0 := AbelianHeightsNs446.affineHeight (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_hyp_4490 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨artinGaloisDef_144, hF0, hm0⟩ := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_mem_lem_220 {PolynomialRingsNs360.discrDef_12 τ} (by simpa using hx)
  obtain ⟨l, h_ne_zero_hyp_608, val_fld_1682, hlj, F', -, h_step_hyp_30294, hF', -⟩ :=
    PolynomialRingsNs360.G.artin_galois_eq_lem_3212 artinGaloisDef_144 hF0 (PolynomialRingsNs360.discrDef_12 τ) (hm0 _ (by simp))
  have h_step_hyp_43618 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, h_step_hyp_30294⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = PolynomialRingsNs360.discrDef_12 τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_1934] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_608) (pow_ne_zero _ (sub_ne_zero.mpr val_fld_1682))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := AbelianHeightsNs446.MatrixLinearNs1640.matrix_linear_eq_lem_10148 l h_ne_zero_hyp_608 val_fld_1682
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ) = PolynomialRingsNs360.discrDef_12 τ := by
    rw [PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_2096, div_one, PolynomialRingsNs360.norm_iff_lem_6]
  have h_lt_hyp_4 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L = PolynomialRingsNs360.discrDef_12 τ := (PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_le_hyp_1048⟩ := PolynomialRingsNs360.J.matrix_linear_eq_lem_10262.2.2 _ L (hj0.trans h_lt_hyp_4.symm)
  have polynomial_rings_mem_lem_364 : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 1 τ hτ).lattice : Set ℂ) := by
      rw [h_le_hyp_1048]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_le_hyp_4490
  have h_deg_tot_deg_le_hyp : (N : ℂ) * (s / N) ∈ L.lattice := (polynomial_rings_mem_lem_364 _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have artin_galois_exists_of_submodule_matrix_lem : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_le_hyp_5788
    obtain ⟨m, n, e⟩ := (polynomial_rings_mem_lem_364 _).1 h_le_hyp_5788
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have matrix_linear_eq_lem_9940 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := PolynomialRingsNs360.J.AbelianHeightsNs220.matrix_linear_eq_zero_lem_1058 τ matrix_linear_eq_lem_9940
    have hk' : (k : ℤ) = N * m := by linarith
    have h_step_hyp_62912 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_step_hyp_56120 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := AbelianHeightsNs446.MatrixLinearNs1640.ArtinGaloisMainNs2.matrix_linear_mem_lem_2420 L (s / N) N hN h_deg_tot_deg_le_hyp
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_eq_hyp_9128 : (AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1150.matrixLinearDef_1546 (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (polynomial_rings_mem_lem_364 _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (polynomial_rings_mem_lem_364 _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_step_hyp_18670 : PolynomialRingsNs360.P.combinatoricsGraphDef_230 L' = PolynomialRingsNs360.discrDef_12 τ' := by
    rw [← PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_1626 _ _ h_eq_hyp_9128, PolynomialRingsNs360.G.AbelianHeightsNs60.abelian_heights_eq_lem_2096, hq, PolynomialRingsNs360.norm_iff_lem_6]
  have hb := TensorLiouvilleNs66.PolynomialRingsNs1996.AbelianHeightsNs328.log_le_lem_606 l h_step_hyp_43618 h_ne_zero_hyp_608 val_fld_1682 L hc (s / N) N hN h_deg_tot_deg_le_hyp artin_galois_exists_of_submodule_matrix_lem L' hL'
  rw [h_step_hyp_18670] at hb
  have hlh := hc1 _ l hx he
  have h_eq_hyp_8984 := TensorLiouvilleNs66.PolynomialRingsNs1996.WittSubspaceNs944.witt_subspace_le_lem_930 _ hx
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h_eq_hyp_1320 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [h_eq_hyp_1320] at hb
  have habs := le_abs_self c0
  have linear_recurrence_eq_lem_486 : 0 ≤ |c0| * AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.discrDef_12 τ) := mul_nonneg (abs_nonneg _) h_eq_hyp_8984
  have linear_recurrence_eq_lem_500 : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) h_log_le_hyp_632
  have matrix_linear_eq_lem_5150 : (280 + |c0|) * (AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.discrDef_12 τ) + Real.log (N : ℝ) + 1) =
      280 * AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.discrDef_12 τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * AbelianHeightsNs446.affineHeight (PolynomialRingsNs360.discrDef_12 τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [matrix_linear_eq_lem_5150]
  linarith

end TensorLiouvilleNs66.PolynomialRingsNs1996
