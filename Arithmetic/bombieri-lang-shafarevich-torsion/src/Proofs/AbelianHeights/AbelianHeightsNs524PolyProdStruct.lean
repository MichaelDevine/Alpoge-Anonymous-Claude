import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446AbelianHeights78
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24
import Proofs.AbelianHeights.UAbelianHeights652

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524

noncomputable section

def PolyProdStruct : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), IsAbelianHeightsPropPred24 W l → IsAbelianHeightsExistsPred120 W N → 1 ≤ N →
      ∃ (ι : AlgebraicClosure K →+* ℂ) (Λ : AbelianHeightsNs22 (ι l)), Λ.N = N ∧
        ∃ (K1 : Type) (_ : Field K1) (_ : NumberField K1) (h_step_hyp_53702 : K1 →+* ℂ) (l1 : K1)
          (r : Fin 3 → K1), h_step_hyp_53702 l1 = ι l ∧
          Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (h_step_hyp_53702 (r i))) ∧
          Module.finrank ℚ K1 ≤ 36 * Module.finrank ℚ K

def AbelianHeightsStruct134 : Prop :=
  ∀ (F E : Type) [Field F] [CharZero F] [Field E] [CharZero E] (φ : F →+* E) (x : F),
    affineHeight (φ x) = affineHeight x

def IsPolyLogHeightFinrankLePred2 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
      Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤
        3 * affineHeight l1 + 13 * Real.log (Λ.N : ℝ) + 143 / 10

def IsAbelianHeightsEqPred1124 : Prop := IsMvpolyPolyLogHeightExistsPred6 → IsDiffOnDiffMatrixLePred → U.ArtinGaloisNs1026 → PolyProdStruct → AbelianHeightsStruct134 → IsPolyLogHeightFinrankLePred2 → FinrankStruct120

def IsAbelianHeightsEqPred104 : Prop := CoreArithmeticNs24 → FinrankStruct120 → AbelianHeightsStruct78 → IsLogLePred50 → IsAbelianHeightsEqPred36

def IsAbelianHeightsLePred12 : Prop :=
  IsMvpolyPolyLogHeightExistsPred6 → IsDiffOnDiffMatrixLePred → U.ArtinGaloisNs1026 → PolyProdStruct → AbelianHeightsStruct134 → IsPolyLogHeightFinrankLePred2 → CoreArithmeticNs24 → AbelianHeightsStruct78 → IsLogLePred50 → IsAbelianHeightsEqPred36

open IntermediateField in
theorem abelian_heights_le_lem_846 {F : Type} [Field F] [CharZero F] (x : F) : 0 ≤ affineHeight x := by
  unfold affineHeight NumberField.absLogHeight₁ NumberField.absMulHeight₁
  split_ifs with hx
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have : NumberField ℚ⟮x⟯ := {}
    exact Real.log_nonneg (Real.one_le_rpow (Height.one_le_mulHeight₁ _) (by positivity))
  · simp

theorem log_lt_lem_10 : (1 : ℝ) < Real.log 6 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9
  linarith

theorem abs_eq_lem_1414 : IsAbelianHeightsEqPred1124 := by
  intro h_step_hyp_19022 val_fld_6392 h_le_hyp_8378 h_step_hyp_31524 h_step_hyp_60438 h_eq_hyp_7448 K _ _ W _ N l h_step_hyp_4362 abs_eq_lem_1044 hst
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; exact Nat.zero_le _
  obtain ⟨ι, Λ, h_le_hyp_8582, K1, _, _, h_step_hyp_53702, l1, r, val_fld_1682, hg, core_arithmetic_eq_lem_3242⟩ := h_step_hyp_31524 K W N l h_step_hyp_4362 hst hN
  have h_step_hyp_60428 : affineHeight l1 = affineHeight l := by
    rw [← h_step_hyp_60438 K1 ℂ h_step_hyp_53702 l1, val_fld_1682, h_step_hyp_60438 _ ℂ ι l]
  have hnn : 0 ≤ affineHeight l := abelian_heights_le_lem_846 l
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have hdR : (1 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by exact_mod_cast hd
  have h_finrank_le_hyp_132 : (Module.finrank ℚ K1 : ℝ) ≤ 36 * (Module.finrank ℚ K : ℝ) := by exact_mod_cast core_arithmetic_eq_lem_3242
  have h_le_hyp_11796 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h_log_le_hyp_632 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg h_le_hyp_11796
  have h_log_hyp_398 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log (N : ℝ) :=
    Real.log_mul (by norm_num) (by positivity)
  have core_arithmetic_eq_lem_23628 := log_lt_lem_10
  have hH : 26 ≤ 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [h_log_hyp_398]; nlinarith
  have hceil : 36000 * (Module.finrank ℚ K : ℝ) * (3 * affineHeight l + 26 * Real.log (6 * (N : ℝ))) ≤
      (logDef_20 (Module.finrank ℚ K) (affineHeight l) N : ℝ) := Nat.le_ceil _
  have infPlaceFinPlaceDiscrDef : tensorLiouvilleDef_12 l1 Λ.N = 3 * affineHeight l + 26 * Real.log (6 * (N : ℝ)) := by
    rw [tensorLiouvilleDef_12, h_step_hyp_60428, h_le_hyp_8582]
  generalize hℓ : logDef_20 (Module.finrank ℚ K) (affineHeight l) N = ℓ at hceil ⊢
  have h_le_hyp_5890 : (46000 : ℝ) ≤ (ℓ : ℝ) := by nlinarith
  have prop_fld_20 : 46000 ≤ ℓ := by exact_mod_cast h_le_hyp_5890
  have h_step_hyp_54196 : 1000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ ℓ := by
    rw [infPlaceFinPlaceDiscrDef]; nlinarith
  have h_eq_hyp_7622 : Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N := by
    have := h_eq_hyp_7448 (ι l) Λ K1 h_step_hyp_53702 l1 r val_fld_1682 hg
    rw [infPlaceFinPlaceDiscrDef]; rw [h_le_hyp_8582, h_step_hyp_60428] at this
    rw [h_log_hyp_398]; linarith
  obtain ⟨F, hF0, h_le_hyp_9360, h_irred_hyp_62⟩ := h_step_hyp_19022 (ι l) Λ ℓ K1 h_step_hyp_53702 l1 r val_fld_1682 hg h_eq_hyp_7622 h_step_hyp_54196 prop_fld_20
  have hinj : Function.Injective (Int.castRingHom ℂ) := by
    intro a b h; simpa using h
  have h_mvpoly_poly_hyp_30 : MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 := by
    intro h
    exact hF0 (MvPolynomial.map_injective _ hinj (h.trans (map_zero _).symm))
  have h_step_hyp_29088 : ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < abelianHeightsDef_396 ℓ := by
    intro i
    refine lt_of_le_of_lt ?_ (h_le_hyp_9360 i)
    exact MvPolynomial.degreeOf_le_iff.mpr fun m hm =>
      MvPolynomial.monomial_le_degreeOf i (MvPolynomial.support_map_subset _ _ hm)
  have h_step_hyp_45128 : ∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n := by
    intro β hβ
    by_contra coeff_ne_zero_of_val_lem
    exact abs_eq_lem_1044 (h_le_hyp_8378 K W l h_step_hyp_4362 ι Λ.L1 Λ.logExpDef_12 β hβ fun n hn => coeff_ne_zero_of_val_lem ⟨n, hn⟩)
  have IsConvexMeasureExistsPred82 := val_fld_6392 (ι l) Λ (abelianHeightsDef_396 ℓ) (CoreArithmeticNs1994 ℓ) (abelian_heights_le_lem_378 ℓ (by omega)) _ h_mvpoly_poly_hyp_30 h_step_hyp_29088 h_irred_hyp_62 h_step_hyp_45128
  rw [h_le_hyp_8582] at IsConvexMeasureExistsPred82
  exact IsConvexMeasureExistsPred82.trans (convex_measure_le_lem_52 ℓ (by omega))

theorem abelian_heights_eq_lem_1424 : IsAbelianHeightsEqPred104 := fun hS hI hL hB => hS hI hL hB

theorem abelian_heights_eq_lem_88 : IsAbelianHeightsLePred12 := fun hA IsConvexMeasureExistsPred82 hU hL hH hR hS h_step_hyp_30772 h_le_hyp_7698 =>
  abelian_heights_eq_lem_1424 hS (abs_eq_lem_1414 hA IsConvexMeasureExistsPred82 hU hL hH hR) h_step_hyp_30772 h_le_hyp_7698

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs524
