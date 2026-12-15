import Mathlib
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEqPart3
import Proofs.CoreArithmetic.MatrixLinearNs1640CoreArithmeticEqPart4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640

noncomputable section

def IsPolyLogHeightFinrankLePred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * abelianHeightsDef_396 ℓ) ^ 6 ∧ Λ.N ≤ ℓ ^ 90

def IsPolyLogHeightFinrankExistsPred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N →
    46000 ≤ logDef_20 (Module.finrank ℚ K1) (affineHeight l1) Λ.N →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
      Λ.N ≤ (144 * abelianHeightsDef_396 (logDef_20 (Module.finrank ℚ K1) (affineHeight l1) Λ.N)) ^ 6 ∧
        Λ.N ≤ logDef_20 (Module.finrank ℚ K1) (affineHeight l1) Λ.N ^ 90

namespace AbelianHeightsNs40

theorem mvpoly_poly_deg_ne_zero_lem_2 (F : MvPolynomial (Fin 4) ℤ) (D : ℕ) (hF : F ≠ 0)
    (hD : ∀ i, F.degreeOf i < D) :
    MvPolynomial.map (Int.castRingHom ℂ) F ≠ 0 ∧
      ∀ i, (MvPolynomial.map (Int.castRingHom ℂ) F).degreeOf i < D := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  refine ⟨?_, fun i => ?_⟩
  · intro h_deriv_hyp_28
    apply hF
    apply MvPolynomial.map_injective _ hinj
    rw [h_deriv_hyp_28, map_zero]
  · classical
    rw [MvPolynomial.degreeOf_def, MvPolynomial.degrees_map_of_injective _ hinj,
      ← MvPolynomial.degreeOf_def]
    exact hD i

end AbelianHeightsNs40

theorem abelian_heights_eq_lem_1310 : IsPolyLogHeightFinrankLePred := by
  intro l Λ ℓ K1 _ _ ι l1 r hι hg hh h_le_hyp_13276 h_le_hyp_12394 hβ
  obtain ⟨F, hF0, h_diff_hyp_104, h_irred_hyp_62⟩ := core_arithmetic_eq_lem_18924 l Λ ℓ K1 ι l1 r hι hg hh h_le_hyp_13276 h_le_hyp_12394
  obtain ⟨h_ne_zero_hyp_1506, h_eq_hyp_7670⟩ := AbelianHeightsNs40.mvpoly_poly_deg_ne_zero_lem_2 F (abelianHeightsDef_396 ℓ) hF0 h_diff_hyp_104
  have h1 : Λ.N ≤ (144 * abelianHeightsDef_396 ℓ) ^ 6 :=
    core_arithmetic_eq_lem_5184 l Λ (abelianHeightsDef_396 ℓ) (CoreArithmeticNs1994 ℓ) (abelian_heights_le_lem_378 ℓ (by omega)) _ h_ne_zero_hyp_1506 h_eq_hyp_7670 h_irred_hyp_62 hβ
  exact ⟨h1, h1.trans (convex_measure_le_lem_52 ℓ (by omega))⟩

theorem finrank_le_lem_44 : IsPolyLogHeightFinrankExistsPred := by
  intro l Λ K1 _ _ ι l1 r hι hg hh h_le_hyp_12394 hβ
  refine abelian_heights_eq_lem_1310 l Λ _ K1 ι l1 r hι hg hh ?_ h_le_hyp_12394 hβ
  have hd : (0 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := Nat.cast_nonneg _
  have hc : 36000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤
      (logDef_20 (Module.finrank ℚ K1) (affineHeight l1) Λ.N : ℝ) := Nat.le_ceil _
  rcases le_total 0 (tensorLiouvilleDef_12 l1 Λ.N) with hp | hn
  · nlinarith [mul_nonneg hd hp]
  · have : (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd hn
    have hz : (0 : ℝ) ≤ (logDef_20 (Module.finrank ℚ K1) (affineHeight l1) Λ.N : ℝ) := Nat.cast_nonneg _
    nlinarith

end

end AbelianHeightsNs446.MatrixLinearNs1640
