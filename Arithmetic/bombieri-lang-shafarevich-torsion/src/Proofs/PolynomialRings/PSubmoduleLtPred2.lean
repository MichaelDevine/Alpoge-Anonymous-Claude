import Proofs.PolynomialRings.DynamicalSettingCoreArithmeticNs148
import Proofs.CoreArithmetic.WMatrixLinearNs796
import Proofs.PolynomialRings.ACoreArithmeticNs3204

set_option autoImplicit false
noncomputable section
namespace PolynomialRingsNs2250.P
open MvPolynomial ArtinGaloisNs3042 DynamicalSetting PolynomialRingsNs2250.W
def IsSubmoduleLtPred2 (P : ∀ {N d : ℕ}, PolynomialRingsNs582 ℂ N d → Set (Fin (N + 1) → ℂ) → ∀ W : ArtinGaloisJoinNs, W.V → Prop) : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y W O a b x, 2 ≤ d → SchemesCurvesPointsNs Y → dim Y ≤ N →
  A.IsPolynomialRingsIffPred6 f Y W O a b x → (∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0) → P f Y W O
def IsMvpolyPolyExistsPred146 : Prop := ∀ N d (f : PolynomialRingsNs582 ℂ N d) Y W O a b x, 2 ≤ d → SchemesCurvesPointsNs Y → A.IsPolynomialRingsIffPred6 f Y W O a b x →
  (∃ (e : ℕ) (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e ∧ aeval x Q = 0 ∧ Q ≠ 0) → f.IsPolynomialRingsExistsPred300 Y
def IsPolynomialRingsEqPred1382 : Prop := IsSubmoduleLtPred2 fun f _ W _ => f.CoreArithmeticNs148 → IsArtinGaloisLtPred (⊥ : W.F) ⊤
def IsPolynomialRingsEqPred1464 : Prop := IsSubmoduleLtPred2 fun f _ W _ => f.IsMvpolyPolyIrredExistsPred4 → IsArtinGaloisEqPred166 (⊥ : W.F) ⊤
def IsPolynomialRingsEqPred1130 : Prop := IsSubmoduleLtPred2 fun _ _ W O => ¬ IsSaturated O (⊥ : W.F) ⊤
def IsDetEventuallyPred : Prop := ∀ (A : PolynomialRingsNs2250.A.ArtinGaloisNs1916) N d (f : PolynomialRingsNs582 ℂ N d) Y, 2 ≤ d → SchemesCurvesPointsNs Y → IsMvpolyPolyEqZeroPred34 f.IsAbsExistsPred370 Y → PolynomialRingsNs2250.A.IsAbsLtPred16 A f Y

theorem deriv_val_exists_of_mvpoly_poly_lem (m : IsCoreArithmeticEqPred2644) (ex : A.IsLogHeightFinrankExistsPred4) (wl : A.IsPolynomialRingsExistsPred244) (wo : A.IsPolynomialRingsLePred206) (tr : IsMvpolyPolyExistsPred146) (IsMatrixLinearLePred76 : IsPolynomialRingsEqPred1382) (core_arithmetic_eq_lem_13686 : IsPolynomialRingsEqPred1464) (st : IsPolynomialRingsEqPred1130) (matrix_linear_le_lem_2338 : IsDetEventuallyPred) : IsPolynomialRingsLePred82 := by
  intro N d f hd p u Y y n D
  obtain ⟨A, -⟩ := ex
  obtain ⟨W, O, a, b, x, w⟩ := wl N d f Y hd y
  by_contra t
  have g : ∀ e (Q : MvPolynomial (Fin (N + 1)) ℂ), Q.IsHomogeneous e → aeval x Q = 0 → Q = 0 := fun e Q h z =>
    by_contra fun q => t (tr N d f Y W O a b x hd y w ⟨e, Q, h, z, q⟩)
  exact st N d f Y W O a b x hd y n w g (m A W O (wo A N d f Y W O a b x hd y (matrix_linear_le_lem_2338 A N d f Y hd y D) w)
    (IsMatrixLinearLePred76 N d f Y W O a b x hd y n w g p) (core_arithmetic_eq_lem_13686 N d f Y W O a b x hd y n w g u))

end PolynomialRingsNs2250.P
