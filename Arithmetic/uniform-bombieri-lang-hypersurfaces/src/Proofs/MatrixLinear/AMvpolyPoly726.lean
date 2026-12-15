import Proofs.MatrixLinear.AMatrixLinearLePart2

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

def mvpolyPolyDef_726 (r : ℕ) : MvPolynomial (ArtinGaloisFramesNs r) ℤ := tensorPower r 0 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 1) + X ArtinGaloisFramesNs.artinGaloisDef_44 ^ r * tensorPower r 1 * X (ArtinGaloisFramesNs.q 2))
def mvpolyPolyPrimeDef_4 (r : ℕ) : MvPolynomial (ArtinGaloisFramesNs r) ℤ := tensorPower r 1 * (tensorPower r 2 * X (ArtinGaloisFramesNs.q 0) - X ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 ^ r * tensorPower r 0 * X (ArtinGaloisFramesNs.q 2))

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)
def core_arithmetic_eq_lem_8322 : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  ev (p := p) K (matrixLinearDef_134 r m) fun y => if y = ArtinGaloisFramesNs.absDef_20 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r)
    else if y = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 + aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r) else threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y
def IsMvpolyPolyLtPred6 : CoreArithmeticNs16 K (matrixLinearDef_134 r m) →ₐ[K] CoreArithmeticNs16 K (matrixLinearDef_134 r m) :=
  ev (p := p) K (matrixLinearDef_134 r m) fun y => if y = ArtinGaloisFramesNs.absDef_20 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.absDef_20 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyDef_726 r)
    else if y = ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 then threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 - aeval (threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K) (mvpolyPolyPrimeDef_4 r) else threeSiteGhzOrWittVar p (matrixLinearDef_134 r m) K y
end

def matrixLinearDef_972 {r m : ℕ} (y : ArtinGaloisFramesNs r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

def WittSubspaceNs426 (p r s l m : ℕ) (a : CombinatoricsGraphNs4 (matrixLinearDef_134 r m)) : Prop :=
  1 ≤ deg_ne_lem p (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) a ∨
    ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex r j →
      (PlacedTensorLiouville.MatrixLinearNs1650.PolynomialRingsNs1436.ex r j - 1) * (MatrixLinearNs1090 m * (l - (2 * s + 1))) * p ^ m ≤ a (matrixLinearDef_972 (ArtinGaloisFramesNs.u v j))

def IsPrimeCoeffNePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m : ℕ), 2 ≤ r →
  (∀ Q, IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q) = Q) ∧
  (∀ (j : ℕ) (hj : j < m + 1), IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (X ⟨(ArtinGaloisFramesNs.absDef_20, j), hj⟩) = (matrixLinearDef_780 p _ r m 0).coeff j ∧
    IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (X ⟨(ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, j), hj⟩) = (matrixLinearDef_780 p _ r m 1).coeff j) ∧
  (∀ (y : ArtinGaloisFramesNs r) (j : ℕ) (hj : j < m + 1), y ≠ ArtinGaloisFramesNs.absDef_20 → y ≠ ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 →
    IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m (X ⟨(y, j), hj⟩) = X ⟨(y, j), hj⟩) ∧
  (∀ (x : ℝ) (Q : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)), 0 ≤ x → Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 x →
    IsMvpolyPolyLtPred6 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (6 * r ^ 4 * x)) ∧
  ∀ (x y : ℝ) (Q : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)), 0 ≤ y → Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 x →
    Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y →
    core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (x + 6 * r ^ 4 * y) ∧
      core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) y

def IsPrimeLePred56 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)))
  (ArtinGaloisNs1088 : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ TensorLiouvilleNs122 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_364 r s l m * ArtinGaloisNs1088 →
  ∀ a ∈ (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m ArtinGaloisNs1088).support, WittSubspaceNs426 p r s l m a

def IsSubmodulePrimeSuppLePred : Prop := ArtinGaloisNs2116 → IsPrimeCoeffNePred → ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (Q : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → matrixLinearDef_1506 r s l m ≤ k →
  Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (((r + 1) * (2 * MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ) →
  Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((2 * MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) →
  (∀ a ∈ (core_arithmetic_eq_lem_8322 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m Q).support, WittSubspaceNs426 p r s l m a) →
  Q ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} ⊔
    submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (matrixLinearDef_1506 r s l m)

def IsPrimeLePred24 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (ArtinGaloisNs1088 : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)),
  2 ≤ r → 2 * s + 1 ≤ l → ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) →
  ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) →
  ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) →
  ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) →
  ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0 →
  ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (((r + 1) * (2 * MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ) ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((2 * MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ)

def IsPrimeEqPred52 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m g : ℕ) (ArtinGaloisNs1088 h_step_hyp_42750 : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)),
  (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ g * ArtinGaloisNs1088 = (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ g * h_step_hyp_42750 → ArtinGaloisNs1088 = h_step_hyp_42750

theorem matrix_linear_prop_lem_2184 (hR : ArtinGaloisNs2116) (h_eq_hyp_9522 : IsPrimeCoeffNePred) (h_mvpoly_poly_hyp_42 : IsPrimeLePred56) (hA : IsSubmodulePrimeSuppLePred) (hF : IsPrimeExistsPred64) (h_finite_hyp_38 : IsPrimeLePred24)
    (hU : IsPrimeEqPred52) : IsPrimeLePred112 := by
  intro p _ r s l m k P ArtinGaloisNs1088 hr hl hp hk hP hE
  obtain ⟨h_step_hyp_42750, h_exp_le_hyp_114, h1, h2, h3, h4, h5⟩ := hF p r s l m P hr hl hp hP
  have e : ArtinGaloisNs1088 = h_step_hyp_42750 := hU p r m (matrixLinearDef_364 r s l m) ArtinGaloisNs1088 h_step_hyp_42750 (hE.symm.trans h_exp_le_hyp_114)
  subst e
  obtain ⟨h_deriv_hyp_4, h_le_hyp_5908⟩ := h_finite_hyp_38 p r s l m ArtinGaloisNs1088 hr hl h1 h2 h3 h4 h5
  exact hA hR h_eq_hyp_9522 p r s l m k ArtinGaloisNs1088 hr hl hk h_deriv_hyp_4 h_le_hyp_5908 (h_mvpoly_poly_hyp_42 p r s l m P ArtinGaloisNs1088 hr hl hp hP hE)

end Arithmetic2.A
