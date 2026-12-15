import Proofs.MatrixLinear.AMatrixLinear134

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

def IsMatrixLinearLePred134 : Prop := ∀ s l m κ d r : ℕ, 1 ≤ d → 2 ≤ r →
  r ^ 2 < polynomial_rings_eq_lem_3802 d r s l m κ ∧ κ < polynomial_rings_eq_lem_3802 d r s l m κ ∧ matrixLinearDef_1506 r s l m ≤ polynomial_rings_eq_lem_3802 d r s l m κ

def ArtinGaloisNs2116 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r m k : ℕ) (j : Fin 7), 1 ≤ k →
  IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (map (Int.castRingHom _) (rel r j)) ∈ submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k

def WittSubspaceNs1074 : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k : ℕ) (i : Fin d),
  (submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k).map (matrixLinearDef_244 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m i).toLinearMap ≤
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k ∧
    (∀ f : MvPolynomial (ArtinGaloisFramesNs r) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p), matrixLinearDef_244 p _ d r m i (IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) _ f) =
      IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (rename (fun y => (y, i)) f)) ∧
    ∀ (τ : ArtinGaloisFramesNs r → ℝ) (x : ℝ) (Q : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)), Q ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ τ x →
      matrixLinearDef_244 p _ d r m i Q ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ (fun y => τ y.1) x

def IsPrimeExistsPred64 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m : ℕ) (P : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1))),
  2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p →
  P ∈ TensorLiouvilleNs122 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ∃ ArtinGaloisNs1088 : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m),
    ev (p := p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_364 r s l m * ArtinGaloisNs1088 ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20}) ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104}) ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10}) ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44}) ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) ∧
    ArtinGaloisNs1088 ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ (wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ)) 0

def IsPrimeLePred112 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (P : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)))
  (ArtinGaloisNs1088 : CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (matrixLinearDef_134 r m)), 2 ≤ r → 2 * s + 1 ≤ l → r ^ 2 < p → matrixLinearDef_1506 r s l m ≤ k →
  P ∈ TensorLiouvilleNs122 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s →
  ev (p := p) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_54 2 (m + 1)) (matrixLinearDef_766 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m) P =
      (mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 * mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.artinGaloisDef_44) ^ matrixLinearDef_364 r s l m * ArtinGaloisNs1088 →
  ArtinGaloisNs1088 ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {mvpolyPolyDef_868 p _ r m ArtinGaloisFramesNs.IsSuppAbsLePred ^ (MatrixLinearNs1090 m * (l - (2 * s + 1)))} ⊔
    submoduleDef_232 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) r m k) * IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) _ 1 (matrixLinearDef_1506 r s l m)

def IsMvpolyPolyPrimeLePred58 : Prop := IsMatrixLinearLePred134 → ArtinGaloisNs2116 → WittSubspaceNs1074 → IsPrimeExistsPred64 → IsPrimeLePred112 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → polynomial_rings_eq_lem_3802 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ →
  IsPolynomialRingsExistsPred102 p _ (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) h ∈ IsSubmoduleAbsIffPred14 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) m (r ^ 2) l (8 * (m + 1) ^ 2 : ℕ) s δ →
  ∀ τ : ArtinGaloisFramesNs r → ℝ, (∀ x, 0 ≤ τ x) →
  IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ 0) ∈
    (submodulePrimeDef_8 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ (artinGaloisDef_1432 d r s l m κ τ) (absSumAbsDef d s l m κ) 1 ⊔
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k) * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 ((polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ)

def PolynomialRingsNs166 : Prop := ∀ (K : Type) [Field K] (d r : ℕ) (h : MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d),
  h ≠ 0 → h.IsHomogeneous δ →
  ∃ Q₁ Q₂ Q₃ Q₄ : MvPolynomial (ArtinGaloisFramesNs r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
    Q₃.totalDegree ≤ 3 * G + δ ∧ Q₄.totalDegree ≤ 3 * G + δ ∧
    X (ArtinGaloisFramesNs.c, i) ^ δ * X (ArtinGaloisFramesNs.m, i) ^ G =
      mvpolyPolyMvpolyDef_162 K d r h i * Q₁ + X (ArtinGaloisFramesNs.c, i) ^ G * Q₂ + mvpolyPolyDef_1310 K d r 4 i * Q₃ + mvpolyPolyDef_1310 K d r 5 i * Q₄

def IsMvpolyPolySubmoduleNeZeroPred : Prop := ArtinGaloisNs2116 → WittSubspaceNs1074 → PolynomialRingsNs166 →
  ∀ (s l m κ d r k : ℕ), 1 ≤ d → 2 ≤ r → 2 * s + 1 ≤ l → polynomial_rings_eq_lem_3802 d r s l m κ ≤ k →
  ∀ (p : ℕ) [Fact p.Prime], k < p →
  ∀ (h : MvPolynomial (Fin 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h ≠ 0 → h.IsHomogeneous δ → δ ≤ κ → ∀ j < d,
  IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ (j + 1)) ∈
    (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {(∏ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (X (ArtinGaloisFramesNs.c, i))) ^ SchemesCurvesNs400 d κ (j + 1)} ⊔
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k ⊔
      Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ j)}) *
    IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 ((polynomial_rings_eq_lem_3802 d r s l m κ / 2 : ℕ) : ℝ)

def IsMvpolyPolyPrimeLePred50 : Prop := ∀ (s l m κ d r : ℕ), 1 ≤ d → 2 ≤ r → ∀ (p : ℕ) [Fact p.Prime]
  (h : MvPolynomial (Fin 2) (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (δ : ℕ), h.IsHomogeneous δ → δ ≤ κ →
  ∀ τ : ArtinGaloisFramesNs r → ℝ, (∀ x, 0 ≤ τ x) → ∀ j, 1 ≤ j → j ≤ d →
  IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ j) ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (polynomial_rings_eq_lem_3802 d r s l m κ : ℝ) ∧
  IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (IsMvpolyPolyProdLePred (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r h κ δ j) ∈
    IsSubmoduleAbsLePred p (primeDef_68 d r m) _ (fun x => τ x.1) (artinGaloisDef_1432 d r s l m κ τ j)

def IsSubmodulePrimeProdLePred : Prop := ∀ (p : ℕ) [Fact p.Prime] (d r m k IsCoreArithmeticLePred110 : ℕ) (τ : ArtinGaloisFramesNs r → ℝ) (γ : ℕ → ℝ) (g : ℕ → ℕ)
  (F : ℕ → CoreArithmeticNs16 (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) (primeDef_68 d r m)), 1 ≤ d → 2 * IsCoreArithmeticLePred110 ≤ k →
  F 0 ∈ (submodulePrimeDef_8 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ γ g 1 ⊔ submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k) *
    IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (IsCoreArithmeticLePred110 : ℝ) →
  (∀ j < d, F (j + 1) ∈ (Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {(∏ i, IsPolynomialRingsExistsPred102 p (primeDef_68 d r m) _ (X (ArtinGaloisFramesNs.c, i))) ^ g (j + 1)} ⊔
      submoduleDef_148 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k ⊔ Submodule.span (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) {F j}) * IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (IsCoreArithmeticLePred110 : ℝ)) →
  (∀ j, 1 ≤ j → j ≤ d → F j ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ 1 (k : ℝ) ∧ F j ∈ IsSubmoduleAbsLePred p (primeDef_68 d r m) _ (fun x => τ x.1) (γ j)) →
  F d ∈ submodulePrimeDef_8 p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p) d r m k τ γ g (d + 1)

def PolynomialRingsNs1636 : Prop := ∀ (K : Type) [Field K] (d r κ δ : ℕ) (h : MvPolynomial (Fin 2) K),
  IsMvpolyPolyProdLePred K d r h κ δ d = ∏ i, X (ArtinGaloisFramesNs.c, i) ^ sumDef_324 d κ δ i * X (ArtinGaloisFramesNs.m, i) ^ matrixLinearDef_218 d κ i

end Arithmetic2.A
