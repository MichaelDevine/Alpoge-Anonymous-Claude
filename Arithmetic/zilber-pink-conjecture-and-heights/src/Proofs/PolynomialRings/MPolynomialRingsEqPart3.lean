import Proofs.CoreArithmetic.MFinrankLogAbs
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.SchemesCurvesNs PureShimura.MatrixLinearNs832 Matrix MvPolynomial
open CoreArithmeticNs3762 (ArtinGaloisNs3002 matrixMatrixDef_106 coeff_deg_sum_mem_lem mvpoly_poly_eq_lem_4)
variable (F : ℕ → ℕ) (S : WittSubspaceNs1120)
def IsPolynomialRingsEqZeroPred12 : Prop := MatrixLinearStruct70 fun T m R => ∀ (E : Set T.G) x, (∀ g ∈ E, g⁻¹ ∈ E ∧ PolynomialRingsNs1066 m R m g) → m.Γ ≤ .closure (E ∩ m.Γ) →
  (∀ j, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f → (∀ g ∈ Subgroup.closure E, T.ev (g • x) f = 0) → f = 0) → ∀ j ≤ R, ∀ f ∈ T.polynomial_rings_exists_lem m.Γ, T.PolynomialRingsNs64 j f →
    (∀ w : List T.G, w.length ≤ F R → (∀ g ∈ w, g ∈ E) → T.ev (w.prod • x) f = 0) → f = 0
def IsDetCoprimeCardExistsPred : Prop := ∀ (D : PolynomialRingsNs280) c R, ArtinGaloisNs818 D R → c ∈ D.X → IsArtinGaloisEqPred1018 ℝ R c → ∃ s : Finset (matrixLinearDef_768 D.n), s.card ≤ F R ∧ (∀ a ∈ s, a ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ MatrixLinearNs1282 (F R) a) ∧
  IsAbsLtPred38 (F R) fun p v => ∀ (d : ℕ) g, d.Coprime p → ArtinGaloisNs3002 D D d g → ∃ a ∈ s, v.V.valuation (D.pm c * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem (matrixMatrixDef_106 a.1) * D.pm c +
    (1 - D.pm c) * coeff_deg_sum_mem_lem g⁻¹ * coeff_deg_sum_mem_lem (matrixMatrixDef_106 a.1) * (1 - D.pm c)).det = 1
def IsMvpolyPolyIrredExistsPred6 : Prop := MatrixLinearStruct70 fun T m R => ∀ (x : Fin (T.n + 1) → T.R) f, (∀ b, PolynomialRingsNs90 m R (x b)) → AlgebraicIndependent AlgebraicNumbers x →
  (∀ i, IsIntegral (Algebra.adjoin AlgebraicNumbers (Set.range x)) (m.z i)) → PolynomialRingsNs90 m R f → ∃ q : Polynomial (MvPolynomial (Fin (T.n + 1)) AlgebraicNumbers),
    q.Monic ∧ Irreducible q ∧ q.natDegree ≤ F R ∧ (∀ i, PolynomialRingsNs8 (F R) (q.coeff i)) ∧ q.eval₂ (aeval x : _ →ₐ[AlgebraicNumbers] T.R) f = 0
def IsPolynomialRingsEventuallyPred14 : Prop := MatrixLinearStruct70 fun T m R => ∀ f, PolynomialRingsNs90 m R f → (T.artinGaloisDef_1432 f).natDegree ≤ R ∧ (∀ j, PolynomialRingsNs90 m (F R) ((T.artinGaloisDef_1432 f).coeff j)) ∧
  (f ∈ T.polynomial_rings_exists_lem m.Γ → ∃ P : MvPolynomial m.κ AlgebraicNumbers, PolynomialRingsNs8 (F R) P ∧ f = aeval m.z P ∧ ∀ j, T.PolynomialRingsNs64 j f → P.IsHomogeneous j)
def IsCardExistsPred6 : Prop := MatrixLinearStruct70 fun T m R => ∀ (ι : Type) [Fintype ι] (u : ι → T.R) (ξ : T.X), ∀ j ≤ R, Fintype.card ι ≤ R → GeneralPosition ξ →
  (∀ i, u i ∈ T.polynomial_rings_exists_lem m.Γ ∧ T.PolynomialRingsNs64 j (u i) ∧ ∀ l, ArtinGaloisNs2632 ℂ R (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ (u i) / T.ev ξ (u l))) → (∀ x, ∃ i, T.ev x (u i) ≠ 0) →
    ∃ c : AlgebraicNumbers, c ≠ 0 ∧ ∀ i, IsMultiplicativeSpectrumPoint m (F R) (c • u i)
def IsPolynomialRingsEqPred1466 : Prop := ∀ (D : PolynomialRingsNs280) M R y, ArtinGaloisNs818 D R → ConvexMeasureSitesNs M R → D.CombinatoricsGraphNs366 y → IsArtinGaloisEqPred1018 ℝ R y → ∀ i j, PolynomialRingsNs410 (F R) ((S.C D).θ M y i / (S.C D).θ M y j)

end PureShimuraBounds.M
