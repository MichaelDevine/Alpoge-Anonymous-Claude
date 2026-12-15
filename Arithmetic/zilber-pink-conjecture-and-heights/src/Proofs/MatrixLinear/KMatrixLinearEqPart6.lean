import Proofs.CoreArithmetic.KPolynomialRingsNs1906
import Proofs.MatrixLinear.LMatrixLinearEqPart2

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.K
open PureShimura Matrix Complex
variable {s : Sc} {i j k l n m : ℕ} {K α E : Type} [Field K] [MatrixLinearNs44 K E] {T : CoreArithmeticNs1748 K} {L : MatrixMatrixSumStruct n} {D : PolynomialRingsNs280}
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730 tensorKronecker)

theorem matrix_linear_eq_lem_12298 [MatrixLinearTypeclass T] [ArtinGaloisNs1484 T s] [Field E] [PolynomialRingsNs1660 K E] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K E) i] [PolynomialRingsNs1906 s D.L j] : CoreArithmeticNs2824 T s (fun _ (g : CoreArithmeticNs1920 D.n E) => N.MatrixLinearNs34 D g) (max i j + 16) :=
  have h := (inferInstance : CoreArithmeticNs2824 T s (fun _ (g : CoreArithmeticNs1920 D.n E × Unit) => IsUnit g.1.det ∧ ∀ x, g.1 * ad D.L E x = ad D.L E (g.1 *ᵥ x) * g.1) _)
  (h.comp _ _ _ (h' := subsetEqualIndicator h.c)).up'
instance CoreArithmeticNs2824.polynomial_rings_eq_lem_90 [MatrixLinearTypeclass T] [ArtinGaloisNs1484 T s] [Field E] [PolynomialRingsNs1660 K E] [CoreArithmeticNs1070 s (diff_deriv_eq_lem K E) i] [PolynomialRingsNs1906 s D.L j] [MatrixLinearNs44 K α] {f : α → CoreArithmeticNs1920 D.n E} [IsCoeffExistsPred14 T s f k] :
    CoreArithmeticNs2824 T s (fun _ a => N.MatrixLinearNs34 D (f a)) (max (max i j + 16) k + 2) := matrix_linear_eq_lem_12298.coeff_eq_lem_6 α f k
variable [ArtinGaloisNs1484 IsArtinGaloisLePred46 s] [MatrixLinearNs44 ℝ α]
theorem matrix_linear_mem_lem_1162 [PolynomialRingsNs1906 s D.L j] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ y => y ∈ matrix_linear_nonempty_lem_12 D.L) (j + 23) :=
  have h := (inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (y : IsPolynomialRingsEqPred490 D.n ℝ × Unit) => ad D.L ℝ y.1 ^ 3 = -ad D.L ℝ y.1 ∧ (D.exp_norm_exists_lem_6 y.1).PosDef) _)
  (h.comp _ _ _ (h' := subsetEqualIndicator h.c)).up'
instance CoreArithmeticNs2824.matrix_linear_nonempty_lem_12 [PolynomialRingsNs1906 s D.L j] {f : α → IsPolynomialRingsEqPred490 D.n ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ∈ matrix_linear_nonempty_lem_12 D.L) (max (j + 23) i + 2) := matrix_linear_mem_lem_1162.coeff_eq_lem_6 α f i
instance CoreArithmeticNs2824.pp [PolynomialRingsNs1906 s D.L j] {f g : α → IsPolynomialRingsEqPred490 D.n ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g k] :
    CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ∈ D.pp (g a)) (max j (max i k) + 14) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (S := fun _ v y => ∃ x, ad D.L ℝ y *ᵥ x = v) inferInstance α f g i k).up'
instance CoreArithmeticNs2824.polynomial_rings_prop_lem_2038 [PolynomialRingsNs1906 s D.L j] {f : α → CoreArithmeticNs1920 D.n ℂ} {g : α → IsPolynomialRingsEqPred490 D.n ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g k] :
    CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => D.WittSubspacePointsNs4 (f a) (g a)) (max j (max i k) + 30) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (S := fun _ v y => D.pm y * v * (1 - D.pm y) = 0 ∧ (1 - D.mvpoly_poly_coeff_ne_zero_lem y) * v * D.mvpoly_poly_coeff_ne_zero_lem y = 0) inferInstance α f g i k).up'
instance PolynomialRingsNs1076.co [PolynomialRingsNs1906 s D.L j] : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ => D.co p.1 p.2) (j + 50) :=
  ⟨(inferInstance : CoreArithmeticNs2252 IsArtinGaloisLePred46 s (fun p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ =>
    I • ((D.pm p.2 * D.pm p.1 + (1 - D.pm p.2) * (1 - D.pm p.1))⁻¹ *ᵥ (D.pm p.2 *ᵥ mvpoly_poly_eq_lem_10 p.1))) _).up'⟩
variable [complexAnalyticDef_62 s D j]
omit [MatrixLinearNs44 ℝ α] in
theorem matrix_linear_exists_lem_900 : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ y => y ∈ D.X) (j + 45) :=
  (inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (y : IsPolynomialRingsEqPred490 D.n ℝ) => ∃ b : IsPolynomialRingsEqPred490 D.n ℝ, ((1 + ad D.L ℝ D.y₀ ^ 2) *ᵥ b = 0 ∧
    PosDef (D.exp_norm_exists_lem_6 D.y₀ * (1 - ad D.L ℝ b ^ 2) : CoreArithmeticNs1920 D.n ℝ)) ∧
    ((1 - ad D.L ℝ b)⁻¹ * (1 + ad D.L ℝ b)) *ᵥ D.y₀ = y) _).up'.polynomial_rings_eq_lem_78 fun _ y => by
      exact (Set.ext_iff.1 (L.matrix_linear_eq_lem_10916 _ D.L _ D.mem).1.image_eq y).symm
instance CoreArithmeticNs2824.matrix_linear_prop_of_mvpoly_poly_lem_2 {f : α → IsPolynomialRingsEqPred490 D.n ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => f a ∈ D.X) (max (j + 45) i + 2) := matrix_linear_exists_lem_900.coeff_eq_lem_6 α f i
instance CoreArithmeticNs2824.mvpoly_poly_tot_deg_exists_lem_18 {f : α → CoreArithmeticNs1920 D.n ℝ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s f i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => CoreArithmeticNs1730 D (f a)) (max i j + 55) :=
  ((inferInstance : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ (g : CoreArithmeticNs1920 D.n ℝ × Unit) => N.MatrixLinearNs34 D g.1 ∧ ∀ y ∈ D.X, g.1 *ᵥ y ∈ D.X) _).matrix_linear_eq_lem_8964
    (S := fun _ g _ => CoreArithmeticNs1730 D g) α f (fun _ => ()) i i (v := ⟨⟨(CoreArithmeticNs2824.const (h := ⟨Fintype.card_sum.trans_le
      (CoreArithmeticNs1070.core_arithmetic_mem_lem_6 (IsCoeffExistsPred14.p (T := IsArtinGaloisLePred46) (f := f)).g.c).le⟩)).polynomial_rings_eq_lem_78 fun _ _ => iff_true_intro rfl⟩⟩)).up'
section
variable {x y : α → IsPolynomialRingsEqPred490 D.n ℝ} [u : IsCoeffExistsPred14 IsArtinGaloisLePred46 s x k] [v : IsCoeffExistsPred14 IsArtinGaloisLePred46 s y l]
instance CoreArithmeticNs2824.matrix_linear_iff_lem_826 {g : α → CoreArithmeticNs1920 D.n ℂ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => N.IsTensorLiouvilleMemPred2 D (g a) (x a) (y a)) (max (max i j) (max k l) + 55) :=
  (CoreArithmeticNs2824.matrix_linear_eq_lem_8964 (S := fun _ g (p : IsPolynomialRingsEqPred490 D.n ℝ × IsPolynomialRingsEqPred490 D.n ℝ) => p.2 ∈ D.X ∧ D.mvpoly_poly_coeff_ne_zero_lem p.2 *ᵥ (mvpoly_poly_eq_lem_10 p.2 - g *ᵥ mvpoly_poly_eq_lem_10 p.1) = mvpoly_poly_eq_lem_10 p.2 - g *ᵥ mvpoly_poly_eq_lem_10 p.1)
    inferInstance α g (fun a => (x a, y a)) i _ (v := ⟨u.p.mk' v.p⟩)).up'
instance CoreArithmeticNs2824.mvpoly_poly_eq_lem_4 {g : α → IsPolynomialRingsEqPred490 D.n ℂ} [IsCoeffExistsPred14 IsArtinGaloisLePred46 s g i] : CoreArithmeticNs2824 IsArtinGaloisLePred46 s (fun _ a => D.SchemesCurvesNs116 (g a) (x a) (y a)) (max (max i j) (max k l) + 80) :=
  (CoreArithmeticNs2824.matrix_linear_iff_lem_826 (g := fun a => D.e2 (g a))).up'
end
instance PolynomialRingsNs1076.detDef_26 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (fun p : CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ => D.detDef_26 p.1 p.2) (j + 70) :=
  ⟨(CoreArithmeticNs2252.comp₂ (g := fun (g : CoreArithmeticNs1920 D.n ℂ) ξ => (D.mvpoly_poly_coeff_ne_zero_lem D.y₀ * g * D.e2 ξ * D.mvpoly_poly_coeff_ne_zero_lem D.y₀ + (1 - D.mvpoly_poly_coeff_ne_zero_lem D.y₀)).det) CoreArithmeticNs2252.polynomialRingsDef_1072 _ Prod.fst
    (fun p : CoreArithmeticNs1920 D.n ℂ × IsPolynomialRingsEqPred490 D.n ℝ => D.co D.y₀ p.2) _ _).up'⟩
instance PolynomialRingsNs1076.mvpoly_poly_supp_eq_zero_lem_18 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (D.co D.y₀) (j + 55) := ⟨(PolynomialRingsNs1076.co.p.comp₂ _ (fun _ => D.y₀) (fun y => y) _ _).up'⟩
instance PolynomialRingsNs1076.tensorKronecker : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (tensorKronecker D) (j + 62) :=
  ⟨(CoreArithmeticNs2252.comp (g := fun ξ : IsPolynomialRingsEqPred490 D.n ℂ => D.e2 (-star ξ)) PolynomialRingsNs1076.mvpoly_poly_coeff_ne_zero_lem.p _ (D.co D.y₀) _ (h' := ⟨PolynomialRingsNs1076.mvpoly_poly_supp_eq_zero_lem_18.p⟩)).up'⟩
instance PolynomialRingsNs1076.matrixMatrixDef_4 : PolynomialRingsNs1076 IsArtinGaloisLePred46 s (CombinatoricsGraphNs1064.matrixMatrixDef_4 D) (j + 85) :=
  ⟨(PolynomialRingsNs1076.core_arithmetic_le_lem_4224.p.comp _ _ _ (h' := ⟨PolynomialRingsNs1076.detDef_26.p.comp₂ _ (CombinatoricsGraphNs1064.tensorKronecker D) (fun y => y) _ _ (u := ⟨PolynomialRingsNs1076.tensorKronecker.p⟩)⟩)).up'⟩

example {R : ℕ} (matrixMatrixDef_114 : IsPolynomialRingsEqPred648) (h : ArtinGaloisNs818 D R) : MatrixLinearNs1698 (A 150 R) fun b : ℝ => ∀ y ∈ D.X, ‖y‖ * CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ≤ b ∧ ‖D.co D.y₀ y‖ ≤ b := by
  have := matrixMatrixDef_114.coreArithmeticDef_2880 h.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 h.1) D 0 := ⟨h⟩
  exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 h.1) 150

end PureShimuraBounds.K
