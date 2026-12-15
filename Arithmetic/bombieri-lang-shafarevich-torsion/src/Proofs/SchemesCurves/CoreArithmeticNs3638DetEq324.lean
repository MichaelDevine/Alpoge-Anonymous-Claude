import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.MatrixLinear.CombinatoricsGraphNs30MatrixLinearEq
import Proofs.MatrixLinear.CoreArithmeticNs2522ContMatrixExists
import Proofs.PolynomialRings.CoreArithmeticNs3638SchemesCurvesEq

namespace CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638

open CoreArithmeticNs1168.K PolynomialRingsNs410 SchemesCurvesGaloisNs4 CategoryTheory AlgebraicGeometry Matrix

open private matrix_linear_prop_of_cont_lem_8 from Proofs.MatrixLinear.CoreArithmeticNs2522ContMatrixExists

variable {K : AlgClosureLoc10} [NumberField K] {A : SchemesCurvesNs602 K} {e : AlgebraicNumbers →+* ℂ} {m k : ℕ} {c : WittSubspaceNs1084 A.X (Fin m)}
  {U : A.X.left.Opens} {t : Fin (dim A) → Γ(A.X.left, U)} {u : (Fin (dim A) → ℂ) →+ ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))}

omit [NumberField K] in
theorem det_eq_lem_324 (hu : SchemesCurvesStruct78 (U := U) t u) (Z : AbelianHeightsBoundsNs2 c u k) : CoreArithmeticNs1650.CoreArithmeticNs2796.SchemesCurvesNs116 (CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) Z.Ω Z.cover :=
  ⟨rfl, Z.absDef_314, ⟨fun a z => SchemesCurvesNs286.T.abs_iff_lem_32.2 (Z.kernel a z), k, Z.ne_zero, fun _ hl =>
    (SchemesCurvesNs286.T.abs_iff_lem_32.1 hl).elim fun l' h => h ▸ Z.exponent l'⟩, U, t, u, Z.linear, ⟨hu.1, hu.2, hu.3, hu.4⟩,
    Z.det_ne_zero, Z.schemes_curves_eq_lem_2768⟩

omit [NumberField K] in
theorem artin_galois_eq_lem_36 (Z : AbelianHeightsBoundsNs2 c u k)
    {φ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) →* Module.End ℤ (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers)))} (ga : CoreArithmeticNs3620.J.PolynomialRingsNs2238 Z.Ω Z.cover φ)
    (mor : ∀ σ P, (φ σ P).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16) (σ : ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K)) :
    ∃ F, ComplexAnalyticNs154 Z.Ω 1 F ∧ (∀ l, Z.cover l = 0 → mvpoly_poly_eq_lem_4 1 (16 • l) F = F) ∧ ∀ n : ℕ, n ≠ 0 →
      ∃ (U : V (Fin (dim A)) →ₗ[ℝ] V (Fin (dim A))) (d : ℂ), ∀ a, Z.cover (n • a) = 0 →
        φ σ (Z.cover a) = Z.cover (U a) ∧ σ.1 (CoreArithmeticNs1748 Z.Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, Z.cover (n • b) = 0 → σ.1 (ex (16 * sym a b)) = ex (16 * sym (U a) (U b)) := by
  have polynomial_rings_iff_lem_218 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  obtain ⟨B, F, int, artin_galois_prop_lem_1672, law⟩ := CoreArithmeticNs3620.J.MatrixLinearNs1932.conj ga polynomial_rings_iff_lem_218
  have pr := CoreArithmeticNs3620.J.MatrixLinearNs1932.matrix_linear_prop_lem_90 polynomial_rings_iff_lem_218 int fun n n₀ => (law n n₀).imp fun U ⟨_, h⟩ a o => ⟨(h a o).1, (h a o).2.2⟩
  obtain ⟨w, hw, period, conj⟩ := sum_le_lem_96 Z ga mor polynomial_rings_iff_lem_218
  have pair := matrix_linear_prop_of_cont_lem_8 ga polynomial_rings_iff_lem_218 hw period conj
  obtain rfl := CoreArithmeticNs3620.J.MatrixLinearNs1932.matrix_linear_eq_lem_9200 ga polynomial_rings_iff_lem_218 pr pair
  have eq (a b) : SchemesCurvesNs286.T.SchemesCurvesNs546.artin_galois_le_lem_2234 (dim A) a b = 16 * sym a b := rfl
  refine ⟨F, (artin_galois_prop_lem_1672 eq).1, (artin_galois_prop_lem_1672 eq).2, fun n n₀ => (law n n₀).imp fun U => .imp fun d h a o =>
    ⟨(h a o).1.2, (h a o).2.1, fun b q => ((h a o).2.2 b q).trans ?_⟩⟩
  rw [eq, Complex.ofReal_mul, Complex.ofReal_ofNat]

theorem core_arithmetic_prop_lem_2340 (hu : SchemesCurvesStruct78 (U := U) t u) (Z : AbelianHeightsBoundsNs2 c u k) :
    ∃ X : CombinatoricsGraphNs30 (dim A) k (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (ConvexMeasureConeNs2 (e '' K)), X.Ω = Z.Ω ∧ X.map = Z.cover ∧
      ∀ σ P, (X.action σ P).artinGaloisDef_16 = specMap (σ.1 : ℂ →+* ℂ) ≫ P.artinGaloisDef_16 := by
  obtain ⟨φ, ga, mor, -⟩ := matrix_linear_eq_lem_12966 (det_eq_lem_324 hu Z)
  have statement_type_bridge : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K) = ArtinGaloisNs790.ConvexMeasureConeNs2 (e '' K) := by ext; rfl
  let f := (MulEquiv.subgroupCongr statement_type_bridge).toMonoidHom
  let X : CombinatoricsGraphNs30 (dim A) k (ArtinGaloisNs1088 A (e.comp (algebraMap K AlgebraicNumbers))) (SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)) :=
    { Ω := Z.Ω
      map := Z.cover
      action := φ.comp f
      absDef_314 := Z.absDef_314
      ne_zero := Z.ne_zero
      surjective := (det_eq_lem_324 hu Z).combinatorics_graph_eq_lem_462
      integral := Z.kernel
      exponent := Z.exponent
      conjugate := fun σ => artin_galois_eq_lem_36 Z ga mor (f σ) }
  exact ⟨X, rfl, rfl, fun σ P => mor (f σ) P⟩

end CoreArithmeticNs2522.AbelianHeightsNs4.CoreArithmeticNs3638
