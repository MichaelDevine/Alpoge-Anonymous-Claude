import Proofs.ArtinGalois.RelativeFormGround
import Proofs.CoreArithmetic.AbelianHeightsNs4CoreArithmeticEq
import Proofs.WittSubspace.CoreArithmeticNs2522WittSubspace174
import Proofs.ArtinGalois.ArtinGaloisNs2628PrimeSpectrumIdeal

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

structure ConvexMeasureNs1172 {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {W : PolynomialRingsNs1366 G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).CoreArithmeticNs222
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  nat_deg_ne_zero_of_coeff_lem : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).nat_deg_ne_zero_of_coeff_lem (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def IsAbelianHeightsExistsPred160 : Prop := IsAbelianHeightsEqPred1064 fun {g _ Γ} X =>
  ∃ (W : PolynomialRingsNs1366 (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), ConvexMeasureNs1172 ψ χ i₀

def IsAbelianHeightsExistsPred264 {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : PolynomialRingsNs1366 g k Γ) (e : AlgebraicNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset AlgebraicNumbers, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def CoreArithmeticNs1424 : Prop := IsAbelianHeightsEqPred1064 fun {_ _ Γ} X => ∀ G (W : PolynomialRingsNs1366 G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, ConvexMeasureNs1172 ψ χ i₀ →
  (∀ e, IsAbelianHeightsExistsPred264 X e → IsAbelianHeightsExistsPred264 W e) ∧ ∀ σ, (∀ b b', W.IsArtinGaloisExistsPred326 σ b b' → X.IsArtinGaloisExistsPred326 σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.IsAbelianHeightsEqZeroPred12 σ p → W.IsAbelianHeightsEqZeroPred12 σ p

noncomputable abbrev matrixDef_636 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : MatrixLinearNs1568 (Fin G) 4) : ℂ :=
  matrixDef_834 4 Ω i b

def IsAbelianHeightsIffPred18 : Prop := ∀ G Γ (W : PolynomialRingsNs1366 G 1 Γ) σ b b', W.WittSubspacePointsNs4 σ (matrixDef_834 4 W.Ω) →
  (W.IsArtinGaloisExistsPred326 σ b b' ↔ Arithmetic2.AbelianHeights.RelativeForm.IsArtinGaloisExistsPred326 (matrixDef_636 W.Ω) σ.1 b b')

def IsFinrankExistsPred196 : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (e : AlgebraicNumbers →+* ℂ) G M (W : PolynomialRingsNs1366 G 1 (ConvexMeasureConeNs2 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → IsAbelianHeightsExistsPred264 W e → ∃ (L : AlgClosureLoc10) (_ : NumberField L) (z : WittSubspaceNs800 G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * coreArithmeticDef_2762 G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L AlgebraicNumbers) ∧
    ∀ σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K),
      (σ.1 ∈ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' L) → W.WittSubspacePointsNs4 σ (matrixDef_834 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' L))

def SchemesCurvesNs426 : Prop := IsAbelianHeightsPropPred14 fun {K _ A e _} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X, Z.MatrixLinearNs1238 X →
  IsAbelianHeightsExistsPred264 X e ∧ ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w) (γ : CoreArithmeticNs92 K) (σ : SchemesCurvesGaloisNs4.ConvexMeasureConeNs2 (e '' K)), ArtinGaloisNs3078 A w → IsNormAbsPrimeLePred E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.IsAbelianHeightsEqZeroPred12 σ E.p

def IsMatrixNeZeroPred : Prop := ∀ [Algebra AlgebraicNumbers ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : MatrixLinearNs1568 (Fin G) 4 → AlgebraicNumbers) (m : ℕ), MatrixLinearNs1282 Ω →
  PolynomialRingsRepresentsNs (algebraMap AlgebraicNumbers ℂ) o (core_arithmetic_nonempty_lem 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → IsMvpolyPolyExistsPred82 (o b) m)) →
    IsSumExistsPred120 (matrixDef_636 Ω) (4 ^ G * m ^ 2)

def IsMvpolyPolyLogHeightExistsPred : Prop := ∀ (L : AlgClosureLoc10) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → IsMvpolyPolyExistsPred82 (y i) m

noncomputable def mvpolyPolyAbsDef_2 {L : AlgClosureLoc10} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) AlgebraicNumbers)[X] := ∑ m, .C (.C (v m : AlgebraicNumbers)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def IsMvpolyPolyMatrixLtPred {G : ℕ} (P : (MvPolynomial (Fin G) AlgebraicNumbers)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) AlgebraicNumbers)))).Separable

def MatrixLinearNs220 {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → MatrixLinearNs1568 (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (core_arithmetic_nonempty_lem 4 Ω a ∘ f) Q = 0) → Q = 0

def IsAbelianHeightsNeZeroPred72 (P : ∀ [Algebra AlgebraicNumbers ℂ] (G M : ℕ) (L : AlgClosureLoc10) [NumberField L], WittSubspaceNs800 G M L → Prop) : Prop :=
  ∀ [Algebra AlgebraicNumbers ℂ] G M (L : AlgClosureLoc10) [NumberField L] (z : WittSubspaceNs800 G M L), z.i = ArtinGaloisStruct12 L → M ≠ 0 →
    4 * (wittSubspaceDef_174 G 4).factorial ∣ M → P G M L z

def IsAbelianHeightsExistsPred58 : Prop := IsAbelianHeightsNeZeroPred72 fun G _ _ _ z => (∃ f, MatrixLinearNs220 z.Ω f) ∧ WittSubspaceStruct6 (matrixDef_636 z.Ω) G

def IsMvpolyPolyLogHeightExistsPred62 : Prop := IsAbelianHeightsNeZeroPred72 fun G _ L _ z => ∀ f i, MatrixLinearNs220 z.Ω f → let δ := wittSubspaceDef_174 G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, IsMvpolyPolyMatrixLtPred (mvpolyPolyAbsDef_2 v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, matrixDef_636 z.Ω b (f none) ≠ 0 →
      (mvpolyPolyAbsDef_2 v).eval₂ (MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 z.Ω) f b)).toRingHom (artin_galois_eq_lem_56 (matrixDef_636 z.Ω) f b i) = 0

def IsFinrankLogExpExistsPred : Prop := ∀ (L : AlgClosureLoc10) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, IsMvpolyPolyMatrixLtPred (mvpolyPolyAbsDef_2 (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      MvpolyPolyStruct58 L δ n u₀ (mvpolyPolyAbsDef_2 (v i)).leadingCoeff (mvpolyPolyAbsDef_2 (v i)).integralNormalization

def abelianHeightsDef_440 (G D : ℕ) : ℕ := let t := G + wittSubspaceDef_174 G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def CardNatDegStruct : Prop := IsAbelianHeightsNeZeroPred72 fun G _ L _ z => ∀ f D, MatrixLinearNs220 z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ abelianHeightsDef_440 G D * (1 + logHeight z.y) ∧ IsSumExistsPred120 (matrixDef_636 z.Ω) n ∧
    ∃ u₀ l Φ, Arithmetic2.AbelianHeights.RelativeForm.PolynomialRingsNs504 (matrixDef_636 z.Ω) f L (wittSubspaceDef_174 G 4) n u₀ l Φ

def ArtinGaloisNs2880 : Prop := IsAbelianHeightsPropPred14 fun {_ _ A e _} c u => ∀ k (Z : AbelianHeightsBoundsNs2 c u k) X G (W : PolynomialRingsNs1366 G 1 _)
  (χ : Hom W X) f, Z.MatrixLinearNs1238 X → Function.Surjective χ.real → MatrixLinearNs220 W.Ω f → letI := e.toAlgebra
    ∃ b, matrixDef_636 W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent AlgebraicNumbers (ncard_supp_eq_zero_of_lin_indep_lem (matrixDef_636 W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).artinGaloisDef_16 ⁻¹ᵁ O

def abelianHeightsDef_208 (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (wittSubspaceDef_174 G 4).factorial)

def abelianHeightsDef_712 (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * coreArithmeticDef_2762 (8 * g) 1 (abelianHeightsDef_208 M₀ (8 * g))
  abelianHeightsDef_440 (8 * g) D * ((C (8 * g + abelianHeightsDef_208 M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + ArtinGaloisNs2628.IsPrimeSpectrumIdealFinrankLePred2 D)))

def IsMonoNeZeroPred : Prop := Arithmetic2.AbelianHeights.CoreArithmeticNs2408.CoreArithmeticStruct500 → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → CoreArithmeticNs1016 G M fun d => C (G + M + d)) → IsTensorLiouvilleExistsPred (abelianHeightsDef_712 M₀ C)

structure CoreArithmeticNs2976 : Prop where
  artin_galois_eq_lem_6468 : IsAbelianHeightsExistsPred160
  core_arithmetic_eq_lem_12216 : CoreArithmeticNs1424
  schemes_curves_eq_lem_510 : IsAbelianHeightsIffPred18
  artin_galois_eq_lem_10260 : IsFinrankExistsPred196
  schemes_curves_eq_lem_1684 : SchemesCurvesNs426
  schemes_curves_eq_lem_3618 : IsMatrixNeZeroPred
  clear : IsMvpolyPolyLogHeightExistsPred
  abelian_heights_eq_lem_676 : IsAbelianHeightsExistsPred58
  polynomial_rings_eq_lem_6204 : IsMvpolyPolyLogHeightExistsPred62
  schemes_curves_eq_lem_934 : IsMvpolyPolyLogHeightExistsPred → IsFinrankLogExpExistsPred
  denominator : IsMatrixNeZeroPred → IsMvpolyPolyLogHeightExistsPred → IsMvpolyPolyLogHeightExistsPred62 → IsFinrankLogExpExistsPred → CardNatDegStruct
  genericPoint : ArtinGaloisNs2880
  core_arithmetic_eq_lem_1296 : IsAbelianHeightsExistsPred160 → CoreArithmeticNs1424 → IsAbelianHeightsIffPred18 → IsFinrankExistsPred196 → SchemesCurvesNs426 → IsAbelianHeightsExistsPred58 → CardNatDegStruct →
    ArtinGaloisNs2880 → IsMonoNeZeroPred

theorem CoreArithmeticNs2976.core_arithmetic_eq_lem_14858 (P : CoreArithmeticNs2976) : IsMonoNeZeroPred :=
  P.core_arithmetic_eq_lem_1296 P.artin_galois_eq_lem_6468 P.core_arithmetic_eq_lem_12216 P.schemes_curves_eq_lem_510 P.artin_galois_eq_lem_10260 P.schemes_curves_eq_lem_1684 P.abelian_heights_eq_lem_676
    (P.denominator P.schemes_curves_eq_lem_3618 P.clear P.polynomial_rings_eq_lem_6204 (P.schemes_curves_eq_lem_934 P.clear)) P.genericPoint

end CoreArithmeticNs2522.RelativeForm
