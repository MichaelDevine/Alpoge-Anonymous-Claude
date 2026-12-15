module
public import Proofs.ArtinGalois.RelativeFormWittSubspaceNs884
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.RelativeForm
open Neron Dual CoreArithmeticNs2408 NumberField IsDedekindDomain Module Polynomial
open scoped NNReal ENNReal

abbrev Ground : Type := IntermediateField ℚ ArtinGaloisStruct462

def IsMvpolyPolyExistsPred82 (c : ArtinGaloisStruct462) (n : ℕ) : Prop := ∃ c', IsIntegral ℤ c' ∧ c * c' = n

variable {G g : ℕ}

def IsMvpolyPolyCoeffMemPred4 (L : Ground) (P : MvPolynomial (Fin G) ArtinGaloisStruct462) : Prop := ∀ d, P.coeff d ∈ L ∧ IsIntegral ℤ (P.coeff d)

abbrev abelianHeightsDef_36 (u₀ : Fin G → ℤ) : MvPolynomial (Fin G) ArtinGaloisStruct462 →+* ArtinGaloisStruct462 := MvPolynomial.eval fun i => u₀ i

structure MvpolyPolyStruct58 (L : Ground) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : MvPolynomial (Fin G) ArtinGaloisStruct462)
    (Φ : (MvPolynomial (Fin G) ArtinGaloisStruct462)[X]) : Prop where
  monic : Φ.Monic
  degree : Φ.natDegree ≤ δ
  matrix_linear_mem_lem_64 : IsMvpolyPolyCoeffMemPred4 L l ∧ ∀ i, IsMvpolyPolyCoeffMemPred4 L (Φ.coeff i)
  leading : IsMvpolyPolyExistsPred82 (abelianHeightsDef_36 u₀ l) n
  simple : ∃ a b r, (∀ i, IsMvpolyPolyCoeffMemPred4 L (coeff a i) ∧ IsMvpolyPolyCoeffMemPred4 L (coeff b i)) ∧ a * Φ + b * derivative Φ = C r ∧
    IsMvpolyPolyExistsPred82 (abelianHeightsDef_36 u₀ r) n

variable [Algebra ArtinGaloisStruct462 ℂ]

abbrev ArtinGaloisStruct12 (K : Ground) : K →+* ℂ := (algebraMap ArtinGaloisStruct462 ℂ).comp (algebraMap K ArtinGaloisStruct462)

def ConvexMeasureFixedNs (σ : ℂ ≃+* ℂ) (L : Ground) : Prop := ∀ c, σ (ArtinGaloisStruct12 L c) = ArtinGaloisStruct12 L c

def IsMvpolyPolyExistsPred264 {J : Type} (t : J → ℂ) (y : ℂ) : Prop :=
  IsAlgebraic (IntermediateField.adjoin ArtinGaloisStruct462 (Set.range t)) y

def IsMvpolyPolySuppEqPred (s : ArtinGaloisDefsNs6) (w : Valuation ℂ ℝ≥0) {J : Type} (T : J → ℂ) : Prop :=
  ∀ P : MvPolynomial J ArtinGaloisStruct462, w (MvPolynomial.aeval T P) = P.support.sup fun d => s.v (P.coeff d)

def value_2 {F : Type} [Field F] (φ : F) (x : Fin g → F) (χ : F →+* ℂ) (D : Fin g → Derivation ArtinGaloisStruct462 ℂ ℂ) : ℂ :=
  χ φ * (Matrix.of fun k j => D k (χ (x j))).det

structure SumStruct144 (L : Ground) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → ArtinGaloisStruct462) : Prop where
  matrix_linear_mem_lem_64 : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, ¬ConvexMeasureFixedNs σ L → ∑ j, σ (algebraMap ArtinGaloisStruct462 ℂ (θ j)) * algebraMap ArtinGaloisStruct462 ℂ (θ' j) = 0

section
variable {W ι : Type} (p : W → ι → ℂ)

def IsArtinGaloisExistsPred326 (σ : ℂ ≃+* ℂ) (b b' : W) : Prop := ∃ κ : ℂ, (fun i => σ (p b i)) = κ • p b'

def WittSubspaceNs60 (B : Subfield ℂ) (b : W) : Prop := ∀ i j, p b i / p b j ∈ B

def IsSumExistsPred120 [Add W] [Fintype ι] (n : ℕ) : Prop := ∃ (S : ι × ι → (ι × ι) × ι × ι → ArtinGaloisStruct462) (T : ι × ι → ι × ι → ArtinGaloisStruct462),
  (∀ a t, IsIntegral ℤ (S a t)) ∧ (∀ t a, IsIntegral ℤ (T t a)) ∧ ∀ b c, ∃ y : ι → ℂ,
    (∀ a : ι × ι, p (b + c) a.1 * y a.2 = ∑ t, S a t • (p b t.1.1 * p b t.1.2 * (p c t.2.1 * p c t.2.2))) ∧
    ∀ t : ι × ι, n * (p b t.1 ^ 2 * p c t.2 ^ 2) = ∑ a, T t a • (p (b + c) a.1 * y a.2)

def WittSubspaceStruct6 (G : ℕ) : Prop := ∀ e : Option (Option (Fin G)) → ι, ∃ (P : MvPolynomial _ ArtinGaloisStruct462) (d : ℕ), P ≠ 0 ∧
  P.IsHomogeneous d ∧ ∀ b, MvPolynomial.aeval (p b ∘ e) P = 0

variable (f : Option (Fin G) → ι)

def artin_galois_eq_lem_56 (b : W) (i : ι) : ℂ := p b i / p b (f none)

def ncard_supp_eq_zero_of_lin_indep_lem (b : W) (i : Fin G) : ℂ := artin_galois_eq_lem_56 p f b (f (some i))

def PolynomialRingsNs504 (L : Ground) (δ n : ℕ) (u₀ : Fin G → ℤ) (l : ι → MvPolynomial (Fin G) ArtinGaloisStruct462)
    (Φ : ι → (MvPolynomial (Fin G) ArtinGaloisStruct462)[X]) : Prop := ∀ i, MvpolyPolyStruct58 L δ n u₀ (l i) (Φ i) ∧ ∀ b, p b (f none) ≠ 0 →
  (Φ i).eval₂ (MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem p f b)).toRingHom (MvPolynomial.aeval (ncard_supp_eq_zero_of_lin_indep_lem p f b) (l i) * artin_galois_eq_lem_56 p f b i) = 0
end

variable {K : Ground} (A : AbelianVariety K)

variable {A} in
def IsImage (σ : ℂ ≃+* ℂ) (P P' : A.points_2 (ArtinGaloisStruct12 K)) : Prop := ∃ h, A.schemesCurvesDef_530 (σ : ℂ →+* ℂ) h P = P'

structure CombinatoricsGraphNs30 (L : Ground) (W ι : Type) [AddCommGroup W] [Fintype ι] (G δ n : ℕ) where
  p : W → ι → ℂ
  down : W →+ A.points_2 (ArtinGaloisStruct12 K)
  up : A.points_2 (ArtinGaloisStruct12 K) → W
  f : Option (Fin G) → ι
  le : K ≤ L
  ne : n ≠ 0
  combinatorics_graph_ne_zero_lem_304 : ∀ b, p b ≠ 0
  down_up : ∀ a, down (up a) = a
  prop_fld_2166 : ∀ σ, ConvexMeasureFixedNs σ L → ∀ b, ∃ b', IsArtinGaloisExistsPred326 p σ b b'
  prop_fld_1766 : ∀ σ, ConvexMeasureFixedNs σ L → ∀ b b' c c', IsArtinGaloisExistsPred326 p σ b b' → IsArtinGaloisExistsPred326 p σ c c' → IsArtinGaloisExistsPred326 p σ (b - c) (b' - c')
  prop_fld_108 : ∀ σ, ConvexMeasureFixedNs σ L → ∀ b b', IsArtinGaloisExistsPred326 p σ b b' → IsImage σ (down b) (down b')
  prop_fld_1880 : ∀ σ, ConvexMeasureFixedNs σ L → ∀ a a', IsImage σ a a' → IsArtinGaloisExistsPred326 p σ (up a) (up a')
  schemes_curves_eq_lem_3618 : IsSumExistsPred120 p n
  dependent : WittSubspaceStruct6 p G
  equations : ∃ u₀ l Φ, PolynomialRingsNs504 p f L δ n u₀ l Φ
  generic : ∃ b χ, p b (f none) ≠ 0 ∧ AlgebraicIndependent ArtinGaloisStruct462 (ncard_supp_eq_zero_of_lin_indep_lem p f b) ∧ IsArtinGaloisPropPred76 (down b) χ

def IsArtinGaloisExistsPred164 (φ : A.SchemesCurvesStruct8) (x : Fin g → A.SchemesCurvesStruct8) : Prop :=
  (∀ (P : A.points_2 (ArtinGaloisStruct12 K)) χ, IsArtinGaloisPropPred76 P χ →
    ∃ χ', IsArtinGaloisPropPred76 (-P) χ' ∧ ∀ y, χ' y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range χ)) ∧
  ∀ (P R : A.points_2 (ArtinGaloisStruct12 K)) χ χ' (B : IntermediateField ArtinGaloisStruct462 ℂ), IsArtinGaloisPropPred76 P χ → IsArtinGaloisPropPred76 R χ' → (∀ y, χ' y ∈ B) →
    AlgebraicIndependent B (χ ∘ x) → ∃ ζ, IsArtinGaloisPropPred76 (P + R) ζ ∧
      (∀ y, ζ y ∈ IntermediateField.adjoin ArtinGaloisStruct462 (Set.range χ ∪ Set.range χ')) ∧ ∀ D : Fin g → Derivation ArtinGaloisStruct462 ℂ ℂ,
        (∀ k y, D k (χ' y) = 0) → value_2 φ x ζ D = value_2 φ x χ D ∨ value_2 φ x ζ D = -value_2 φ x χ D

omit [Algebra ArtinGaloisStruct462 ℂ]

def IsTensorLiouvilleExistsPred (c : ℕ → ℕ → ℕ) : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K)
  (S : Finset (HeightOneSpectrum (𝓞 K))), (∀ w ∉ S, A.IsIdealPrimeSpectrumEqZeroPred w) → A.dim ≠ 0 →
    ∃ (_ : Algebra ArtinGaloisStruct462 ℂ) (L : Ground) (_ : NumberField L) (W ι : Type) (_ : AddCommGroup W) (_ : Fintype ι)
      (G δ n : ℕ), Nonempty (CombinatoricsGraphNs30 A L W ι G δ n) ∧ Fintype.card ι * δ ≤ c A.dim (finrank ℚ K) ∧
        max (Real.log n) (Real.log |(discr L : ℝ)|) ≤ c A.dim (finrank ℚ K) *
          (1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|)

end Arithmetic2.AbelianHeights.RelativeForm
