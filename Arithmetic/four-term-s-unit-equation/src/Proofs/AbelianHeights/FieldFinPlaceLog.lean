import Proofs.PolynomialRings.ExplicitInequalitiesBounded2
import Proofs.CoreArithmetic.CoreArithmeticNs862SumStruct104

noncomputable section
namespace Arithmetic2.LevelSeven.Field
open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

section WittSubspaceNs958
def IsFinPlaceLogHeightFinrankExistsPred (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ Bounded2 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def count_2 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def IsSeparableCoeffNatDegLePred6 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (count_2 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def AbelianHeightsStruct164 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def IsArtinGaloisIffPred50 (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    FinrankCoeffTotDegStruct m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end WittSubspaceNs958

def IsPrimeSpectrumValExistsPred4 {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := count_2 fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * polynomialRingsDef_12 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * polynomialRingsDef_988 G n + 1)).sup fun p =>
    A p.1 (coreArithmeticDef_438 n) p.2 (2 * polynomialRingsDef_12 n)) * (1 + G' (d * polynomialRingsDef_988 G n) * (1 + polynomialRingsDef_988 G n)) + (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 7)
def WittSubspaceNs38 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsPolynomialRingsPropPred2 s →
    (IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * polynomialRingsDef_12 ((e 3 + 3) ^ 3) : ℕ) * IsPrimeSpectrumValExistsPred4 s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)

section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : Bounded2 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  combinatorics_graph_eq_lem_462 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y
  point : IsPolynomialRingsPropPred2 s ∧ (∀ i, s i = b * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def ConvexMeasurePermNs : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ coreArithmeticDef_438 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def CoreArithmeticNs150 : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure CoreArithmeticNs230 (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 1 Polynomial.X i)
  combinatorics_graph_eq_lem_462 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y
  cover : ConvexMeasurePermNs n f ∧ CoreArithmeticNs150 c f Φ
  field : MatrixLinearNs232 k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ IsPolynomialRingsPropPred2 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y)
def FewOptimal {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ Place k v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / sumDef_10 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def absDef_86 (P : MvPolynomial (Fin 2) k) : Prop := ConvexMeasureSitesNs2 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, ConvexMeasureSitesNs2 n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def CoreArithmeticNs156 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], absDef_86 n f Φ Q P) ∧ (∀ i a j, absDef_86 n f Φ Q (E i a j)) ∧ ConvexMeasureSitesNs2 n k Q A ∧ ConvexMeasureSitesNs2 n k Q U ∧
  A.totalDegree + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * f.natDegree ∧ r.Monic ∧ ConvexMeasureSitesNs2 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ polynomialRingsDef_12 n * E i a 6) * φ ^ (polynomialRingsDef_12 n / sumDef_10 a) - π ^ (polynomialRingsDef_12 n / sumDef_10 a) * E i a 5)
def IsMvpolyPolyProdExistsPred (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end

def CoreArithmeticNs2054 (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y

def MatrixLinearNs2764 : Prop := ∀ e C, IsFinPlaceLogHeightFinrankExistsPred e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsPolynomialRingsPropPred2 s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ Bounded2 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * IsPrimeSpectrumValExistsPred4 s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def CoreArithmeticNs502 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  Bounded2 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → IsPolynomialRingsPropPred2 s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def MatrixLinearNs118 : Prop := CoreArithmeticNs2054 fun n Ψ c _ _ _ => ∃ f, ConvexMeasurePermNs n f ∧ CoreArithmeticNs150 c f (map (Int.castRingHom ℂ) Ψ)
def MatrixLinearNs30 : Prop := CoreArithmeticNs2054 fun n Ψ c _ _ _ => ∀ f, ConvexMeasurePermNs n f → CoreArithmeticNs150 c f (map (Int.castRingHom ℂ) Ψ) →
  IsMvpolyPolyProdExistsPred n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CoreArithmeticNs230 n c f Φ L x y
def Count2 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CoreArithmeticNs230 n c f Φ L x y → FewOptimal c f Φ x y ∨ IsPolynomialRingsEqPred1046 fun i => algebraMap L (AlgebraicClosure L) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i)
def CoreArithmeticNs3330 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  CoreArithmeticNs230 n c f Φ L x y → FewOptimal c f Φ x y → CoreArithmeticNs156 n c f Φ fun _ => True
def WittSubspaceNs904 : Prop := CoreArithmeticNs2054 fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → IsPolynomialRingsEqPred1046 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) → IsPolynomialRingsEqPred1046 fun i => algebraMap F (AlgebraicClosure F) (s i)
def IsWittSubspaceExistsPred2 : Prop := CoreArithmeticNs2054 fun n Ψ c _ _ _ => ∀ G f, CombinatoricsGraphNs908 G → ConvexMeasurePermNs n f →
  (IsMvpolyPolyProdExistsPred n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => CoreArithmeticNs156 n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), FinrankCoeffTotDegStruct (polynomialRingsDef_988 G n) (polynomialRingsDef_988 G n) E ∧
    IsMvpolyPolyProdExistsPred n Ψ fun Φ : MvPolynomial (Fin 2) E => CoreArithmeticNs156 n c f Φ fun q => logHeight₁ q ≤ polynomialRingsDef_988 G n
def CombinatoricsGraphNs26 : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → CoreArithmeticNs156 n c f Φ Q → CoreArithmeticNs156 n c f (map i Φ) Q'
def FinrankStruct124 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → IsPrimeSpectrumValExistsPred4 (i ∘ s) / finrank ℚ M ≤ IsPrimeSpectrumValExistsPred4 s / finrank ℚ F
def WittSubspaceNs960 : Prop := CoreArithmeticNs2054 fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, ConvexMeasurePermNs n f → eval ![x, y] Φ = 0 →
  (CoreArithmeticNs156 n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + polynomialRingsDef_480 n) ^ 3 ∨
    polynomialRingsDef_12 n * (count_2 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (polynomialRingsDef_12 n + 1) * ht x ≤
      polynomialRingsDef_12 n * IsPrimeSpectrumValExistsPred4 s / finrank ℚ F + (J + polynomialRingsDef_480 n) ^ 6 + polynomialRingsDef_12 n * f.natDegree * ht x
def CoreArithmeticNs152 : Prop := CoreArithmeticNs2054 fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, ConvexMeasurePermNs n f → Polynomial.aeval x f = 0 → ht x ≤ polynomialRingsDef_480 n

def IsArtinGaloisEqPred1396 : Prop := IsFinrankCoeffValExistsPred → IsInjNatDegEqPred → CoreArithmeticNs862.SumStruct104 → Count2
def IsAbelianHeightsEqPred1060 : Prop := ∀ e C G G' A, IsFinPlaceLogHeightFinrankExistsPred e C → IsSeparableCoeffNatDegLePred6 A → CombinatoricsGraphNs908 G → IsArtinGaloisIffPred50 G' → AbelianHeightsStruct164 → MatrixLinearNs2764 → CoreArithmeticNs502 →
  MatrixLinearNs118 → MatrixLinearNs30 → Count2 → CoreArithmeticNs3330 → WittSubspaceNs904 → IsWittSubspaceExistsPred2 → CombinatoricsGraphNs26 → FinrankStruct124 → WittSubspaceNs960 → CoreArithmeticNs152 → WittSubspaceNs38 e C G G' A

end Arithmetic2.LevelSeven.Field
