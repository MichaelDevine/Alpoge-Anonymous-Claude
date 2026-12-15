import Proofs.CoreArithmetic.LevelSevenFull

noncomputable section
namespace Arithmetic2.LevelSeven.ExplicitInequalities
open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 IntermediateField NumberField Height Module

section WittSubspaceNs958
def Bounded2 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def WittSubspaceNs100 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ Bounded2 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def IsCoprimeSeparableCoeffNeZeroPred10 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * coeffNatDegSumDef_18 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (naturalRadical (b * coeffNatDegSumDef_18 f a b).natAbs : ℝ)
def Sized2 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def MatrixLinearNs134 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def FinrankCoeffTotDegStruct (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def CombinatoricsGraphNs908 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, Sized2 g h f) → (∃ u : σ → AlgebraicClosure ℚ, MatrixLinearNs134 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), FinrankCoeffTotDegStruct (G g) (G g * (1 + h)) F ∧ MatrixLinearNs134 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end WittSubspaceNs958

def tendsto_norm_exists_lem (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def polynomialRingsDef_12 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def polynomialRingsDef_480 (n : ℕ) : ℕ := (9 * n) ^ 7
def coreArithmeticDef_438 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def polynomialRingsDef_988 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (polynomialRingsDef_480 n ^ 4) * (1 + polynomialRingsDef_480 n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (coreArithmeticDef_438 n) (2 * polynomialRingsDef_12 n)) ^ (4 * polynomialRingsDef_12 n) * 2 ^ (polynomialRingsDef_988 G n + polynomialRingsDef_480 n) ^ 7
def WittSubspaceNs38 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsPolynomialRingsPropPred2 s → Finset.univ.gcd s = 1 →
  Odd (tendsto_norm_exists_lem s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * tendsto_norm_exists_lem s ^ (2 * polynomialRingsDef_12 ((e 3 + 3) ^ 3))

def IsProdLePred10 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → IsPolynomialRingsPropPred2 (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * polynomialRingsDef_12 ((e 3 + 3) ^ 3) + 1)
def IsMvpolyPolyEqPred80 : Prop := ∀ e K G ρ, WittSubspaceNs38 e K G ρ → IsProdLePred10 e K G ρ

variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def matrix_linear_prop_of_mvpoly_poly_lem_16 {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : Bounded2 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (matrix_linear_prop_of_mvpoly_poly_lem_16 c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  combinatorics_graph_eq_lem_462 : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = matrix_linear_prop_of_mvpoly_poly_lem_16 c z x y
  point : IsPolynomialRingsPropPred2 s ∧ Finset.univ.gcd s = 1 ∧ s = matrix_linear_prop_of_mvpoly_poly_lem_16 c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def CoreArithmeticNs150 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ coreArithmeticDef_438 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def SchemesCurvesNs12 (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := MatrixLinearNs232 ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ points_2 ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def sumDef_10 (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def FewOptimal {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ Place ℚ v ∧ (∃ t, IsPolynomialRingsIffPred48 (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ IsPolynomialRingsIffPred48 (v (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / sumDef_10 (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree

section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def ConvexMeasureSitesNs2 (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ polynomialRingsDef_480 n ∧ ∀ m, Q (P.coeff m)
def absDef_86 (P : MvPolynomial (Fin 2) k) : Prop := ConvexMeasureSitesNs2 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, ConvexMeasureSitesNs2 n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def CoreArithmeticNs156 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], absDef_86 n Ψ f k Q P) ∧ (∀ i a j, absDef_86 n Ψ f k Q (E i a j)) ∧ ConvexMeasureSitesNs2 n k Q A ∧ ConvexMeasureSitesNs2 n k Q U ∧
  A.totalDegree + 2 * polynomialRingsDef_12 n < polynomialRingsDef_12 n * f.natDegree ∧ r.Monic ∧ ConvexMeasureSitesNs2 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ polynomialRingsDef_12 n * E i a 6) * φ ^ (polynomialRingsDef_12 n / sumDef_10 a) - π ^ (polynomialRingsDef_12 n / sumDef_10 a) * E i a 5)
end

def CoreArithmeticNs502 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → Bounded2 m H →
  eval (Fin.init s) H = 0 → IsPolynomialRingsPropPred2 s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def MatrixLinearNs118 : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, CoreArithmeticNs150 n Ψ c f
def Smooth2 : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → CoreArithmeticNs150 n Ψ c f → coeffNatDegSumDef_18 f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), SchemesCurvesNs12 Ψ a b d L x y
def IsPolyNatDegAbsEqZeroPred2 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (tendsto_norm_exists_lem s) → SchemesCurvesNs12 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → ConvexMeasureNs64 p t z →
  ¬ ConvexMeasureNs78 (matrix_linear_prop_of_mvpoly_poly_lem_16 c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def Count2 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (tendsto_norm_exists_lem s) → CoreArithmeticNs150 n Ψ c f → SchemesCurvesNs12 Ψ a b d L x y → FewOptimal Ψ c f x y
def CoreArithmeticNs3330 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  CoreArithmeticNs150 n Ψ c f → SchemesCurvesNs12 Ψ a b d L x y → FewOptimal Ψ c f x y → CoreArithmeticNs156 n Ψ c f ℚ fun _ => True
def IsWittSubspaceExistsPred2 : Prop := ∀ G n Ψ c f s a b d, CombinatoricsGraphNs908 G → Frame n Ψ c s a b d → CoreArithmeticNs150 n Ψ c f →
  (CoreArithmeticNs156 n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    FinrankCoeffTotDegStruct (polynomialRingsDef_988 G n) (polynomialRingsDef_988 G n) F ∧ CoreArithmeticNs156 n Ψ c f F fun q => logHeight₁ q ≤ polynomialRingsDef_988 G n
def WittSubspaceNs960 : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → CoreArithmeticNs150 n Ψ c f → FinrankCoeffTotDegStruct J J F → (CoreArithmeticNs156 n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → coeffNatDegSumDef_18 f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + polynomialRingsDef_480 n) ^ 3 ∨
    naturalRadical (coeffNatDegSumDef_18 f a' b').natAbs ^ polynomialRingsDef_12 n * max a'.natAbs b'.natAbs ^ (2 * polynomialRingsDef_12 n + 1) ≤
      tendsto_norm_exists_lem s ^ polynomialRingsDef_12 n * 2 ^ (J + polynomialRingsDef_480 n) ^ 6 * max a'.natAbs b'.natAbs ^ (polynomialRingsDef_12 n * f.natDegree)
def CoreArithmeticNs152 : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs

def IsPolynomialRingsEqPred578 : Prop := IsCoreArithmeticEqPred2006 → IsWittSubspaceEqZeroPred2 → IsWittSubspaceEqZeroPred12 → IsPolyNatDegAbsEqZeroPred2
def IsArtinGaloisEqPred1396 : Prop := IsFinrankCoeffValExistsPred → IsInjNatDegEqPred → IsPolyNatDegAbsEqZeroPred2 → Count2
def IsAbelianHeightsEqPred1060 : Prop := ∀ e K G ρ, WittSubspaceNs100 e K → IsCoprimeSeparableCoeffNeZeroPred10 ρ → CombinatoricsGraphNs908 G → CoreArithmeticNs502 → MatrixLinearNs118 → Smooth2 →
  Count2 → CoreArithmeticNs3330 → IsWittSubspaceExistsPred2 → WittSubspaceNs960 → CoreArithmeticNs152 → WittSubspaceNs38 e K G ρ

end Arithmetic2.LevelSeven.ExplicitInequalities
