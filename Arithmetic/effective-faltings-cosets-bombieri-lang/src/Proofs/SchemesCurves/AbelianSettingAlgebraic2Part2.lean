import Mathlib

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic2 := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic2

structure AbelianVariety (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value_2 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

abbrev CoreArithmeticNs62 {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (specMap i) ⟶ A.X

variable (A : AbelianVariety K)

noncomputable def primeSpectrumDef_2 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def ArtinGaloisNs3078 [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (A.toGrp ≅
      (Over.pullback (specMap (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def IsIdealPrimeNormIffPred (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic2 →+* PadicAlgCl p)
  (s : Algebraic2 ≃ₐ[K] Algebraic2) (n : ℕ) (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) →
    (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap (s : Algebraic2 →+* Algebraic2) ≫ P.left = P.left

def AbsStruct18 [NumberField K] (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.primeSpectrumDef_2 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.ArtinGaloisNs3078 w

structure WittSubspaceNs1084 (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value_2 P _ (ratio j k) = value_2 P _ (ratio j i) * value_2 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.CoreArithmeticNs62 e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value_2 P.left (domain j) s = p.eval₂ e fun i =>
      value_2 P.left _ (ratio j i)

def WittSubspaceNs1084.SchemesCurvesNs798 {A : AbelianVariety K} (c : A.WittSubspaceNs1084 m)
    (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2))
    (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value_2 P.left _ (c.ratio j i)

def ConvexMeasureConeNs22 (o : Fin m → Algebraic2) (Z : Set (Fin m → Algebraic2)) : Prop :=
  ∃ c : A.WittSubspaceNs1084 m, c.SchemesCurvesNs798 1 o ∧ ∀ y, (∃ P, c.SchemesCurvesNs798 P y) ↔ y ≠ 0 ∧ y ∈ Z

def IsDiffOnDiffContExistsPred (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.primeSpectrumDef_2 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.CoreArithmeticNs62 σ)) (U : _) (t : Fin A.primeSpectrumDef_2 → Γ(A.X.left, U)), u.ker = Λ ∧
    Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value_2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value_2 (u z).toMul.left U (t i))
      (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety

def Siegel (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def matrixMatrixDef_12 (Ω : Siegel g) : Set (Fin g → ℂ) :=
  .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def MatrixLinearNs2824 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω,
    Q *ᵥ z ∈ Λ

def CoreArithmeticNs150 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel g) (k : ℕ) : Prop :=
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, k • N *ᵥ z ∈ Λ

noncomputable def matrixSumMatrixDef_10 (Ω : Siegel g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def IsLogHeightFinrankExistsPred6 (Ω : Siegel g) (D : ℕ) (H : ℝ) : Prop :=
  ∃ (L : Ground) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), matrixSumMatrixDef_10 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def PolynomialRingsNs100 (c : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.ArtinGaloisNs3078 w) → A.IsDiffOnDiffContExistsPred σ Λ → k ≠ 0 → let D := c (A.primeSpectrumDef_2, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : Siegel (8 * A.primeSpectrumDef_2), MatrixLinearNs2824 Λ Ω ∧ IsLogHeightFinrankExistsPred6 Ω D H) ∧ ∀ Ω, CoreArithmeticNs150 Λ Ω k →
      IsLogHeightFinrankExistsPred6 Ω D H

def Torsion2 (t : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : AbelianVariety F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d →
    {P : A.CoreArithmeticNs62 (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def Count2 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ b n (K : Ground) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (AbelianVariety K), l.length ≤ H b n ∧
    ∀ A : AbelianVariety K, A.AbsStruct18 b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev SearchProcedure (X : Type) := List X × List (List (X × List ℕ))

def CoreArithmeticNs3336 {X : Type} (v : X → Algebraic2) (x : SearchProcedure X) (A : AbelianVariety K) : Prop :=
  A.ConvexMeasureConeNs22 (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def CombinatoricsGraphNs914 (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

abbrev matrixDef_560 :=
  ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (SearchProcedure (Fin n → ℚ))

def IsComputableIffPred8 (Φ : matrixDef_560) : Prop :=
  ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (SearchProcedure (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def IsMatrixIffPred (Φ : matrixDef_560) (Q : ∀ {X : Type}, (X → Prop) → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, CombinatoricsGraphNs914 β T → δ ≠ 0 →
    (∀ x ∈ Φ T (β.equivFun δ) b, ∃ A : AbelianVariety K, A.AbsStruct18 b δ ∧
      CoreArithmeticNs3336 (β.equivFun.symm ·) x A) ∧
      ∀ A : AbelianVariety K, A.AbsStruct18 b δ → Q fun x => x ∈ Φ T (β.equivFun δ) b ∧
        CoreArithmeticNs3336 (β.equivFun.symm ·) x A

def IsPrimeSpectrumIdealPrimeIffPred (K : Ground) : Prop := (∃ n β T, CombinatoricsGraphNs914 (K := K) (n := n) β T) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def IsAbsExistsPred284 [NumberField K] (A : AbelianVariety K) : Prop :=
  topologicalKrullDim A.X.left = A.primeSpectrumDef_2 ∧
  (∀ w, A.ArtinGaloisNs3078 w ↔ A.IsIdealPrimeNormIffPred w) ∧ {w | ¬ A.ArtinGaloisNs3078 w}.Finite ∧ (∀ σ, ∃ Λ, A.IsDiffOnDiffContExistsPred σ Λ) ∧
    ∀ B : AbelianVariety K, (∀ m o (Z : Set (Fin m → _)), A.ConvexMeasureConeNs22 o Z →
      (B.ConvexMeasureConeNs22 o Z ↔ Nonempty (A.toGrp ≅ B.toGrp))) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.AbsStruct18 b δ → B.AbsStruct18 b δ

def CoreArithmeticNs1458 (g : ℕ) (P : ∀ {K : Ground} [NumberField K], AbelianVariety K → Prop) : Prop :=
  ∃ (K : Ground) (_ : NumberField K) (A : AbelianVariety K), A.primeSpectrumDef_2 = g ∧ P A

def CMFieldProperties : Prop :=
  (∀ (K : Ground) [NumberField K], IsPrimeSpectrumIdealPrimeIffPred K ∧ ∀ A : AbelianVariety K, IsAbsExistsPred284 A) ∧
  (∀ (F : Type) [Field F] (A : AbelianVariety F), ∃ g : ℕ, topologicalKrullDim A.X.left = g) ∧
  ∀ g, (∀ Ω : Siegel g, matrixSumMatrixDef_10 Ω ≠ 0) ∧ (CoreArithmeticNs1458 g fun A => ∃ σ Λ Ω, A.IsDiffOnDiffContExistsPred σ Λ ∧
    CoreArithmeticNs150 Λ Ω 1) ∧
    (CoreArithmeticNs1458 (g + 1) fun A => ∃ w, ¬ A.ArtinGaloisNs3078 w) ∧
      ∀ n : ℕ, n ≠ 0 → CoreArithmeticNs1458 g fun A => {P : A.CoreArithmeticNs62 (RingHom.id _) | P ^ n = 1}.encard =
        (n ^ (2 * g) : ℕ)

end AbelianSetting
