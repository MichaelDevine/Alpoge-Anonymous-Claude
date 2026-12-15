import Proofs.CoreArithmetic.CoreArithmeticUnitPart9

namespace ArtinGaloisNs1736

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic2 := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic2

structure AbelianVariety (K : Ground) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value_2 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

variable (A : AbelianVariety K)

abbrev CoreArithmeticNs62 (i : K →+* R) : Type := Over.mk (specMap i) ⟶ A.X

noncomputable def primeSpectrumDef_2 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def ArtinGaloisNs3078 (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic2 →+* PadicAlgCl p)
  (s : Algebraic2 ≃ₐ[K] Algebraic2) (n : ℕ) (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap (s : Algebraic2 →+* Algebraic2) ≫ P.left = P.left

def IsValPrimeSpectrumSchemeExistsPred [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
  Nonempty (A.toGrp ≅ (Over.pullback (specMap (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def IsArtinGaloisLePred30 (b n : ℕ) : Prop := A.primeSpectrumDef_2 ≤ b ∧ ∀ w, (n.factorial : 𝓞 K) ∉ w.asIdeal → A.ArtinGaloisNs3078 w

structure WittSubspaceNs1084 (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    value_2 P _ (ratio j k) = value_2 P _ (ratio j i) * value_2 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.CoreArithmeticNs62 e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value_2 P.left (domain j) s = p.eval₂ e fun i => value_2 P.left _ (ratio j i)

def WittSubspaceNs1084.SchemesCurvesNs798 {A : AbelianVariety K} (c : A.WittSubspaceNs1084 m) (P : A.CoreArithmeticNs62 (algebraMap K Algebraic2))
    (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value_2 P.left _ (c.ratio j i)

def ConvexMeasureConeNs22 (o : Fin m → Algebraic2) (Z : Set (Fin m → Algebraic2)) : Prop :=
  ∃ c : A.WittSubspaceNs1084 m, c.SchemesCurvesNs798 1 o ∧ ∀ y, (∃ P, c.SchemesCurvesNs798 P y) ↔ y ≠ 0 ∧ y ∈ Z

def IsDiffOnDiffContExistsPred (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.primeSpectrumDef_2 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.CoreArithmeticNs62 σ)) (U : _) (t : Fin A.primeSpectrumDef_2 → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value_2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value_2 (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety

def Siegel (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def matrixMatrixDef_12 (Ω : Siegel g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def MatrixLinearNs2824 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, Q *ᵥ z ∈ Λ

def CoreArithmeticNs150 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Siegel g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ matrixMatrixDef_12 Ω) ∧ ∀ z ∈ matrixMatrixDef_12 Ω, k • N *ᵥ z ∈ Λ

noncomputable def matrixSumMatrixDef_10 (Ω : Siegel g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def IsLogHeightFinrankExistsPred6 (Ω : Siegel g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : Ground) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), matrixSumMatrixDef_10 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def PolynomialRingsNs100 (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.ArtinGaloisNs3078 w) → A.IsDiffOnDiffContExistsPred σ Λ → k ≠ 0 → let D := c (A.primeSpectrumDef_2, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : Siegel (8 * A.primeSpectrumDef_2), MatrixLinearNs2824 Λ Ω ∧ IsLogHeightFinrankExistsPred6 Ω D H) ∧ ∀ Ω, CoreArithmeticNs150 Λ Ω k → IsLogHeightFinrankExistsPred6 Ω D H

def ConvexMeasurePermNs (b n : ℕ) (K : Ground) [NumberField K] : Prop := finrank ℚ K ≤ min b n ∧ (discr K).natAbs ≤ n

def IsLogHeightExistsPred10 [NumberField K] (H : ℕ) (L : List (List ℤ)) (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ L, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

variable (β : ℕ → ℕ)

def PolynomialRingsNs504 : Prop := ∃ (H : ℕ → ℕ) (L : ℕ → List (List ℤ)), Computable H ∧ Computable L ∧
  ∀ n (K : Ground) [NumberField K] (A : AbelianVariety K), ConvexMeasurePermNs (β n) n K → A.IsArtinGaloisLePred30 (β n) n →
    ∃ m ≤ H n, ∃ d ≤ H n, ∃ (o : Fin m → K) (F : Set ((Fin d → Fin m) → K)), (∀ i, IsLogHeightExistsPred10 (H n) (L n) (o i)) ∧
      (∀ Q ∈ F, ∀ t, IsLogHeightExistsPred10 (H n) (L n) (Q t)) ∧ A.ConvexMeasureConeNs22 (o ·) {y | ∀ Q ∈ F, ∑ t, Q t * ∏ j, y (t j) = 0}

def Count2 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : Ground) [NumberField K], ConvexMeasurePermNs (β n) n K →
  ∃ l : List (AbelianVariety K), l.length ≤ H n ∧ ∀ A : AbelianVariety K, A.IsArtinGaloisLePred30 (β n) n →
    ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

def IsComputableExistsPred34 : Prop := ∃ H : ℕ → ℕ, Computable H ∧
  ∀ n (K : Ground) [NumberField K] (A : AbelianVariety K) σ Λ, ConvexMeasurePermNs (β n) n K → A.IsArtinGaloisLePred30 (β n) n →
    A.IsDiffOnDiffContExistsPred σ Λ → ∃ Ω, CoreArithmeticNs150 Λ Ω (H n).factorial ∧ IsLogHeightFinrankExistsPred6 Ω (H n) (H n)

def CMFieldProperties : Prop := (∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∀ w, A.IsValPrimeSpectrumSchemeExistsPred w → A.ArtinGaloisNs3078 w) ∧
  {w | ¬ A.ArtinGaloisNs3078 w}.Finite ∧ (∀ σ, ∃ Λ, A.IsDiffOnDiffContExistsPred σ Λ) ∧
    ∀ (B : AbelianVariety K) m o (Z : Set (Fin m → _)), A.ConvexMeasureConeNs22 o Z → B.ConvexMeasureConeNs22 o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
  ∀ g, ∃ (K : Ground) (_ : NumberField K) (A : AbelianVariety K), A.primeSpectrumDef_2 = g ∧
    ∃ σ Λ Ω, A.IsDiffOnDiffContExistsPred σ Λ ∧ CoreArithmeticNs150 Λ Ω 1

def IsComputableEqPred : Prop := CMFieldProperties ∧
  (WittSubspaceNs424.PolynomialRingsNs106 → (∃ c, PolynomialRingsNs100 c) ∧ ∀ b, PolynomialRingsNs504 (fun _ => b) ∧ Count2 (fun _ => b) ∧ IsComputableExistsPred34 fun _ => b) ∧
  (WittSubspaceNs424.IsComputableExistsPred134 → (∃ c, Computable c ∧ PolynomialRingsNs100 c) ∧ PolynomialRingsNs504 id ∧ Count2 id ∧ IsComputableExistsPred34 id)

def CoreArithmeticNs3336 (x : List Algebraic2 × List (List (Algebraic2 × List ℕ))) (A : AbelianVariety K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
    A.ConvexMeasureConeNs22 x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def IsDiscrFinrankComputableExistsPred4 [Primcodable Algebraic2] : Prop := ∃ L : Algebraic2 × ℕ → List _, Computable L ∧
  ∀ α n [NumberField ℚ⟮α⟯], 2 ≤ n → ConvexMeasurePermNs (β n) n ℚ⟮α⟯ →
    (∀ x ∈ L (α, n), ∃ A : AbelianVariety ℚ⟮α⟯, A.IsArtinGaloisLePred30 (β n) n ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.IsArtinGaloisLePred30 (β n) n → ∃ x ∈ L (α, n), CoreArithmeticNs3336 x A

def IsComputableEqPred28 [Primcodable Algebraic2] : Prop :=
  (Computable₂ fun a b : Algebraic2 => a + b) ∧ Computable₂ fun a b : Algebraic2 => a * b

def IsArtinGaloisExistsPred530 : Prop := (∃ _ : Primcodable Algebraic2, IsComputableEqPred28) ∧ ∀ [Primcodable Algebraic2],
  IsComputableEqPred28 → (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, IsDiscrFinrankComputableExistsPred4 fun _ => b) ∧ (WittSubspaceNs424.IsComputableExistsPred134 → IsDiscrFinrankComputableExistsPred4 id)

end ArtinGaloisNs1736
