module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyEq
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField Height Module MvPolynomial GeneratedCotangent Arithmetic2.V

structure PolynomialRingsNs1216.SchemesCurvesNs168 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : PolynomialRingsNs1216 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  mvpolyPolyCardDef_18 : ω.IsAbelianHeightsEqZeroPred8 o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  tensor_liouville_eq_lem_180 : ∀ i a, ω.value_2 a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def PolynomialRingsNs1216.ConvexMeasurePermNs {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : PolynomialRingsNs1216 ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], Arithmetic2.V.CoreArithmeticNs62 K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : Arithmetic2.V.CoreArithmeticNs62 K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def MvpolyPolyStruct256 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous2 ρ → ∀ (ω : PolynomialRingsNs1216 ρ) (_ : ω.PolynomialRingsNs1508), ω.IsMvpolyPolySumExistsPred → ω.Closed2 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.IsMvpolyPolyEqZeroPred o ξ →
      Nonempty (ω.SchemesCurvesNs168 o ξ)

def ArtinGaloisNs2596 : Prop := ArtinGaloisNs1264 → MatrixLinearNs1694 → MvpolyPolyStruct256

def MatrixLinearNs2238 : Prop := IsLogHeightDiscrFinrankExistsPred12 Set.univ fun C L => C * (1 + L)

def ArtinGaloisStruct418 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.SchemesCurvesNs168 o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.ConvexMeasurePermNs ξ fun F _ _ z t => ∃ a b, t = infPlaceFinPlaceDef_4 (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def WittSubspaceNs988 : Prop := MatrixLinearNs2238 → ArtinGaloisStruct418

def MvpolyPolyStruct4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.SchemesCurvesNs168 o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.IsMvpolyPolyValExistsPred4 o ξ σ → ∃ N : ℕ, ω.ConvexMeasurePermNs ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def WittSubspaceNs1076 : Prop := ArtinGaloisStruct418 → MvpolyPolyStruct4

def MvpolyPolyStruct34 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.SchemesCurvesNs168 o ξ), ω.IsMvpolyPolySumExistsPred → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), PolynomialRingsNs808 k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.ConvexMeasurePermNs ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def WittSubspaceNs1082 : Prop := ArtinGaloisStruct418 → MvpolyPolyStruct34

def MvpolyPolyIdealStruct172 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ (ω : PolynomialRingsNs1216 ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.SchemesCurvesNs168 o ξ), ω.IsMvpolyPolySumExistsPred → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.ConvexMeasurePermNs ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def ArtinGaloisValuesNs4 : Prop := ArtinGaloisStruct418 → MvpolyPolyStruct34 → MvpolyPolyIdealStruct172

def MatrixLinearNs2172 : Prop := MvpolyPolyStruct256 → MvpolyPolyStruct4 → MvpolyPolyIdealStruct172 → coreArithmeticDef_1748 → MvpolyPolyStruct364

def WittSubspaceNs620 : Prop := MvpolyPolyStruct256 → MvpolyPolyStruct4 → MvpolyPolyStruct34 → coreArithmeticDef_1748 → MvpolyPolyStruct240

def MatrixLinearNs1744 : Prop := MvpolyPolyStruct256 → MvpolyPolyStruct232

end Corollaries.LogCotangent
