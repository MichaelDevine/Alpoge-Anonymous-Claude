module
public import Proofs.ArtinGalois.LogCotangentMatrixLinearNs902
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs1118

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open NumberField MvPolynomial

def CombinatoricsGraphNs148 : Prop :=
  ∀ S : MatrixLinearNs708, ∃ T : Finset S.E, ∀ O : ValuationSubring S.E, (∀ t ∈ T, t ∈ O) → S.ArtinGaloisNs3078 O

def PolynomialRingsNs924 : Prop :=
  ∀ (S : MatrixLinearNs708) (O : ValuationSubring S.E), S.ArtinGaloisNs3078 O → ∃ H H₁ : AddSubgroup (S.G.CoreArithmeticNs62 S.E),
    (∀ p, p ∈ H ↔ S.Integral O p) ∧ (∀ p, p ∈ H₁ ↔ S.CoreArithmeticNs22 O p 0) ∧
      ∀ p ∈ H, ∀ q ∈ H, p - q ∈ H₁ ↔ S.CoreArithmeticNs22 O p q

def PolynomialRingsNs1814 : Prop :=
  ∀ (S : MatrixLinearNs708) (O : ValuationSubring S.E), S.ArtinGaloisNs3078 O →
    (∀ (o : Fin (S.r + 1)) (e : Fin (S.r + 1) → S.E), S.ω.IsAbelianHeightsEqZeroPred8 o e → (0 : S.G.CoreArithmeticNs62 S.E).ConvexMeasureNs74 e → (∀ l, e l ∈ O) →
      ∀ (p q : S.G.CoreArithmeticNs62 S.E) x y (γ γ' : O.ValueGroup), p.ConvexMeasureNs74 x → q.ConvexMeasureNs74 y → x o = 1 → y o = 1 → γ < 1 → γ' < 1 →
        (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
        ∃ z, (p + q).ConvexMeasureNs74 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ') ∧
    ∀ (u : S.G.CoreArithmeticNs62 S.E) (m : ℕ), S.CoreArithmeticNs22 O u 0 → O.valuation (m : S.E) = 1 → m • u = 0 → u = 0

def ArtinGaloisRingNs : Prop :=
  ∀ (k E : Type) [Field k] [NumberField k] [Field E] [Algebra k E] [IsAlgClosure k E] (T : Finset E),
    ∃ (p : ℕ) (O : ValuationSubring E), p.Prime ∧ O.valuation (p : E) < 1 ∧ (∀ t ∈ T, t ∈ O) ∧
      ∀ F : IntermediateField k E, FiniteDimensional k F →
        (∃ σ ∈ F.fixingSubgroup, ∃ q, 2 ≤ q ∧ IsNormLePred4 O q σ) ∧
          IsArtinGaloisPropPred74 O p {τ | τ ∈ F.fixingSubgroup ∧ IsNormLePred4 O 1 τ}

structure MvpolyPolyStruct308 {κ : Type} [Field κ] {r n : ℕ}
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V] where
  Has : V → (Fin (r + 1) → κ) → Prop
  polynomial_rings_prop_lem_754 : ∀ v, ∃ x, Has v x
  ne_zero : ∀ {v x}, Has v x → x ≠ 0
  schemes_curves_iff_lem_138 : ∀ {v x y}, Has v x → (Has v y ↔ ∃ c : κ, c ≠ 0 ∧ y = c • x)
  ext : ∀ {v w x}, Has v x → Has w x → v = w
  complete : ∀ {v w x y}, Has v x → Has w y → ∃ j l, eval (Sum.elim x y) (law j l) ≠ 0
  sound : ∀ {v w x y}, Has v x → Has w y → ∀ j l, eval (Sum.elim x y) (law j l) ≠ 0 →
    Has (v - w) fun l => eval (Sum.elim x y) (law j l)

def ArtinGaloisNs2028 : Prop :=
  ∀ (κ K n : Type) [Field κ] [Field K] [Algebra κ K] [Finite n] (ξ : n → K),
    IntermediateField.adjoin κ (Set.range ξ) = ⊤ → ∀ d : ℕ, Algebra.trdeg κ K = d → ∃ C : ℕ, ∀ (D : ℕ)
      (f : Option (Fin d) → MvPolynomial n κ), 0 < D → (∀ i, (f i).totalDegree ≤ D) →
      AlgebraicIndependent κ (fun i => aeval ξ (f (some i)) / aeval ξ (f none)) →
      Module.rank (IntermediateField.adjoin κ (Set.range fun i => aeval ξ (f (some i)) / aeval ξ (f none))) K ≤
        (C * D ^ d : ℕ)

def MvpolyPolyPolyStruct (p : Polynomial ℤ → Prop) : Prop :=
  ∀ (κ : Type) [Field κ] [IsAlgClosed κ] (r n : ℕ)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ) (V : Type) [AddCommGroup V]
    (c : MvpolyPolyStruct308 law V) (q : ℕ) (π : Module.End ℤ V), 2 ≤ q → (∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) →
    ∀ (W : Type) [AddCommGroup W] (s : Module.End ℤ W) (f : W →+ V), (∀ w, f (s w) = π (f w)) →
      MatrixLinearNs18 (⊤ : AddSubgroup W) → (∀ w : W, IsOfFinAddOrder w) → (∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) →
      ∃ F : Polynomial ℤ, p F ∧ ∀ w, Polynomial.aeval π F (f w) = 0

def PolynomialRingsNs832 : Prop := ArtinGaloisNs2028 → MvpolyPolyPolyStruct (· ≠ 0)

def PolynomialRingsNs1788 : Prop := MvpolyPolyPolyStruct (· ≠ 0) → MvpolyPolyPolyStruct IsPolyPolyExistsPred

def IsPolyExistsPred : Prop :=
  ∀ (S : MatrixLinearNs708) (O : ValuationSubring S.E), S.ArtinGaloisNs3078 O → (∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.Integral O u) →
    ∀ (q : ℕ) (σ : S.E ≃ₐ[S.k] S.E), 2 ≤ q → IsNormLePred4 O q σ → ∃ F : Polynomial ℤ, IsPolyPolyExistsPred F ∧
      ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.CoreArithmeticNs22 O (Polynomial.aeval (S.arithmeticAction σ) F u) 0

def CoreArithmeticNs2500 : Prop :=
  MatrixLinearNs902 → ArtinGaloisNs1264 → PolynomialRingsNs924 → MvpolyPolyPolyStruct IsPolyPolyExistsPred → IsPolyExistsPred

def ZetaLSeriesNs38 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.CoreArithmeticNs18 P → ∃ (F : IntermediateField S.k S.E) (T : Finset S.E), FiniteDimensional S.k F ∧
      ∀ O : ValuationSubring S.E, S.ArtinGaloisNs3078 O → (∀ t ∈ T, t ∈ O) → ∀ p : ℕ, p.Prime → O.valuation (p : S.E) < 1 →
      ∀ I : Set (S.E ≃ₐ[S.k] S.E), (∀ τ ∈ I, τ ∈ F.fixingSubgroup ∧ IsNormLePred4 O 1 τ) → IsArtinGaloisPropPred74 O p I →
        ∃ c : ℕ, c ≠ 0 ∧ ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.CoreArithmeticNs22 O u 0 →
          (∀ τ ∈ I, S.arithmeticAction τ u - u ∈ S.artinGaloisDef_1462 P) → c • u ∈ S.artinGaloisDef_1462 P

def PolynomialRingsNs2204 : Prop :=
  ArtinGaloisNs1264 → PolynomialRingsNs1484 → ArtinGaloisStruct92 → PolynomialRingsNs924 → PolynomialRingsNs1814 → ZetaLSeriesNs38

def CombinatoricsGraphNs320 : Prop :=
  ∀ (W : Type) [AddCommGroup W] (τ : Module.End ℤ W) (p : ℕ), p.Prime → (∀ w, p ^ 2 • w = 0 → τ w = w) →
    ∀ (t : W) (m : ℕ), τ t ≠ t → p ^ m • (τ t - t) = 0 → ∃ j : ℕ, (τ ^ j) t ≠ t ∧ p • ((τ ^ j) t - t) = 0

def IsPolyAbsExistsPred : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.G.IsSubmodulePrimeSubmoduleExistsPred → S.CoreArithmeticNs18 P → ∀ Γ₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E), Γ₀.FG →
    S.IsMvpolyPolyEqZeroPred46 {p ∈ S.abelianHeightsDef_224 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ F₀ : IntermediateField S.k S.E, FiniteDimensional S.k F₀ →
    ∃ (F : IntermediateField S.k S.E) (A : Set (S.G.CoreArithmeticNs62 S.E)) (Φ : Polynomial ℤ), F₀ ≤ F ∧ FiniteDimensional S.k F ∧
      S.IsMvpolyPolyEqZeroPred34 P A ∧ (∀ t ∈ A, ∃ n : ℕ, n ≠ 0 ∧ n • t ∈ Γ₀) ∧ IsPolyPolyExistsPred Φ ∧ ∃ σ ∈ F.fixingSubgroup,
        ∀ τ ∈ F.fixingSubgroup, (∀ γ ∈ Γ₀, S.arithmeticAction τ γ = γ) ∧ ∀ t ∈ A, S.arithmeticAction τ t ∈ A ∧
          Polynomial.aeval (S.arithmeticAction σ) Φ (S.arithmeticAction τ t - t) ∈ S.artinGaloisDef_1462 P

def ArtinGaloisNs996 : Prop :=
  MatrixLinearNs902 → ArtinGaloisNs1264 → PolynomialRingsNs1484 → ArtinGaloisNs1248 → MvpolyPolyStruct370 → CombinatoricsGraphNs148 → PolynomialRingsNs924 →
    PolynomialRingsNs1814 → ArtinGaloisRingNs → IsPolyExistsPred → ZetaLSeriesNs38 → CombinatoricsGraphNs320 → IsPolyAbsExistsPred

def IsAbsExistsPred130 : Prop :=
  ∀ (S : MatrixLinearNs708) (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] (P : S.G.CoreArithmeticNs62 K),
    S.G.IsSubmodulePrimeSubmoduleExistsPred → S.CoreArithmeticNs18 P → ∀ Γ₀ : AddSubgroup (S.G.CoreArithmeticNs62 S.E), Γ₀.FG →
    S.IsMvpolyPolyEqZeroPred46 {p ∈ S.abelianHeightsDef_224 P | ∃ n : ℕ, n ≠ 0 ∧ n • p ∈ Γ₀} P →
    ∀ c ∈ S.abelianHeightsDef_224 P, ∀ c' ∈ S.abelianHeightsDef_224 P, c - c' ∈ S.artinGaloisDef_1462 P

def ArtinGaloisEndomorphismNs : Prop :=
  ArtinGaloisNs1264 → PolynomialRingsNs1484 → ArtinGaloisNs1248 → MatrixLinearNs1926 → CombinatoricsGraphNs148 → PolynomialRingsNs924 → IsPolyAbsExistsPred →
    IsPolyAbsExistsPred2 → (∀ R, R ≠ 0 → IsArtinGaloisLePred112 R) → IsAbsExistsPred130

def SchemesCurvesNs146 : Prop := IsAbsExistsPred130 → MvpolyPolyStruct344

def PolynomialRingsNs450 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous2 ρ →
    ∀ T : PolynomialRingsNs1094 ρ, (∀ j, T.IsChart j) → ∀ (t : ℕ) (X : PolynomialRingsNs1118 T t) (r' : ℕ) (ι' : Type)
      (ρ' : ι' → MvPolynomial (Fin (r' + 1)) k), Homogeneous2 ρ' → ∀ (T' : PolynomialRingsNs1094 ρ')
      (φ : ∀ (R : Type) [CommRing R] [Algebra k R], X.ArtinGaloisNs1088 R ≃+ T'.ArtinGaloisNs1088 R),
      (∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S] (f : R →ₐ[k] S) (P : X.ArtinGaloisNs1088 R),
        φ S (X.map f P) = T'.map f (φ R P)) →
      ∀ (ω : PolynomialRingsNs1216 ρ') (G : ω.PolynomialRingsNs1508), (∀ b, ω.Λ b = ∅ ↔ T'.IsChart b) →
      (∀ (L : Type) [Field L] [Algebra k L], ∃ e : T'.ArtinGaloisNs1088 L ≃+ G.CoreArithmeticNs62 L, ∀ P x, (e P).ConvexMeasureNs74 x ↔ T'.ConvexMeasureNs74 P x) →
      G.IsSubmodulePrimeSubmoduleExistsPred

end Corollaries.LogCotangent
