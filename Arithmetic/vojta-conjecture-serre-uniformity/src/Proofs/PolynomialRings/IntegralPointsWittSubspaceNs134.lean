import Proofs.ArtinGalois.PlaneModelModelCoreArithmeticNs2430
import Proofs.PolynomialRings.IntegralPointsType
import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs1056
import Proofs.PolynomialRings.IntegralPointsWittSubspaceNs8

noncomputable section
namespace Arithmetic2.IntegralPoints
open NumberField Polynomial IntermediateField Module PlaneModel D

def WittSubspaceNs134 {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : Prop := ∀ j, A.coeff j ≠ 0 → (A.coeff j).natDegree + j ≤ e

def ArtinGaloisNs2880 (G : MvPolynomial (Fin 2) AlgebraicNumbers) {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) : Prop :=
  Irreducible G ∧ Transcendental AlgebraicNumbers x ∧ AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ MvPolynomial.aeval ![x, y] G = 0

def PolynomialRingsNs400 : Prop := ∀ (δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (G : MvPolynomial (Fin 2) K)
  (H : ℝ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω), G.totalDegree ≤ δ → (∀ m, AbcStatement.ht (G.coeff m) ≤ H) →
    ArtinGaloisNs2880 (MvPolynomial.map i G) x y →
    ∃ (M : ArtinGaloisNs80 K δ ((δ * finrank ℚ K + 2) ^ 20 * (H + 1))) (C : CoreArithmeticNs2430 Ω) (κ : ℕ) (a₀ : 𝓞 K), κ ≤ δ ∧ a₀ ≠ 0 ∧
      Real.log (max 1 (house (a₀ : K))) ≤ (δ * finrank ℚ K + 2) ^ 20 * (H + 1) ∧ C.t = x - κ * y ∧
      M.ArtinGaloisNs1996 i C (algebraMap AlgebraicNumbers Ω (i a₀) * y) ∧ WittSubspaceNs134 M.g M.g.natDegree ∧
      ∀ P : Fin 2 → K, MvPolynomial.eval P G = 0 → value_2 (RingHom.id K) (P 0 - κ * P 1) (a₀ * P 1) M.g = 0

def CardNatDegStruct : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (g n : ℕ) (s : Ω) (S : Finset AlgebraicNumbers),
  Genus Ω g → {v : Place Ω | 1 < v.1 C.t}.encard = n → 2 < 2 * g + n → C.IsHasDerivEqZeroPred s →
  (∀ v b e, C.Over v b e → 2 ≤ e → b ∈ S) →
    2 ≤ C.degree_2 ∧ ∃ l ≤ S.card * C.degree_2, ∀ A B : AlgebraicNumbers[X], B ≠ 0 →
      (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A → C.degree_2 < B.natDegree

def PolynomialRingsNs1190 : Prop := ∀ (K : Type) [Field K] [NumberField K] (i : K →+* AlgebraicNumbers) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω]
  (C : CoreArithmeticNs2430 Ω) (s : Ω) (a l : ℕ) (G : (ArtinGaloisNs1316 K)[X]), 1 ≤ a → 2 ≤ C.degree_2 → PolynomialRingsNs232 a C.degree_2 G → AlgebraicNumbers⟮C.t, s⟯ = ⊤ →
    G.eval₂ (MvPolynomial.eval₂Hom ((algebraMap AlgebraicNumbers Ω).comp i) ![1, C.t]) s = 0 →
    (∀ A B : AlgebraicNumbers[X], B ≠ 0 → (Algebra.norm AlgebraicNumbers⟮C.t⟯ ((l : Ω) + C.d s) : Ω) * aeval C.t B = aeval C.t A →
      C.degree_2 < B.natDegree) →
    Data2 a C.degree_2 l (mvpolyPolyCoeffDef_20 G) ∧ Irreducible ((mvpolyPolyCoeffDef_20 G).map (mapRingHom (algebraMap K (AlgebraicClosure K)))) ∧
      polynomialRingsDef_30 (mvpolyPolyCoeffDef_20 G) ≤ suppCoeffSumDef G ∧ ∀ t₀ s₀ : K, G.eval₂ (MvPolynomial.eval ![1, t₀]) s₀ = linearRecurrenceDef_156 (mvpolyPolyCoeffDef_20 G) t₀ s₀

def AbelianHeightsNs488 : Prop :=
  ArtinGaloisNs3092 → ArtinGaloisStruct512 → ArtinGaloisStruct124 → PolynomialRingsNs400 → CardNatDegStruct → PolynomialRingsNs1190 → ZetaLSeriesNs → Siegel

def IsMvpolyPolyAbsEqZeroPred4 : Prop := ∀ (δ H g n : ℕ) (f : MvPolynomial (Fin 2) ℤ), Sized2 f δ H →
  Type' (MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f) g n → 2 < 2 * g + n → ∀ z : Fin 2 → ℤ, MvPolynomial.eval z f = 0 →
    ∀ j, |z j| ≤ 2 ^ ((15 * (δ + 1)) ^ (45 * 10 ^ 15) * (H + 1))
def PolynomialRingsNs602 : Prop := Siegel → IsMvpolyPolyAbsEqZeroPred4

def IsMvpolyPolyIrredExistsPred10 : Prop := ∀ G : MvPolynomial (Fin 2) AlgebraicNumbers,
  (Irreducible G → (∃ a b : AlgebraicNumbers, a ≠ 0 ∧ G = MvPolynomial.C a * MvPolynomial.X 0 + MvPolynomial.C b) ∨ ∃ g n, Type' G g n) ∧
  ∀ g n, Type' G g n → 1 ≤ n

def top {R : Type} [CommRing R] (A : R[X][X]) (e : ℕ) : R[X] :=
  ∑ j ∈ Finset.range (e + 1), monomial j ((A.coeff j).coeff (e - j))
def val {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (t y : Ω) (A : AlgebraicNumbers[X][X]) : Ω :=
  A.eval₂ (eval₂RingHom (algebraMap AlgebraicNumbers Ω) t) y
def Flat {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 ℚ δ Λ) : Prop := WittSubspaceNs134 M.g M.g.natDegree ∧
  ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgebraicNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).Separable
def IsInfPlaceFinPlaceMatrixExistsPred2 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (o : Place Ω) (u : Ω) : Prop :=
  o.1 u = WithZero.exp (1 : ℤ) ∧ ∀ v : Place Ω, v ≠ o → v.1 u ≤ 1

def IsNatDegExistsPred14 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω),
  M.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C y → WittSubspaceNs134 M.g M.g.natDegree →
    ∃ (M' : ArtinGaloisNs80 ℚ δ ((δ + 2) ^ 20 * (Λ + 1))) (C' : CoreArithmeticNs2430 Ω) (b : ℕ), b ≤ 2 * δ ^ 3 ∧ C'.t = (C.t - b)⁻¹ ∧
      M'.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C' (y * C'.t) ∧ Flat M'

def IsMvpolyPolySumExistsPred : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω),
  M.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C y → ∃ (r n : ℕ) (A : Fin r → (𝓞 ℚ)[X][X]), r ≤ (δ + 2) ^ 6 ∧ n ≤ (δ + 2) ^ 12 ∧
    let ev := value_2 ((algebraMap AlgebraicNumbers Ω).comp (algebraMap ℚ AlgebraicNumbers)) C.t y
    (∀ ν, PlaneModel.Sized2 (A ν) ((δ + 2) ^ 20) ((δ + 2) ^ 30 * (Λ + 1)) ∧
      IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) (ev (A ν) / ev (.C M.Δ) ^ n)) ∧
    ∀ w : Ω, IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t}) w →
      ∃ (α : AlgebraicNumbers[X][X]) (c : Fin r → AlgebraicNumbers), w = val C.t y α + ∑ ν, c ν • (ev (A ν) / ev (.C M.Δ) ^ n)
def IsPolynomialRingsEqPred1672 : Prop := NcardAbsStruct32 → ArtinGaloisStruct418 → DerivStruct6 → ArtinGaloisNs3092 → ArtinGaloisStruct192 → IsMvpolyPolySumExistsPred

def IsFinrankLePred26 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω),
  M.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C y → Flat M → C.IsArtinGaloisLtPred14 ∧ (∀ v : Place Ω, v.1 y ≤ max 1 (v.1 C.t)) ∧
    ∃ θ : Place Ω → AlgebraicNumbers, Set.BijOn θ {v | 1 < v.1 C.t}
        {η | ((top M.g M.g.natDegree).map ((algebraMap ℚ AlgebraicNumbers).comp (algebraMap (𝓞 ℚ) ℚ))).eval η = 0} ∧
      ∀ (A : AlgebraicNumbers[X][X]) (e : ℕ), A.natDegree < M.g.natDegree →
        (WittSubspaceNs134 A e ↔ ∀ v : Place Ω, 1 < v.1 C.t → v.1 (val C.t y A) ≤ WithZero.exp (e : ℤ)) ∧
        (WittSubspaceNs134 A e → ∀ v : Place Ω, 1 < v.1 C.t →
          (v.1 (val C.t y A) < WithZero.exp (e : ℤ) ↔ (top A e).eval (θ v) = 0))

def PolynomialRingsNs2272 : Prop := ∀ (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (o : Place Ω),
  (Genus Ω 0 → ∃ u, IsInfPlaceFinPlaceMatrixExistsPred2 o u) ∧ ∀ u, IsInfPlaceFinPlaceMatrixExistsPred2 o u → AlgebraicNumbers⟮u⟯ = ⊤ ∧
    ∃ Q : AlgebraicNumbers[X], Q ≠ 0 ∧ Q.natDegree ≤ C.degree_2 ∧ ∀ φ : Ω, (∀ v : Place Ω, v.1 φ ≤ max 1 (v.1 C.t)) →
      ∃ A : AlgebraicNumbers[X], A.natDegree ≤ C.degree_2 ∧ φ * aeval u Q = aeval u A

def IsPolynomialRingsExistsPred238 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω)
  (y : Ω), M.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C y → Flat M → Genus Ω 0 →
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers) (A : (𝓞 E)[X][X]) (n : ℕ) (o : Place Ω),
      n ≤ (δ + 2) ^ 12 ∧ PlaneModel.Sized2 A ((δ + 2) ^ 40) ((δ + 2) ^ 100 * (Λ + 1)) ∧
      IsInfPlaceFinPlaceMatrixExistsPred2 o (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
        value_2 ((algebraMap AlgebraicNumbers Ω).comp (algebraMap ℚ AlgebraicNumbers)) C.t y (.C M.Δ) ^ n)
def IsPolynomialRingsEqPred392 : Prop := NcardAbsStruct32 → IsMvpolyPolySumExistsPred → IsFinrankLePred26 → PolynomialRingsNs2272 → MatrixLinearNs724 → IsPolynomialRingsExistsPred238

def PolynomialRingsNs42 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω) (δ : ℕ) (L : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (i : E →+* AlgebraicNumbers) (A B Q : E[X]) (u : Ω), AlgebraicNumbers⟮u⟯ = ⊤ ∧ Q ≠ 0 ∧
    (∀ P ∈ [A, B, Q], P.natDegree ≤ δ ∧ ∀ k, AbcStatement.ht (P.coeff k) ≤ L) ∧
    x * aeval u (Q.map i) = aeval u (A.map i) ∧ y * aeval u (Q.map i) = aeval u (B.map i)

def IsPolynomialRingsEqPred1218 : Prop := ∀ (δ : ℕ) (Λ : ℝ) (M : ArtinGaloisNs80 ℚ δ Λ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω)
  (y : Ω), M.ArtinGaloisNs1996 (algebraMap ℚ AlgebraicNumbers) C y → Flat M → Genus Ω 0 → PolynomialRingsNs42 C.t y δ ((δ + 2) ^ 150 * (Λ + 1))
def IsPolynomialRingsEqPred1266 : Prop := IsPolynomialRingsExistsPred238 → IsFinrankLePred26 → PolynomialRingsNs2272 → MatrixLinearNs724 → IsPolynomialRingsEqPred1218

def IsMvpolyPolyEqPred64 : Prop := ∀ (δ H : ℕ) (f : MvPolynomial (Fin 2) ℤ) (Ω : Type) [Field Ω] [Algebra AlgebraicNumbers Ω] (x y : Ω),
  Sized2 f δ H → ArtinGaloisNs2880 (MvPolynomial.map (Int.castRingHom AlgebraicNumbers) f) x y → Genus Ω 0 →
    PolynomialRingsNs42 x y δ ((δ + 2) ^ 200 * (H + 1))
def ArtinGaloisNs1238 : Prop := PolynomialRingsNs400 → IsNatDegExistsPred14 → IsPolynomialRingsEqPred1218 → IsMvpolyPolyEqPred64

end Arithmetic2.IntegralPoints
