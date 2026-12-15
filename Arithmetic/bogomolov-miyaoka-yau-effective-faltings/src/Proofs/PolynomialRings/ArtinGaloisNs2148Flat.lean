import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearPred70
import Proofs.ArtinGalois.CoreArithmeticNs3662ArtinGalois748

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Module IntermediateField
open scoped Classical

set_option linter.unusedVariables false

section
variable {Ω : Type} (F : Type) [Field Ω] [Field F] [Algebra Ω F]

def Flat (d : Derivation ℤ Ω Ω) : Prop := ∃ a : Derivation ℤ F F, ConvexMeasureNs256 d a ∧ ∀ P : Place Ω F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)

def ConvexMeasureNs16 (σ : Ω → Ω) : Prop := ∃ j : F ≃+* F, ∀ c, j (algebraMap Ω F c) = algebraMap Ω F (σ c)

def PolynomialRingsChainNs4 [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) : Prop := ∀ c : ℂ, d (algebraMap ℂ Ω c) = 0

def IsPolynomialRingsLePred (a b : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (b + 1) ×ˢ Finset.range a).filter fun p => a * p.1 + b * p.2 ≤ a * b

def CombinatoricsGraphNs350 (a b : ℕ) (c : ℕ × ℕ → Ω) : MvPolynomial (Fin 2) Ω :=
  .X 1 ^ a + ∑ p ∈ IsPolynomialRingsLePred a b, .C (c p) * .X 0 ^ p.1 * .X 1 ^ p.2

def IsMvpolyPolyDerivEqZeroPred2 (f : MvPolynomial (Fin 2) Ω) (p : Fin 2 → Ω) : Prop :=
  MvPolynomial.eval p f = 0 ∧ ∀ i, MvPolynomial.eval p (MvPolynomial.pderiv i f) = 0

structure MatrixLinearNs1476 (a b : ℕ) (c : ℕ × ℕ → Ω) (x y : F) (P : Place Ω F) : Prop where
  eq : MvPolynomial.aeval ![x, y] (CombinatoricsGraphNs350 a b c) = 0
  gen : adjoin Ω {x, y} = ⊤
  pole : P.nat_deg_exists_lem x = -a ∧ P.nat_deg_exists_lem y = -b
  reg : ∀ Q : Place Ω F, Q ≠ P → Q.suppSumProdDef 0 x ∧ Q.suppSumProdDef 0 y

end

def IsDerivSumExistsPred4 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K],
  (∀ (ι : Type) (y : ι → Ω), IsTranscendenceBasis K y → ∀ (d : Derivation ℤ K Ω) (v : ι → Ω),
    ∃! d' : Derivation ℤ Ω Ω, (∀ c, d' (algebraMap K Ω c) = d c) ∧ ∀ i, d' (y i) = v i) ∧
  ∀ x : Ω, IsAlgebraic K x ↔ ∀ d : Derivation ℤ Ω Ω, (∀ c, d (algebraMap K Ω c) = 0) → d x = 0

def IsWittSubspaceExistsPred268 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (k' : Type) [Field k']
  [IsAlgClosed k'] (i : k →+* k'), ∃ (F' : Type) (_ : Field F') (_ : Algebra k' F') (j : F →+* F'), MatrixLinearNs2546 i j

def IsLinIndepExistsPred14 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  MatrixLinearNs232 k' F' ∧ genus k' F' = genus k F ∧ (∀ x, Transcendental k x → Transcendental k' (j x)) ∧
  (∀ (ι : Type) (v : ι → F), LinearIndependent k v → LinearIndependent k' (j ∘ v)) ∧
  (∀ P' : Place k' F', (∃ P : Place k F, ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) ∨ ∀ f, P'.suppSumProdDef 0 (j f)) ∧
  (∀ P : Place k F, ∃! P' : Place k' F', ∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) ∧
  (∀ (E : SchemesCurvesNs8 k F) (E' : SchemesCurvesNs8 k' F'), (∀ P P', (∀ f, P'.nat_deg_exists_lem (j f) = P.nat_deg_exists_lem f) → E' P' = E P) →
    (∀ P', (∀ f, P'.suppSumProdDef 0 (j f)) → E' P' = 0) → matrixDef_200 k' E' = .span k' (j '' matrixDef_200 k E)) ∧
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k'), ConvexMeasureNs256 d a →
    (∀ c, d' (i c) = i (d c)) → ∃ a' : Derivation ℤ F' F', ConvexMeasureNs256 d' a' ∧ ∀ f, a' (j f) = j (a f)

def IsPolynomialRingsExistsPred392 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  ∀ X : Frame k F, ∃ X' : Frame k' F', X'.x = j X.x ∧ (∀ f, X'.D (j f) = j (X.D f)) ∧
    ∀ n, X'.R n 0 = .span k' (j '' X.R n 0)

def IsPolynomialRingsIffPred46 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  ∀ (d : Derivation ℤ k k) (a : Derivation ℤ F F) (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), ConvexMeasureNs256 d a →
    ConvexMeasureNs256 d' a' → (∀ f, a' (j f) = j (a f)) →
      ((∀ P : Place k F, P.suppSumProdDef 0 (a P.polynomial_rings_exists_lem_18)) ↔ ∀ P : Place k' F', P.suppSumProdDef 0 (a' P.polynomial_rings_exists_lem_18)) ∧
      ∀ (X : Frame k F) (X' : Frame k' F'), X'.x = j X.x → ∀ q ∈ X.R 2 0, sumDef_80 X' a' (j q) = i (sumDef_80 X a q)

def IsPolynomialRingsEqZeroPred18 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  ∀ f : F', (∀ (d' : Derivation ℤ k' k') (a' : Derivation ℤ F' F'), ConvexMeasureNs256 d' a' →
    (∀ f₀, a' (j f₀) = 0) → a' f = 0) → f ∈ Set.range j

def IsPolynomialRingsEqPred920 : Prop := IsLinIndepExistsPred14 ∧ IsPolynomialRingsExistsPred392 ∧ IsPolynomialRingsIffPred46 ∧ IsPolynomialRingsEqZeroPred18

def IsPolynomialRingsEqPred1526 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  ∀ (σ : k ≃+* k) (τ : k' ≃+* k'), (∀ c, τ (i c) = i (σ c)) → ConvexMeasureNs16 F σ → ConvexMeasureNs16 F' τ

def WittSubspaceNs54 : Prop := ∀ (k F k' F' : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] [Field k'] [Field F']
  [Algebra k' F'] [IsAlgClosed k'] (i : k →+* k') (j : F →+* F'), MatrixLinearNs2546 i j →
  2 ≤ genus k F → ∀ (σ : k ≃+* k) (j' : F →+* F'), MatrixLinearNs2546 (i.comp σ.toRingHom) j' → ConvexMeasureNs16 F σ

def IsTendstoExistsPred6 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (f : F), ∃ s : Finset k,
  ∀ σ : k ≃+* k, (∀ c ∈ s, σ c = c) →
    ∃ j : F ≃+* F, (∀ c, j (algebraMap k F c) = algebraMap k F (σ c)) ∧ j f = f

def PolynomialRingsStruct290 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (Ω' F' : Type) [Field Ω']
  [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i : Ω →ₐ[ℂ] Ω') (j : F →+* F'),
  MatrixLinearNs2546 i.toRingHom j → ∀ μ ∈ absDef_170 Ω F, ∀ σ : Ω' ≃ₐ[ℂ] Ω', i μ ∈ absDef_170 Ω' F' ∧ (ConvexMeasureNs16 F' σ → σ (i μ) = i μ)

def ConvexMeasureNs88 : Prop := ∀ (A : Type) [CommRing A] [Algebra ℚ A] (a : Derivation ℤ A A), ∃ E : A →+* PowerSeries A,
  ∀ f n, PowerSeries.coeff n (E f) = ((n.factorial : ℚ)⁻¹) • a^[n] f

def ConvexMeasureNs1152 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F], 2 ≤ genus Ω F →
  ∀ d, PolynomialRingsChainNs4 d → Flat F d → ∀ μ ∈ absDef_170 Ω F, d μ = 0

def SumStruct154 : Prop := ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] (t : Ω), CoreArithmeticValuesNs L t → ∀ (K : IntermediateField ℂ Ω) (r : ℕ),
  Algebra.trdeg ℂ K = (r + 1 : ℕ) → (∃ x ∈ K, Transcendental L x) →
    ∃ (d₀ : Derivation ℤ Ω Ω) (d : Fin r → Derivation ℤ Ω Ω), (d₀ t = 1 ∧ ∀ c, d₀ (algebraMap L Ω c) = 0) ∧
      (∀ i, PolynomialRingsChainNs4 (d i) ∧ d i t = 0 ∧ ∀ c, ∃ c', d i (algebraMap L Ω c) = algebraMap L Ω c') ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), (∀ x ∈ K, c₀ * d₀ x + ∑ i, c i * d i x = 0) → c₀ = 0 ∧ c = 0

def MatrixLinearLinearNs : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F) (ι : Type) [Fintype ι]
  (d : ι → Derivation ℤ k k) (a : ι → Derivation ℤ F F), 2 ≤ genus k F → Fintype.card ι + 3 = 3 * genus k F →
  (∀ i, ConvexMeasureNs256 (d i) (a i)) →
    ((∀ c : ι → k, Flat F (∑ i, c i • d i) → c = 0) ↔ ∀ q ∈ X.R 2 0, (∀ i, sumDef_80 X (a i) q = 0) → q = 0)

def PolynomialRingsStruct26 : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (X : Frame k F),
  3 ≤ genus k F → IsMatrixLinearEqZeroPred32 X → ∀ j : F ≃ₐ[k] F, j = 1

def PolynomialRingsNs920 : Prop := ∀ (g : ℕ) (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F], ArtinGaloisNs1996 Ω F g → 2 ≤ g →
  ∀ σ : Ω ≃+* Ω, (∀ μ ∈ absDef_170 Ω F, σ μ = μ) → ConvexMeasureNs16 F σ

def PolynomialRingsStruct6 : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F] (t : Ω),
  CoreArithmeticValuesNs L t → ∀ N : CoreArithmeticNs172 L t, (∀ j : F ≃ₐ[Ω] F, j = 1) → (∀ γ : Ω ≃ₐ[N.1] Ω, ConvexMeasureNs16 F γ) →
    ∃ C : AbelianHeightsStateNs L F t, C.N = N

def PolynomialRingsStruct174 : Prop := ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [CharZero K] (M E : IntermediateField K Ω),
  (M ≤ E → E.FG → M.FG) ∧ (IsAlgClosed Ω → ∀ x : Ω, (∀ σ : Ω ≃ₐ[E] Ω, σ x = x) → x ∈ E)

def CombinatoricsGraphNs822 : Prop := ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b →
  2 * (IsPolynomialRingsLePred a b).card = (a - 1) * (b - 1) + 2 * (a + b) ∧ ∃ (c : ℕ × ℕ → ℂ) (Z : Finset (Fin 2 → ℂ)),
    c (b, 0) ≠ 0 ∧ (a - 1) * (b - 1) ≤ 2 * Z.card ∧ ∀ p ∈ Z, IsMvpolyPolyDerivEqZeroPred2 (CombinatoricsGraphNs350 a b c) p

def MvpolyPolyCardStruct16 : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℂ) (p : ι → ℂ),
  (∀ l, MvPolynomial.eval p (f l) = 0) → ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra ℂ Ω) (_ : IsAlgClosed Ω) (x : ι → Ω)
    (s : ℕ), (∀ l, MvPolynomial.aeval x (f l) = 0) ∧
    (∀ h : MvPolynomial ι ℂ, MvPolynomial.aeval x h = 0 → MvPolynomial.eval p h = 0) ∧
    Algebra.IsAlgebraic (adjoin ℂ (Set.range x)) Ω ∧ Algebra.trdeg ℂ Ω = s ∧ Fintype.card ι ≤ s + Fintype.card κ

def MvpolyPolyStruct390 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (a b : ℕ) (c : ℕ × ℕ → k),
  2 ≤ a → 2 ≤ b → a.Coprime b → c (b, 0) ≠ 0 →
    ∃ (F : Type) (_ : Field F) (_ : Algebra k F) (_ : MatrixLinearNs232 k F) (x y : F) (P : Place k F), MatrixLinearNs1476 F a b c x y P

def PlaneGenus : Prop := ∀ (k F : Type) [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (a b : ℕ) (c : ℕ × ℕ → k)
  (x y : F) (P : Place k F), 2 ≤ a → 2 ≤ b → a.Coprime b → MatrixLinearNs1476 F a b c x y P →
    ∀ Z : Finset (Fin 2 → k), (∀ p ∈ Z, IsMvpolyPolyDerivEqZeroPred2 (CombinatoricsGraphNs350 a b c) p) → 2 * (genus k F + Z.card) ≤ (a - 1) * (b - 1)

def IsNcardAbsLePred36 : Prop := ∀ g a b : ℕ, 2 ≤ a → 2 ≤ b → a.Coprime b → 2 * g ≤ (a - 1) * (b - 1) →
  ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F) (_ : MatrixLinearNs232 Ω F) (c : ℕ × ℕ → Ω)
    (x y : F) (P : Place Ω F) (s : ℕ), MatrixLinearNs1476 F a b c x y P ∧ genus Ω F ≤ g ∧ Algebra.trdeg ℂ Ω = s ∧
      g + a + b ≤ s ∧ Algebra.IsAlgebraic (adjoin ℂ (c '' IsPolynomialRingsLePred a b)) Ω

def IsPolynomialRingsExistsPred460 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : MatrixLinearNs232 Ω F) (X : Frame Ω F) (s : ℕ), genus Ω F = g ∧ Algebra.trdeg ℂ Ω = s ∧
    ∀ q ∈ X.R 2 0, (∀ (d : Derivation ℤ Ω Ω) a, PolynomialRingsChainNs4 d → ConvexMeasureNs256 d a → sumDef_80 X a q = 0) → q = 0

def IsPolynomialRingsExistsPred486 : Prop := ∀ g ≥ 2, ∃ (Ω F : Type) (_ : Field Ω) (_ : Field F) (_ : Algebra ℂ Ω) (_ : Algebra Ω F)
  (_ : MatrixLinearNs232 Ω F), genus Ω F = g ∧ Algebra.trdeg ℂ Ω = (3 * g - 3 : ℕ) ∧
    ∀ d : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 d → Flat F d → d = 0

def PolynomialRingsStruct40 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F], 2 ≤ genus Ω F →
  Algebra.trdeg ℂ Ω = (3 * genus Ω F - 3 : ℕ) → (∀ d : Derivation ℤ Ω Ω, PolynomialRingsChainNs4 d → Flat F d → d = 0) →
  ∀ (Ω' F' : Type) [Field Ω'] [Field F'] [Algebra ℂ Ω'] [Algebra Ω' F'] [IsAlgClosed Ω'] (i e : Ω →ₐ[ℂ] Ω')
    (j j' : F →+* F'), MatrixLinearNs2546 i.toRingHom j → MatrixLinearNs2546 e.toRingHom j' → Set.range i = Set.range e

def CoreArithmeticNs188 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F] [MatrixLinearNs232 Ω F], 2 ≤ genus Ω F →
  ∀ σ : ℕ → Ω ≃ₐ[ℂ] Ω, (∀ n, ConvexMeasureNs16 F (σ n)) →
    ∃ (Ω' F' : Type) (_ : Field Ω') (_ : Field F') (_ : Algebra ℂ Ω') (_ : Algebra Ω' F') (_ : IsAlgClosed Ω')
      (i e : Ω →ₐ[ℂ] Ω') (j j' : F →+* F'), MatrixLinearNs2546 i.toRingHom j ∧ MatrixLinearNs2546 e.toRingHom j' ∧
        ∀ μ μ', e μ = i μ' → {n | σ n μ = μ'}.Infinite

def IsPolynomialRingsEqPred1104 : Prop := IsDerivSumExistsPred4
def WittSubspaceNs318 : Prop := LinearRecurrenceNs64 → IsWittSubspaceExistsPred268
def IsPolynomialRingsEqPred22 : Prop := LinearRecurrenceNs64 → IsLinIndepExistsPred14
def IsPolynomialRingsEqPred1094 : Prop := LinearRecurrenceNs64 → IsLinIndepExistsPred14 → IsPolynomialRingsExistsPred392
def IsPolynomialRingsEqPred1268 : Prop := LinearRecurrenceNs64 → IsLinIndepExistsPred14 → IsPolynomialRingsExistsPred392 → IsPolynomialRingsIffPred46
def IsPolynomialRingsEqPred1298 : Prop := LinearRecurrenceNs64 → IsDerivSumExistsPred4 → IsLinIndepExistsPred14 → IsPolynomialRingsEqZeroPred18
def IsPolynomialRingsEqPred260 : Prop := LinearRecurrenceNs64 → IsPolynomialRingsEqPred920 → IsPolynomialRingsEqPred1526
def IsPolynomialRingsEqPred210 : Prop := LinearRecurrenceNs64 → IsDerivSumExistsPred4 → IsPolynomialRingsEqPred920 → WittSubspaceNs54
def IsWittSubspaceEqPred40 : Prop := LinearRecurrenceNs64 → IsTendstoExistsPred6
def IsPolynomialRingsEqPred1346 : Prop := IsPolynomialRingsEqPred920 → PolynomialRingsStruct290
def IsPolynomialRingsEqPred374 : Prop := ConvexMeasureNs88
def CombinatoricsGraphNs226 : Prop := LinearRecurrenceNs64 → ConvexMeasureNs88 → ConvexMeasureNs1152
def IsPolynomialRingsEqPred208 : Prop := IsDerivSumExistsPred4 → SumStruct154
def IsPolynomialRingsEqPred806 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → MatrixLinearLinearNs
def IsPolynomialRingsEqPred684 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → PolynomialRingsStruct26
def IsPolynomialRingsEqPred996 : Prop := WittSubspaceNs54 → IsTendstoExistsPred6 → PolynomialRingsNs920
def IsPolynomialRingsEqPred1366 : Prop := LinearRecurrenceNs64 → IsTendstoExistsPred6 → PolynomialRingsStruct6
def IsPolynomialRingsEqPred1532 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → Core → IsWittSubspaceExistsPred268 → IsPolynomialRingsEqPred920 → IsPolynomialRingsEqPred1526 → PolynomialRingsStruct290 → ConvexMeasureNs1152 → SumStruct154 →
  MatrixLinearLinearNs → PolynomialRingsStruct26 → PolynomialRingsNs920 → PolynomialRingsStruct6 → ConvexMeasureNs48
def IsPolynomialRingsEqPred1034 : Prop := PolynomialRingsStruct174
def IsPolynomialRingsEqPred914 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → IsDerivSumExistsPred4 → IsTendstoExistsPred6 → PolynomialRingsStruct290 → ConvexMeasureNs1152 → PolynomialRingsStruct174 → ArtinGaloisStruct64
def IsPolynomialRingsEqPred978 : Prop := CombinatoricsGraphNs822
def IsPolynomialRingsEqPred1460 : Prop := MvpolyPolyCardStruct16
def IsSchemeEqPred16 : Prop := LinearRecurrenceNs64 → MvpolyPolyStruct390
def IsPolynomialRingsEqPred1528 : Prop := LinearRecurrenceNs64 → PlaneGenus
def IsPolynomialRingsEqPred158 : Prop := CombinatoricsGraphNs822 → MvpolyPolyCardStruct16 → MvpolyPolyStruct390 → PlaneGenus → PolynomialRingsStruct174 → IsNcardAbsLePred36
def IsPolynomialRingsEqPred1224 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → IsDerivSumExistsPred4 → IsNcardAbsLePred36 → IsPolynomialRingsExistsPred460
def IsPolynomialRingsEqPred220 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → IsDerivSumExistsPred4 → MatrixLinearLinearNs → IsPolynomialRingsExistsPred460 → IsPolynomialRingsExistsPred486
def IsPolynomialRingsEqPred580 : Prop := LinearRecurrenceNs64 → MatrixLinearStruct8 → IsDerivSumExistsPred4 → IsPolynomialRingsEqPred920 → MatrixLinearLinearNs → PolynomialRingsStruct40
def IsPolynomialRingsEqPred832 : Prop := LinearRecurrenceNs64 → CoreArithmeticNs188
def IsPolynomialRingsEqPred230 : Prop := WittSubspaceNs54 → IsPolynomialRingsExistsPred486 → PolynomialRingsStruct40 → CoreArithmeticNs188 → IsArtinGaloisExistsPred244

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
