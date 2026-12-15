module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

def mvpolyPolyMvpolyDef_76 {τ R : Type} [CommRing R] (w : τ → R) (x : R) (ν : Polynomial (MvPolynomial τ ℤ)) : R :=
  ν.eval₂ (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] R).toRingHom x

def PolynomialRingsNs1624 (g : ℕ) {τ R : Type} [CommRing R] (w : τ → R) (x : R) : Prop :=
  ∃ ν : Polynomial (MvPolynomial τ ℤ), PolynomialRingsNs1488 g ν ∧ (∃ k, aeval w (ν.coeff k) ≠ 0) ∧ mvpolyPolyMvpolyDef_76 w x ν = 0

def IsMvpolyPolyMvpolyMemPred (g : ℕ) {ι : Type} (S : Set (MvPolynomial ι ℤ)) : Prop := ∀ q ∈ S, Bounded2 g q

def IsWittMvpolyPolyEqZeroPred2 {ι R : Type} [CommRing R] (S : Set (MvPolynomial ι ℤ)) (x : ι → R) : Prop := ∀ q ∈ S, aeval x q = 0

def IsWittMvpolyPropPred {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ)
    (x : ι → WittVector p K) : Prop := IsWittMvpolyPolyEqZeroPred2 S x ∧ (aeval x D).coeff 0 ≠ 0

structure PlaquetteModels (ι : Type) where
  T : Finset ι
  ν : {l // l ∉ T} → Polynomial (MvPolynomial T ℤ)
  E : MvPolynomial ι ℤ

namespace PlaquetteModels
variable {ι : Type} (𝒟 : PlaquetteModels ι)

def rel (l : {l // l ∉ 𝒟.T}) : MvPolynomial ι ℤ := mvpolyPolyMvpolyDef_76 (fun i : 𝒟.T => X i.1) (X l.1) (𝒟.ν l)

variable [Fintype ι] [DecidableEq ι]

def matrix_linear_eq_lem_128 : MvPolynomial ι ℤ := ∏ l, mvpolyPolyMvpolyDef_76 (fun i : 𝒟.T => X i.1) (X l.1) (Polynomial.derivative (𝒟.ν l))

def lead : MvPolynomial ι ℤ := ∏ l, rename Subtype.val (𝒟.ν l).leadingCoeff

structure Sized2 (g : ℕ) : Prop where
  card_le : card ι ≤ g
  bounded : ∀ l, PolynomialRingsNs1488 g (𝒟.ν l)
  pos : ∀ l, 0 < (𝒟.ν l).natDegree
  val_fld_5412 : Bounded2 g 𝒟.E
  val_fld_3670 : 𝒟.matrix_linear_eq_lem_128 ∣ 𝒟.E
  val_fld_4492 : 𝒟.lead ∣ 𝒟.E

omit [Fintype ι] [DecidableEq ι] in
structure ConvexMeasureNs1108 {F : Type} [CommRing F] (t : ι → F) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) : Prop where
  zero : IsWittMvpolyPolyEqZeroPred2 (Set.range 𝒟.rel) t
  ne_zero : aeval t 𝒟.E ≠ 0
  dvd : D ∣ 𝒟.E
  inside : ∀ (R : Type) [CommRing R] [IsDomain R] (x : ι → R), IsWittMvpolyPolyEqZeroPred2 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 →
    IsWittMvpolyPolyEqZeroPred2 S x
end PlaquetteModels

def MvpolyPolyCoeffStruct62 : Prop := ∀ (τ : Type) (g e j : ℕ) (ν : Polynomial (MvPolynomial τ ℤ)), PolynomialRingsNs1488 g ν →
  0 < ν.natDegree → j ≤ e → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ e * Polynomial.X ^ j = q * ν + r ∧ r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      (∀ k, Bounded2 (e * (g + 1)) (q.coeff k) ∧ Bounded2 (e * (g + 1)) (r.coeff k)) ∧ (j < ν.natDegree → q = 0)

def WittSubspaceStruct2 : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (t : ι → F),
  Exceptional g (fun l : T => t l) → ∃ i ∈ T, PolynomialRingsNs1624 g (fun l : T.erase i => t l) (t i)

def IsWittPolyDerivExistsPred6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p]
  (ν : Polynomial (WittVector p K)) (a : K), ν.leadingCoeff.coeff 0 ≠ 0 → ν.eval₂ WittVector.constantCoeff a = 0 →
    (Polynomial.derivative ν).eval₂ WittVector.constantCoeff a ≠ 0 → ∃ y, ν.eval y = 0 ∧ y.coeff 0 = a

variable (G : ℕ → ℕ)

def MvpolyPolyNatDegStruct4 : Prop := ∀ (τ : Type) (g : ℕ) (ν h : Polynomial (MvPolynomial τ ℤ)), PolynomialRingsNs1488 g ν →
  PolynomialRingsNs1488 g h → 0 < ν.natDegree → ∃ q r : Polynomial (MvPolynomial τ ℤ),
    Polynomial.C ν.leadingCoeff ^ g * h = q * ν + r ∧ r.natDegree < ν.natDegree ∧ PolynomialRingsNs1488 (G g) r

def IsMvpolyPolyIdealExistsPred : Prop := ∀ (τ β : Type) [Fintype β] (g : ℕ) (ν : β → Polynomial (MvPolynomial τ ℤ))
  (h : Polynomial (MvPolynomial (β ⊕ τ) ℤ)), card β ≤ g → (∀ b, PolynomialRingsNs1488 g (ν b) ∧ 0 < (ν b).natDegree) →
  PolynomialRingsNs1488 g h → h.Monic → ∃ (χ : Polynomial (MvPolynomial τ ℤ)) (e : ℕ), PolynomialRingsNs1488 (G g) χ ∧
    χ.leadingCoeff = (∏ b, (ν b).leadingCoeff) ^ e ∧ ∀ (R : Type) [CommRing R] [IsDomain R] (w : τ → R) (x : β → R)
      (z : R), (∀ b, mvpolyPolyMvpolyDef_76 w (x b) (ν b) = 0) → mvpolyPolyMvpolyDef_76 (Sum.elim x w) z h = 0 → mvpolyPolyMvpolyDef_76 w z χ = 0

def IsAnalyticExistsPred4 : Prop := ∀ (τ F : Type) [Field F] [CharZero F] (g : ℕ) (w : τ → F) (x : F), PolynomialRingsNs1624 g w x →
  ∃ ν : Polynomial (MvPolynomial τ ℤ), PolynomialRingsNs1488 (G g) ν ∧ 0 < ν.natDegree ∧ aeval w ν.leadingCoeff ≠ 0 ∧
    mvpolyPolyMvpolyDef_76 w x ν = 0 ∧ mvpolyPolyMvpolyDef_76 w x (Polynomial.derivative ν) ≠ 0

def HeightTransfer : Prop := ∀ (ι F : Type) [DecidableEq ι] [Field F] [CharZero F] (g : ℕ) (T : Finset ι) (i : ι)
  (t : ι → F) (x : F), i ∈ T → PolynomialRingsNs1624 g (fun l : T.erase i => t l) (t i) → PolynomialRingsNs1624 g (fun l : T => t l) x →
    PolynomialRingsNs1624 (G g) (fun l : T.erase i => t l) x

def MvpolyPolyCardStruct26 : Prop := ∀ (ι : Type) [Fintype ι] (g : ℕ), card ι ≤ g →
  ∃ s : Finset (MvPolynomial ι ℤ), s.card ≤ G g ∧ ∀ q, Bounded2 g q → q ∈ s

def IsWittMvpolyPolyLePred20 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F) (T : Finset ι), card ι ≤ g → IsMvpolyPolyMvpolyMemPred g S →
  Bounded2 g D → IsWittMvpolyPolyEqZeroPred2 S t → aeval t D ≠ 0 → (∀ l ∉ T, PolynomialRingsNs1624 g (fun i : T => t i) (t l)) →
    (∃ 𝒟 : PlaquetteModels ι, 𝒟.Sized2 (G g) ∧ 𝒟.ConvexMeasureNs1108 t S D) ∨ Exceptional (G g) fun i : T => t i

def IsArtinGaloisExistsPred468 : Prop := ∀ (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (g : ℕ)
  (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F), card ι ≤ g → IsMvpolyPolyMvpolyMemPred g S → Bounded2 g D →
  IsWittMvpolyPolyEqZeroPred2 S t → aeval t D ≠ 0 → ∃ 𝒟 : PlaquetteModels ι, 𝒟.Sized2 (G g) ∧ 𝒟.ConvexMeasureNs1108 t S D

def MvpolyPolyPrimeStruct42 {μ ι : Type} [Fintype μ] [Fintype ι] (e : μ → ι) : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (g : ℕ) (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (t : ι → F),
    card μ + card ι ≤ g → IsMvpolyPolyMvpolyMemPred g S → Bounded2 g D → IsWittMvpolyPolyEqZeroPred2 S t → aeval t D ≠ 0 →
    ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), IsMvpolyPolyMvpolyMemPred (G g) S' ∧ Bounded2 (G g) D' ∧
      IsWittMvpolyPolyEqZeroPred2 S' (t ∘ e) ∧ aeval (t ∘ e) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
        [CharP K p] (y : μ → WittVector p K), IsWittMvpolyPropPred S' D' y → ∃ x, IsWittMvpolyPropPred S D x ∧ x ∘ e = y

def WittSubspaceStruct176 : Prop := ∀ (μ : Type) [Fintype μ], MvpolyPolyPrimeStruct42 G (some : μ → Option μ)

def PolynomialRingsNs82 : Prop := ∀ (μ ι : Type) [Fintype μ] [Fintype ι] (e : μ → ι), MvpolyPolyPrimeStruct42 G e

def IsWittSubspaceEqPred928 : Prop := MvpolyPolyCoeffStruct62 → ∀ G G', Lift G G' → MvpolyPolyNatDegStruct4 G'
def IsPolynomialRingsEqPred358 : Prop := MvpolyPolyCoeffStruct62 → ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred G'
def IsCoreArithmeticEqPred1560 : Prop := ∀ G G', Lift G G' → IsAnalyticExistsPred4 G'
def IsCoreArithmeticEqPred906 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred G → IsAnalyticExistsPred4 G → HeightTransfer G'
def IsWittSubspaceEqPred308 : Prop := ∀ G G', Lift G G' → MvpolyPolyCardStruct26 G'
def WittSubspaceNs1042 : Prop := ∀ G G', Lift G G' → IsMvpolyPolyIdealExistsPred G → IsAnalyticExistsPred4 G → MvpolyPolyCardStruct26 G → IsWittMvpolyPolyLePred20 G'
def IsCoreArithmeticEqPred2824 : Prop := WittSubspaceStruct2 → ∀ G G', CoreArithmeticNs78 1 G G' → HeightTransfer G → IsWittMvpolyPolyLePred20 G → IsArtinGaloisExistsPred468 G'
def PolynomialRingsShiftNs2 : Prop := IsWittPolyDerivExistsPred6 → ∀ G G', Lift G G' → MvpolyPolyNatDegStruct4 G → IsMvpolyPolyIdealExistsPred G → IsAnalyticExistsPred4 G →
  MvpolyPolyCardStruct26 G → WittSubspaceStruct176 G'
def IsWittSubspaceEqPred66 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → WittSubspaceStruct176 G → PolynomialRingsNs82 G'

end Arithmetic2.CurveReduction.EffectiveForm
