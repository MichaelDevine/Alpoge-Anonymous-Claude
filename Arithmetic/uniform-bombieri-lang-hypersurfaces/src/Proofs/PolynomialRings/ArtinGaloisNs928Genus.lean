import Proofs.ArtinGalois.GeneralPositionCutOutIn
import Proofs.ArtinGalois.PolynomialRingsNsMatrixLinearNs232

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs928
open MvPolynomial IntermediateField PolynomialRingsNs UniformBounds GT Set

section IsCombinatoricsGraphIffPred16
variable (k E : Type) [Field k] [Field E] [Algebra k E] {Ω R ι α : Type} [Field Ω] [Field R] [Algebra Ω R] {n : ℕ}
def genus : ℕ :=
  sInf {g | ∀ D : Place k E →₀ ℕ, ∃ f : Fin (D.degree + 1 - g) → E, LinearIndependent k f ∧ ∀ i (v : Place k E), v.ArtinGaloisNs3068 (f i) (-D v)}
variable {E}
def ArtinGaloisNs1088 (Λ : Type) [CommRing Λ] [Algebra Λ R] [Algebra Λ E] (G : Finset R) (p : R → E) : Prop :=
  ∃ φ : Algebra.adjoin Λ (G : Set R) →ₐ[Λ] E, ∀ a, φ a = p a
def MatrixLinearNs2764 {Γ : Type} [LinearOrderedCommMonoidWithZero Γ] (J : Set ι) (w : Valuation E Γ) (x : ι → E) : Prop := ∃ j ∈ J, ∀ i, w (x i) ≤ w (x j)
def count_2 (J : Set ι) (y : ι → E) : ℕ := {v : Place k E | ¬ MatrixLinearNs2764 J v.val y}.ncard
def ConvexMeasureNs240 (z : Fin n → R) (D : Fin n → Derivation Ω R R) : Prop :=
  (⊤ : IntermediateField Ω R).FG ∧ IsTranscendenceBasis Ω z ∧ (Matrix.of fun i j => D i (z j)) = 1
def Log2 (D : Fin n → Derivation Ω R R) (J : Set ι) (x : ι → R) (m : ℕ) (a : α → R) (f : R) : Prop :=
  ∀ O : ValuationSubring R, IsDiscreteValuationRing O → (∀ c : Ω, algebraMap Ω R c ∈ O) → ∃ (l : α) (u : Fin n → R),
    (MatrixLinearNs2764 J O.valuation x → ∀ j, O.valuation (u j) = 1) ∧ O.valuation f ≤ O.valuation (a l * (Matrix.of fun i j => D i (u j) / u j).det ^ m)
variable (Ω) in
def IsPolynomialRingsExistsPred52 (J : Set ι) (x : ι → R) : Prop := ∃ (n : ℕ) (z : Fin n → R) (D : Fin n → Derivation Ω R R) (m : ℕ) (g : R),
  ConvexMeasureNs240 z D ∧ 0 < m ∧ g ≠ 0 ∧ Log2 D J x m ![1] g ∧ ∀ i, Log2 D J x m ![1] (g * z i)
variable (R) in
def Curves [Algebra k R] (q : ℕ → ∀ (E : Type) [Field E] [Algebra k E], (R → E) → Prop) : Prop :=
  ∃ (G : Finset R) (C : ℕ), ∀ (E : Type) [Field E] [Algebra k E] [MatrixLinearNs232 k E] (p : R → E), ArtinGaloisNs1088 k G p → q C E p
end IsCombinatoricsGraphIffPred16

def ConvexMeasureNs564 (q : ∀ (k Ω R ι β : Type) [Field k] [Field Ω] [Field R] [Algebra Ω R] [Algebra k R] [Fintype ι] [Fintype β], Set ι → (ι → R) → (β → R) → Prop) : Prop :=
  PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → ∀ (ι β : Type) [Fintype ι] [Fintype β] (J : Set ι) (x : ι → R) (b : β → Ω),
    (∃ j ∈ J, x j ≠ 0) → Algebra.IsAlgebraic (adjoin k (range b)) Ω → q k Ω R ι β J x (algebraMap Ω R ∘ b)

def WittSubspaceNs612 : Prop := ConvexMeasureNs564 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => Algebra.IsAlgebraic (adjoin Ω {c | ∃ i j, c = x i / x j}) R →
  ∀ n z (D : Fin n → Derivation Ω R R), ConvexMeasureNs240 z D → ∀ m > 0, ∀ (r s : ℕ) (a : Fin r → R) (f : Fin s → R), a ≠ 0 → (∀ i, Log2 D J x m a (f i)) → ∀ ε > (0 : ℝ),
    Curves k R fun C E _ _ p => (ht k (p ∘ f) : ℝ) ≤ m * count_2 k J (p ∘ x) + ht k (p ∘ a) + ε * ht k (p ∘ x) + (C * (genus k E + ∑ i, deg_ne_lem k (p (b i))) : ℕ)
def IsSumLePred70 : Prop := ConvexMeasureNs564 fun k Ω R _ _ _ _ _ _ _ _ _ J x b => IsPolynomialRingsExistsPred52 Ω J x →
  Curves k R fun C E _ _ p => ht k (p ∘ x) ≤ (C * (2 * genus k E + count_2 k J (p ∘ x) - 2 + ∑ i, deg_ne_lem k (p (b i))) : ℕ)
def Hyperbolic : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N δ : ℕ), ∃ B : ℕ, ∀ X : Set (Fin N → k), GeneralPosition.CutOutInWeight δ X →
  ∀ (R : Type) [Field R] [Algebra k R] (ξ : Fin N → R), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ X, eval x P = 0) → GeneralType k (adjoin k (range ξ)) →
    ∃ P : MvPolynomial (Fin N) k, P.totalDegree ≤ B ∧ aeval ξ P ≠ 0 ∧ ∀ (E : Type) [Field E] [Algebra k E] [MatrixLinearNs232 k E] (y : Fin N → E),
      (∀ Q : MvPolynomial (Fin N) k, aeval ξ Q = 0 → aeval y Q = 0) → aeval y P ≠ 0 → ∀ i, deg_ne_lem k (y i) ≤ B * (genus k E - 1)
def MvpolyPolyFinrankStruct : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (N d : ℕ) (F : MvPolynomial (Fin N) k), F.IsHomogeneous d →
  (∀ x, (∀ i, eval x (pderiv i F) = 0) → x = 0) → ∀ ε > (0 : ℝ), ∃ (P : MvPolynomial (Fin N) k) (C : ℕ), P ≠ 0 ∧
    ∀ (E : Type) [Field E] [Algebra k E] [MatrixLinearNs232 k E] (y : Fin N → E), aeval y P ≠ 0 →
      (d - N - ε) * ht k y ≤ {v : Place k E | d * v.artinGaloisDef_1198 y < v.nat_deg_exists_lem (aeval y F)}.ncard + C * genus k E

def BombieriLang : Prop := PolynomialRingsNs2322 fun k Ω R _ _ _ _ _ _ => IsAlgClosed k → (⊤ : IntermediateField k Ω).FG → GeneralType Ω R →
  (∀ G : Finset R, ∃ p : R → Ω, ArtinGaloisNs1088 Ω G p) → ∃ K : IntermediateField k R, GeneralType k K ∧ adjoin Ω (K : Set R) = ⊤ ∧
    Algebra.trdeg Ω R = Algebra.trdeg k K ∧ ∀ a ∈ K, ∃ G : Finset R, ∀ p : R → Ω, ArtinGaloisNs1088 Ω G p → p a ∈ range (algebraMap k Ω)
def IsPolyNatDegIffPred : Prop := (∀ (k E : Type) [Field k] [IsAlgClosed k] [CharZero k] [Field E] [Algebra k E] [MatrixLinearNs232 k E], polynomial_rings_prop_of_mvpoly_poly_lem_412 k E = 2 - 2 * genus k E) ∧
  ∀ (Ω R ι : Type) [Field Ω] [CharZero Ω] [Field R] [Algebra Ω R] [Fintype ι] [Nonempty ι] (x : ι → R), IsPolynomialRingsExistsPred52 Ω univ x ↔ GeneralType Ω R

def Quantitative : Prop := WittSubspaceNs612 ∧ IsSumLePred70 ∧ Hyperbolic ∧ MvpolyPolyFinrankStruct ∧ BombieriLang ∧ IsPolyNatDegIffPred

end ArtinGaloisNs928
