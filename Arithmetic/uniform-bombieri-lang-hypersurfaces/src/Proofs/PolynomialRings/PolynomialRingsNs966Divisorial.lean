import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758
import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open MvPolynomial Arithmetic2.V.EffectiveForm

section
variable {K : Type} [Field K] [CharZero K] {n : ℕ}

def IsDivisorial (n : ℕ) (O : ValuationSubring K) : Prop :=
  (∀ a : ℚ, algebraMap ℚ K a ∈ O) ∧ O ≠ ⊤ ∧ ∃ z : Fin (n - 1) → K, (∀ i, z i ∈ O) ∧
    ∀ P : MvPolynomial (Fin (n - 1)) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1

def matrix_linear_eq_lem_128 (δ : Fin n → Derivation ℚ K K) (u : Fin n → K) : K := (Matrix.of fun i j => δ j (u i)).det

def SchemesCurvesSchemeNs {ι : Type} (O : ValuationSubring K) (t : ι → K) : Prop := (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def IsValLePred10 (O : ValuationSubring K) (strict : Prop) (D : Derivation ℚ K K) (g : K) : Prop :=
  O.valuation (D g / g) ≤ 1 ∧ (strict → O.valuation g = 1 → O.valuation (D g / g) < 1)

abbrev ring (z : Fin n → K) : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range z)

def IsPolynomialRingsEqPred858 (D : Fin n → Derivation ℚ K K) (z : Fin n → K) : Prop := ∀ i j, D i (z j) = if i = j then 1 else 0

def IsMvpolyPolyValLtPred (h : ℕ) (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop :=
  SchemesCurvesSchemeNs O z ∧ O.valuation (z i) < 1 ∧
    ∀ c : MvPolynomial (Fin n) ℤ, Bounded2 h c → ¬ X i ∣ c → O.valuation (aeval z c) = 1

def IsMvpolyPolyEqPred2 (O : ValuationSubring K) (z : Fin n → K) (i : Fin n) : Prop := ∀ h, IsMvpolyPolyValLtPred h O z i

def mvpolyPolyDef_778 (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : K := W.eval₂ (aeval z).toRingHom y

def IsDerivMvpolyPolyNeZeroPred (z : Fin n → K) (y : K) (W : Polynomial (MvPolynomial (Fin n) ℤ)) : Prop :=
  W.Monic ∧ mvpolyPolyDef_778 z y W = 0 ∧ mvpolyPolyDef_778 z y W.derivative ≠ 0 ∧ (gen fun o : Option (Fin n) => o.elim y z) = ⊤

def CoreArithmeticNs2844 (g : ℕ) (z : Fin n → K) : Prop := AlgebraicIndependent ℚ z ∧ n ≤ g ∧
  ∃ s ≤ g, ∃ w : Fin s → K, (∀ l, AlgOfSize g z (w l)) ∧ gen w = ⊤

def IsValLtPred (g : ℕ) (z : Fin n → K) (D : Fin n → Derivation ℚ K K) (O O' : ValuationSubring K) : Prop :=
  IsDivisorial n O' ∧ (∀ j, ∀ x ∈ O', D j x ∈ O') ∧
    ∀ x, AlgOfSize g z x → (x ∈ O → x ∈ O') ∧ (O.valuation x < 1 → O'.valuation x < 1)
end

def PolynomialRingsNs1742 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n h : ℕ) (z : Fin n → K)
  (c : MvPolynomial (Fin n) ℤ), SchemesCurvesSchemeNs O z → c ≠ 0 → Bounded2 h c → O.valuation (aeval z c) < 1 →
    ∃ (p : MvPolynomial (Fin n) ℤ) (i : Fin n), Bounded2 (h * h + h) p ∧ i ∈ c.vars ∧ O.valuation (aeval z p) < 1 ∧
      O.valuation (aeval z (pderiv i p)) = 1

def PolynomialRingsNs1984 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (i : Fin n), z i ≠ 0 → IsMvpolyPolyEqPred2 O z i → IsDivisorial n O

def PolynomialRingsStruct372 : Prop := ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (i : Fin n), IsTranscendenceBasis ℚ z → IsPolynomialRingsEqPred858 D z → IsMvpolyPolyEqPred2 O z i → ∀ x,
    IsValLePred10 O True (z i • D i) x ∧ ∀ j, j ≠ i → IsValLePred10 O False (D j) x

def PolynomialRingsNs22 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K) (y : K)
  (W : Polynomial (MvPolynomial (Fin n) ℤ)), AlgebraicIndependent ℚ z → IsDerivMvpolyPolyNeZeroPred z y W → ∀ b,
    IsIntegral (ring z) b → mvpolyPolyDef_778 z y W.derivative * b ∈ Algebra.adjoin ℚ (insert y (Set.range z))

def MatrixLinearNs2156 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (d : Fin n → Derivation ℚ K K) (u : Fin n → K),
  (IsPolynomialRingsEqPred858 d u → ∀ i x, matrix_linear_eq_lem_128 d (Function.update u i x) = d i x) ∧ (matrix_linear_eq_lem_128 d u ≠ 0 → AlgebraicIndependent ℚ u ∧
    ∃ D : Fin n → Derivation ℚ K K, IsPolynomialRingsEqPred858 D u ∧ ∀ u', matrix_linear_eq_lem_128 d u' = matrix_linear_eq_lem_128 D u' * matrix_linear_eq_lem_128 d u)

def ArtinGaloisMainNs4 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), IsMvpolyPolyPropPred238 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ Specialises w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def PolynomialRingsNs2248 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), Specialises w x → (∀ i ∉ T, aeval w (ρ i) = 0) → IsMvpolyPolyPropPred238 T ρ x → IsMvpolyPolyPropPred238 T ρ w

variable (G : ℕ → ℕ)

def NcardAbsStruct10 : Prop := ∀ (E : ArtinGaloisNs758) (g : ℕ), Fintype.card E.τ ≤ g →
  {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ G g

def ArtinGaloisNs748 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z z' : Fin n → K), CoreArithmeticNs2844 g z →
  AlgebraicIndependent ℚ z' → (∀ l, AlgOfSize g z (z' l)) → CoreArithmeticNs2844 (G g) z' ∧ ∀ h ≥ g, ∀ x,
    (AlgOfSize h z x → AlgOfSize (G h) z' x) ∧ (AlgOfSize h z' x → AlgOfSize (G h) z x)

def AbelianHeightsNs20 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (n : ℕ) (z : Fin n → K), CoreArithmeticNs2844 g z →
  ∃ y W, IsDerivMvpolyPolyNeZeroPred z y W ∧ PolynomialRingsNs1488 (G g) W ∧ AlgOfSize (G g) z y

def CoreArithmeticNs50 : Prop := ∀ (g : ℕ) (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (n : ℕ) (z : Fin n → K)
  (D : Fin n → Derivation ℚ K K) (c : K), CoreArithmeticNs2844 g z → IsPolynomialRingsEqPred858 D z → SchemesCurvesSchemeNs O z → c ≠ 0 → AlgOfSize g z c →
  O.valuation c < 1 → (∀ x ∈ O, AlgOfSize (G g) z x → ∀ j, D j x ∈ O) → ∃ O', IsValLtPred g z D O O'

end Arithmetic2.MilnorWood.PolynomialRingsNs966
