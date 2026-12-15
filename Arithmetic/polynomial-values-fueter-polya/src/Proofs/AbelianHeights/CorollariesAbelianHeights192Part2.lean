module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticPred94Part3

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def abelianHeightsDef_192 (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def polynomialRingsDef_88 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def abelianHeightsDef_246 (τ : ℍ) : ℂ := 12 * (abelianHeightsDef_192 τ).g₂

noncomputable def abelianHeightsDef_328 (τ : ℍ) : ℂ := 216 * (abelianHeightsDef_192 τ).g₃

noncomputable def abelianHeightsDef_74 (τ : ℍ) : ℂ := (abelianHeightsDef_246 τ ^ 3 - abelianHeightsDef_328 τ ^ 2) / 1728

noncomputable def zmodDef_170 (τ : ℍ) : ℂ := abelianHeightsDef_246 τ ^ 3 / abelianHeightsDef_74 τ

noncomputable def zmodZmodDef_50 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (abelianHeightsDef_192 τ).weierstrassP (polynomialRingsDef_88 p v τ)

noncomputable def absZmodDef_24 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => abelianHeightsDef_246 τ * abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ / abelianHeightsDef_74 τ
  | 1 => abelianHeightsDef_246 τ ^ 2 * zmodZmodDef_50 p v τ ^ 2 / abelianHeightsDef_74 τ
  | 2 => abelianHeightsDef_328 τ * zmodZmodDef_50 p v τ ^ 3 / abelianHeightsDef_74 τ

def abelianHeightsDef_274 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def zmodDef_408 (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def zmodDef_236 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (zmodZmodDef_50 p a τ - zmodZmodDef_50 p b τ) ^ 12 / abelianHeightsDef_74 τ ^ 2

def IsAbelianHeightsIffPred10 : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, discrMatrixDef τ = z) ∧ ∀ τ₁ τ₂ : ℍ, discrMatrixDef τ₁ = discrMatrixDef τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def IsAnalyticOrderEqZeroPred : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => discrMatrixDef (ofComplex z) - discrMatrixDef τ₀) (τ₀ : ℂ) =
    if discrMatrixDef τ₀ = 0 then 3 else if discrMatrixDef τ₀ = 1728 then 2 else 1

def IsNormAbsLePred6 : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖discrMatrixDef τ‖ - 2 * π * τ.im| ≤ 100

def IsAbelianHeightsEqPred250 : Prop := ∀ τ : ℍ, zmodDef_170 τ = discrMatrixDef τ

def IsPrimeZmodEqPred4 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    absZmodDef_24 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = absZmodDef_24 k p v τ

def IsPrimeZmodExistsPred2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p v τ) β

def IsPrimeZmodNeZeroPred2 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (zmodDef_408 p) = zmodDef_408 p ^ s.val →
    PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p v τ) β →
    PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 k p * absZmodDef_24 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def IsPrimeZmodEqPred12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    absZmodDef_24 0 p v τ ^ 2 = (discrMatrixDef τ - 1728) * absZmodDef_24 1 p v τ ∧
      absZmodDef_24 0 p v τ ^ 3 = discrMatrixDef τ * (discrMatrixDef τ - 1728) * absZmodDef_24 2 p v τ

def IsPrimeZmodExistsPred22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, zmodZmodDef_50 p a τ ≠ zmodZmodDef_50 p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ matrixZmodPrimeDef p ∧ β' n ∈ matrixZmodPrimeDef p) ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m * zmodDef_236 p a b τ) β ∧
      PolynomialRingsNs2194 p A (fun τ => p ^ m / zmodDef_236 p a b τ) β'

open Classical in
def IsMvpolyPolySumExistsPred4 : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ PolynomialRingsNs2194 n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (discrMatrixDef τ)) H

def IsMatrixPrimeCardExistsPred : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def MvpolyPolyCoeffStruct14 : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def matrixAbsDef_12 (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def mvpolyPolyAbsDef_84 (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def mvpolyPolyZmodDef (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => abelianHeightsDef_274 k p * absZmodDef_24 k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((matrixAbsDef_12 l B).map ((↑) : ℤ → ZMod p)).mulVec a) (mvpolyPolyAbsDef_84 l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def IsMvpolyPolyPrimeExistsPred6 : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvpolyPolyZmodDef k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyPolyZmodDef k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ matrixZmodPrimeDef p, β n = l * c) ∧
      PolynomialRingsNs2194 p A (fun τ => (mvpolyPolyZmodDef k p l (g • τ)).coeff m) β

def IsAbelianHeightsExistsPred18 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ PolynomialRingsNs2194 1 1 discrMatrixDef fun n => (c n : ℂ)

def IsPrimeZmodEqPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodZmodDef_50 p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * zmodZmodDef_50 p v τ

def IsCardEqZeroPred4 : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if discrMatrixDef τ = 0 then 3 else if discrMatrixDef τ = 1728 then 2 else 1)

def IsPrimeZmodExistsPred10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 0 p * absZmodDef_24 0 p ![s, -1] τ) β →
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 0 p * absZmodDef_24 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zmodDef_408 p ^ s.val - zmodDef_408 p ^ s'.val)

end Corollaries
