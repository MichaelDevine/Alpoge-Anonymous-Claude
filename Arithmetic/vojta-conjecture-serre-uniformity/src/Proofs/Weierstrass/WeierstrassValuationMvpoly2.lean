module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly10

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def aux_sym_2315 (τ : ℍ) : PeriodPair where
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

noncomputable def aux_sym_728 (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def complexDef_157 (τ : ℍ) : ℂ := 12 * (aux_sym_2315 τ).g₂

noncomputable def complexDef_214 (τ : ℍ) : ℂ := 216 * (aux_sym_2315 τ).g₃

noncomputable def complexDef_55 (τ : ℍ) : ℂ := (complexDef_157 τ ^ 3 - complexDef_214 τ ^ 2) / 1728

noncomputable def aux_sym_4549 (τ : ℍ) : ℂ := complexDef_157 τ ^ 3 / complexDef_55 τ

noncomputable def weierstrassZmodComplexDef (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (aux_sym_2315 τ).weierstrassP (aux_sym_728 p v τ)

noncomputable def zmodComplexDef_17 (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => complexDef_157 τ * complexDef_214 τ * weierstrassZmodComplexDef p v τ / complexDef_55 τ
  | 1 => complexDef_157 τ ^ 2 * weierstrassZmodComplexDef p v τ ^ 2 / complexDef_55 τ
  | 2 => complexDef_214 τ * weierstrassZmodComplexDef p v τ ^ 3 / complexDef_55 τ

def aux_sym_3180 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def zmodComplexDef_20 (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def zmodComplexDef_13 (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (weierstrassZmodComplexDef p a τ - weierstrassZmodComplexDef p b τ) ^ 12 / complexDef_55 τ ^ 2

def complexDef_569 : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, aux_sym_10519 τ = z) ∧ ∀ τ₁ τ₂ : ℍ, aux_sym_10519 τ₁ = aux_sym_10519 τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def complexDef_539 : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => aux_sym_10519 (ofComplex z) - aux_sym_10519 τ₀) (τ₀ : ℂ) =
    if aux_sym_10519 τ₀ = 0 then 3 else if aux_sym_10519 τ₀ = 1728 then 2 else 1

def normLogDef_3 : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖aux_sym_10519 τ‖ - 2 * π * τ.im| ≤ 100

def auxDef_3268 : Prop := ∀ τ : ℍ, aux_sym_4549 τ = aux_sym_10519 τ

def matrixZmodDef_19 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodComplexDef_17 k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = zmodComplexDef_17 k p v τ

def zmodComplexDef_3 : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ aux_sym_540 p) ∧
      AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p v τ) β

def ringHomZmodComplexDef : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (zmodComplexDef_20 p) = zmodComplexDef_20 p ^ s.val →
    AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p v τ) β →
    AuxNs6518 p p (fun τ => aux_sym_3180 k p * zmodComplexDef_17 k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def zmodDef_293 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    zmodComplexDef_17 0 p v τ ^ 2 = (aux_sym_10519 τ - 1728) * zmodComplexDef_17 1 p v τ ∧
      zmodComplexDef_17 0 p v τ ^ 3 = aux_sym_10519 τ * (aux_sym_10519 τ - 1728) * zmodComplexDef_17 2 p v τ

def zmodComplexDef_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, weierstrassZmodComplexDef p a τ ≠ weierstrassZmodComplexDef p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ aux_sym_540 p ∧ β' n ∈ aux_sym_540 p) ∧
      AuxNs6518 p A (fun τ => p ^ m * zmodComplexDef_13 p a b τ) β ∧
      AuxNs6518 p A (fun τ => p ^ m / zmodComplexDef_13 p a b τ) β'

open Classical in
def mvpolyPolyRingHomDef : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ AuxNs6518 n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (aux_sym_10519 τ)) H

def matrixZmodFinsetDef : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def valuationMvpolyPolyDef_2 : Prop :=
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

def aux_sym_9933 (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def aux_sym_10341 (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def mvpolyMatrixZmodDef_4 (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => aux_sym_3180 k p * zmodComplexDef_17 k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((aux_sym_9933 l B).map ((↑) : ℤ → ZMod p)).mulVec a) (aux_sym_10341 l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def mvpolyMatrixZmodDef : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), mvpolyMatrixZmodDef_4 k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (mvpolyMatrixZmodDef_4 k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ aux_sym_540 p, β n = l * c) ∧
      AuxNs6518 p A (fun τ => (mvpolyMatrixZmodDef_4 k p l (g • τ)).coeff m) β

def complexDef_59 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ AuxNs6518 1 1 aux_sym_10519 fun n => (c n : ℂ)

def matrixZmodComplexDef_17 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    weierstrassZmodComplexDef p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * weierstrassZmodComplexDef p v τ

def cardDef_88 : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if aux_sym_10519 τ = 0 then 3 else if aux_sym_10519 τ = 1728 then 2 else 1)

def zmodComplexDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      AuxNs6518 p p (fun τ => aux_sym_3180 0 p * zmodComplexDef_17 0 p ![s, -1] τ) β →
      AuxNs6518 p p (fun τ => aux_sym_3180 0 p * zmodComplexDef_17 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (zmodComplexDef_20 p ^ s.val - zmodComplexDef_20 p ^ s'.val)

end AuxNs3019
