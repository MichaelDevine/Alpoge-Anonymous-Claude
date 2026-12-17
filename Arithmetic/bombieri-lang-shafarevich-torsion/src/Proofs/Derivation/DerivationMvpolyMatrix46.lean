import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldPoly
import Proofs.MvPolynomial.MvpolyPolyIdeal13

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_2662

noncomputable section

def mvpolyIdealComplexDef_34 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℕ :=
  (Algebra.trdeg ℂ (MvPolynomial (Fin n) ℂ ⧸ q)).toNat

def complexFinsetCardDef_6 {n : ℕ} (Y : Set (Fin n → ℂ)) (r : ℕ) : Prop :=
  ∃ T : Finset (Fin n), T.card ≤ r ∧ ∀ i : Fin n,
    (∃ c : ℂ, aux_sym_1422.complexDef_637 c ∧ ∀ x ∈ Y, x i = c) ∨
      ∃ a ∈ T, ∃ N : ℕ, ∀ x ∈ Y, aux_sym_1422.complexDef_349 N (x a) (x i)

def aux_sym_3781 {n : ℕ} (q : Ideal (MvPolynomial (Fin n) ℂ)) : ℤ :=
  ((sInf {r : ℕ | complexFinsetCardDef_6 (aux_sym_1422.mvpolyIdealComplexDef_50 q) r} : ℕ) : ℤ) - (mvpolyIdealComplexDef_34 q : ℤ)

def aux_sym_5590 (z : ℂ) : ℂ := if h : 0 < z.im then aux_sym_1422.aux_sym_8934 ⟨z, h⟩ else 0

def aux_sym_3524 {n : ℕ} (z : Fin n → ℂ) : Fin n → ℂ := fun i => aux_sym_5590 (z i)

def mvpolyComplexFinsetDef_5 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) : Set (Fin n → ℂ) :=
  {y | ∀ F ∈ aux_sym_4881, MvPolynomial.eval y F = 0}

def mvpolyMatrixDetDef_2 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n))
    (g : Fin n → Matrix (Fin 2) (Fin 2) ℝ) (z : Fin n → ℂ) : Prop :=
  aux_sym_3524 z ∈ mvpolyComplexFinsetDef_5 aux_sym_4881 ∧ ∀ i : Fin n,
    |(z i).re| ≤ 1 / 2 ∧ 1 ≤ ‖z i‖ ∧ 0 < (z i).im ∧ 0 < (g i).det ∧
      ((g i 0 0 : ℝ) : ℂ) * z (a i) + ((g i 0 1 : ℝ) : ℂ) =
        z i * (((g i 1 0 : ℝ) : ℂ) * z (a i) + ((g i 1 1 : ℝ) : ℂ)) ∧
      (i ∈ aux_sym_1951 → a i = i ∧ g i 1 0 ≠ 0)

def AuxNs4853 {n : ℕ} (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n))
    (p : Fin n → ℂ) : Prop :=
  ∃ (g : ℂ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ → Fin n → ℂ),
    (∀ (i : Fin n) (r s : Fin 2), AnalyticOnNhd ℂ (fun w => g w i r s) (Metric.ball 0 2)) ∧
    (∀ i : Fin n, AnalyticOnNhd ℂ (fun w => z w i) (Metric.ball 0 2)) ∧
    z 0 = p ∧ (∃ w ∈ Metric.ball (0 : ℂ) 2, z w ≠ z 0) ∧
    (∀ w ∈ Metric.ball (0 : ℂ) 2, aux_sym_3524 (z w) ∈ mvpolyComplexFinsetDef_5 aux_sym_4881 ∧ ∀ i : Fin n,
      0 < (z w i).im ∧ (g w i).det ≠ 0 ∧
        g w i 0 0 * z w (a i) + g w i 0 1 = z w i * (g w i 1 0 * z w (a i) + g w i 1 1) ∧
        (i ∈ aux_sym_1951 → g w i 1 0 ≠ 0)) ∧
    ∀ (i i' : Fin n) (r s r' s' : Fin 2), ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 2, MvPolynomial.eval ![g w i r s, g w i' r' s'] H = 0

def mvpolyMatrixDetDef_6 : Prop :=
  ∀ (n : ℕ) (aux_sym_4881 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (aux_sym_1951 : Finset (Fin n)),
    (∀ i, a (a i) = a i) → (∀ i, a i ∈ aux_sym_1951 → i ∈ aux_sym_1951) → ∀ ε : ℝ, 0 < ε →
    ∃ c : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ (N : Fin n → ℕ) (aux_sym_4990 : Finset (Fin n → ℂ)),
      (∀ z ∈ aux_sym_4990, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧
          (∀ i, (g i).det = N i) ∧ mvpolyMatrixDetDef_2 aux_sym_4881 a aux_sym_1951 g z) →
      c * T ^ ε < (aux_sym_4990.card : ℝ) → ∃ p ∈ aux_sym_4990, AuxNs4853 aux_sym_4881 a aux_sym_1951 p

def mvpolyIdealComplexDef_31 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime → ∀ e : ℤ,
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ aux_sym_3781 q < e) ∧
          ∀ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime → p ≤ q → aux_sym_3781 q < e →
            ∃ q' ∈ Qs, q' ≤ q

def auxDef_11480 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      {q : Ideal (MvPolynomial (Fin n) ℂ) | q.IsPrime ∧ p ≤ q ∧
        ∀ q' : Ideal (MvPolynomial (Fin n) ℂ), q'.IsPrime → p ≤ q' → q' < q →
          aux_sym_3781 q < aux_sym_3781 q'}.Finite

def aux_sym_10271 : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → aux_sym_8266.numberFieldFinrankDef_51 A B →
    ∀ (n : ℕ) (p : Ideal (MvPolynomial (Fin n) ℂ)), p.IsPrime →
      ∃ Qs : Finset (Ideal (MvPolynomial (Fin n) ℂ)),
        (∀ q ∈ Qs, q.IsPrime ∧ p ≤ q ∧ aux_sym_3781 q ≤ 0) ∧
          ∀ x ∈ aux_sym_1422.mvpolyIdealComplexDef_50 p, (∀ i : Fin n, aux_sym_1422.complexDef_637 (x i)) → ∃ q ∈ Qs, x ∈ aux_sym_1422.mvpolyIdealComplexDef_50 q

def aux_sym_332 (C : Type) {F : Type} [Field C] [Field F] [Algebra C F] (s : Set F) : ℕ∞ :=
  (AlgebraicIndependent.matroid C F).eRk s

def auxDef_2825 {ι F : Type} [Field F] (Q R : ι → F) (i : ι) : F :=
  1728 * Q i ^ 3 / (Q i ^ 3 - R i ^ 2)

def derivationAlgHomCardDef_2 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (ι : Type) [Fintype ι] [Nonempty ι] (t P Q R : ι → F),
      (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) →
      (Fintype.card ι : ℕ∞) + 1 ≤ aux_sym_332 C (Set.range t) + aux_sym_332 C (Set.range (auxDef_2825 Q R)) ∨
        ∃ i k : ι, i ≠ k ∧ aux_sym_332 C {t i, t k} ≤ 1 ∧ aux_sym_332 C {auxDef_2825 Q R i, auxDef_2825 Q R k} ≤ 1

end

end aux_sym_2662
