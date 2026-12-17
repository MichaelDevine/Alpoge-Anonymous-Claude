module
public import Proofs.WittVector.WittMvpolyPrime18

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable (p : ℕ)

def aux_sym_3836 (i j : Fin 2) : aux_sym_384 aux_decl_560 := ⟨(i, (j : ℕ)), j.isLt⟩

def mvpolyCoeffSumDef_31 (Φ : MvPolynomial (Fin 2) ℤ) : MvPolynomial (Fin 2) ℤ :=
  ∑ m ∈ (expand p Φ - Φ ^ p).support, monomial m ((expand p Φ - Φ ^ p).coeff m / (p : ℤ))

def aux_sym_7392 (a b : ℕ) (x : Fin 2 → ℤ) : MvPolynomial (Fin 2) ℤ := C (x 1 ^ a) * X 0 ^ b - C (x 0 ^ b) * X 1 ^ a

def aux_sym_3053 (a b w : ℕ) : ℕ := ((Finset.range (w + 1) ×ˢ Finset.range (w + 1)).filter fun q => a * q.1 + b * q.2 = w).card

variable [Fact p.Prime]

abbrev aux_sym_7328 : Type := aux_sym_1256.aux_sym_7932 p
abbrev aux_sym_7579 : Type := MvPolynomial (Fin 2) (aux_sym_7328 p)
abbrev aux_sym_1448 : Type := Polynomial (aux_sym_7579 p)

def mvpolyDef_159 (Φ : MvPolynomial (Fin 2) ℤ) : aux_sym_7579 p := map (Int.castRingHom (aux_sym_7328 p)) Φ

def mvpolyDef_50 (Φ : MvPolynomial (Fin 2) ℤ) : aux_sym_7579 p := map (Int.castRingHom (aux_sym_7328 p)) (mvpolyCoeffSumDef_31 p Φ)

def AuxNs712 (a b : ℕ) (Φ : MvPolynomial (Fin 2) ℤ) : Prop :=
  Squarefree (mvpolyDef_159 p Φ) ∧ ((a = 1 ∧ b = 1) ∨ (¬ (X 0 : aux_sym_7579 p) ∣ mvpolyDef_159 p Φ ∧ ¬ (X 1 : aux_sym_7579 p) ∣ mvpolyDef_159 p Φ))

def lo : aux_sym_7579 p →ₐ[aux_sym_7328 p] AuxStruct4 (aux_sym_7328 p) aux_decl_560 := rename fun i => aux_sym_3836 i 0

def aux_sym_9454 (a b : ℕ) : AuxStruct4 (aux_sym_7328 p) aux_decl_560 :=
  C (b : aux_sym_7328 p) * X (aux_sym_3836 1 0) ^ p * X (aux_sym_3836 0 1) - C (a : aux_sym_7328 p) * X (aux_sym_3836 0 0) ^ p * X (aux_sym_3836 1 1)

def aux_sym_240 (a b : ℕ) : aux_sym_1448 p →+* AuxStruct4 (aux_sym_7328 p) aux_decl_560 := Polynomial.eval₂RingHom (lo p).toRingHom (aux_sym_9454 p a b)

def aux_decl_613 (a b : ℕ) (x : Fin 2 → ℤ) (f : aux_sym_1448 p) : aux_sym_7328 p := ev (aux_sym_7328 p) aux_decl_560 (wittDef_21 p (aux_sym_7328 p) x) (aux_sym_240 p a b f)

def mvpolyPolySumDef_10 (b : ℕ) (f : aux_sym_1448 p) : aux_sym_1448 p :=
  f.sum (fun j q => Polynomial.monomial j (pderiv 0 q)) -
    Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p * X 0 ^ (p - 1)) * Polynomial.derivative f

def mvpolyPolyDef_21 (b : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : aux_sym_1448 p :=
  Polynomial.C (pderiv 0 (mvpolyDef_159 p Ψ) ^ p) * Polynomial.X + Polynomial.C (C (b : aux_sym_7328 p) * X 1 ^ p * mvpolyDef_50 p Ψ)

def mvpolyPolyDef_38 (a : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) : aux_sym_1448 p :=
  -(Polynomial.C (pderiv 1 (mvpolyDef_159 p Ψ) ^ p) * Polynomial.X) + Polynomial.C (C (a : aux_sym_7328 p) * X 0 ^ p * mvpolyDef_50 p Ψ)

def AuxNs4987 (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : aux_sym_7579 p :=
  C (algebraMap (ZMod p) (aux_sym_7328 p) l) * pderiv 0 (mvpolyDef_159 p Ψ) + C (algebraMap (ZMod p) (aux_sym_7328 p) m) * pderiv 1 (mvpolyDef_159 p Ψ)

def mvpolyPolyAlgHomDef_35 (a b : ℕ) (l m : ZMod p) (Ψ : MvPolynomial (Fin 2) ℤ) : aux_sym_1448 p :=
  Polynomial.C (C (algebraMap (ZMod p) (aux_sym_7328 p) l)) * mvpolyPolyDef_21 p b Ψ - Polynomial.C (C (algebraMap (ZMod p) (aux_sym_7328 p) m)) * mvpolyPolyDef_38 p a Ψ

def coeffDef_16 (a b E : ℕ) (f : aux_sym_1448 p) : Prop :=
  ∀ j, (f.coeff j).IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) (E - p * (a + b) * j) ∧
    (E < p * (a + b) * j → f.coeff j = 0)

def polyFinsetSumDef_2 (a b : ℕ) (h : aux_sym_7579 p) (om : aux_sym_1448 p) (r : ℕ) (Q : aux_sym_1448 p) : Prop :=
  ∃ (s : aux_sym_7579 p) (w n : ℕ) (c : ℕ → aux_sym_7579 p), s.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w ∧ IsRelPrime s h ∧
    (∀ j, h ^ (r - p * j) ∣ c j) ∧ Polynomial.C s * Q = ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * om ^ j

def polyDef_69 (a b : ℕ) (h : aux_sym_7579 p) (om : aux_sym_1448 p) : Prop :=
  ∃ (u v g : aux_sym_7579 p) (w : ℕ), om = Polynomial.C u * Polynomial.X + Polynomial.C v ∧
    u.IsWeightedHomogeneous (aux_sym_5167.AuxNs191.wt a b) w ∧ IsRelPrime u h ∧ mvpolyPolySumDef_10 p b om = Polynomial.C (h ^ (p - 1) * g)

def aux_decl_357 (b T : ℕ) (Q : aux_sym_1448 p) : Matrix (Fin (T + 1)) (Fin (T + 1)) (aux_sym_7579 p) := fun k j => ((mvpolyPolySumDef_10 p b)^[k] Q).coeff j

end

end aux_sym_5167.AuxNs191.aux_sym_9507
