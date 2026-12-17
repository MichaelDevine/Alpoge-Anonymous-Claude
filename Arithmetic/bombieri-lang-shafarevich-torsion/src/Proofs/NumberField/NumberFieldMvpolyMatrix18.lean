import Proofs.NumberField.NumberFieldMatrixDetDefs2
import Proofs.NumberField.NumberFieldMatrixDetDefs
import Proofs.MvPolynomial.MvpolyMatrixComplex6
import Proofs.NumberField.NumberFieldPlacePadicLe

namespace AuxNs4304

open AuxNs2092.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def traceAlgHomProdDef (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure AuxNs4056 (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → aux_sym_6119 (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, AuxNs6166 M Ω (N ^ 2) (form s b)
  aux_sym_8979 : ∀ b a, form 1 b a = aux_sym_296 N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def AuxNs4056.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : AuxNs4056 K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → aux_sym_6119 (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure AuxNs5762 (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (aux_sym_6119 (Fin g) N) (Fin m) L
  factor : ℂ
  aux_sym_5808 : aux_sym_4990 Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, AuxNs6166 (2 * k) Ω (N ^ 2) (form l)
  aux_sym_8965 : ∀ j, AuxNs352 (i.comp (algebraMap K L)) (z j) (form · (j • a))
  aux_sym_5974 : ∀ x b, aux_sym_296 N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def auxDef_12209 (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def listSumDef_3 (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  auxDef_243 g N (1 + ((listDef_27 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end AuxNs4304
