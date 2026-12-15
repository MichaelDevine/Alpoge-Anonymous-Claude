import Proofs.AbelianHeights.CoreArithmeticNs2522ArtinGaloisNs422
import Proofs.CoreArithmetic.CoreArithmeticNs2522WittSubspaceNs712
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.WittSubspace.CoreArithmeticNs2522LogHeightExists

namespace CoreArithmeticNs2522

open CoreArithmeticNs1168.K Matrix MvPolynomial

variable {L κ β : Type} [Field L] [NumberField L] (K : Type) [Field K] [NumberField K] [Algebra K L] {g : ℕ}

noncomputable def matrixProdDef_4 (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[K] L) → β)) : K :=
  Algebra.trace K L (δ v.1 * ∏ s : L ≃ₐ[K] L, s (p (v.2 s)))

structure PolynomialRingsNs1394 (L : Type) [Field L] [Algebra K L] (Ω : Matrix (Fin g) (Fin g) ℂ) (M N : ℕ) where
  form : (L ≃ₐ[K] L) → MatrixLinearNs1568 (Fin g) N → V (Fin g) → ℂ
  isSection : ∀ s b, AbelianHeightsNs520 M Ω (N ^ 2) (form s b)
  core_arithmetic_eq_zero_lem_866 : ∀ b a, form 1 b a = core_arithmetic_nonempty_lem N Ω ((N : ℝ) • a) b

variable {K} in
noncomputable def PolynomialRingsNs1394.trace {Ω : Matrix (Fin g) (Fin g) ℂ} {M N : ℕ} (D : PolynomialRingsNs1394 K L Ω M N)
    (i : L →+* ℂ) (δ : κ → L) (v : κ × ((L ≃ₐ[K] L) → MatrixLinearNs1568 (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[K] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

structure AbelianHeightsNs496 (L : Type) [Field L] [Algebra K L] (g k N m : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  a : V (Fin g)
  i : L →+* ℂ
  form : Fin m → V (Fin g) → ℂ
  z : ℕ → Fin m → K
  matrix : Matrix (MatrixLinearNs1568 (Fin g) N) (Fin m) L
  factor : ℂ
  absDef_314 : MatrixLinearNs1282 Ω
  ne_zero : k ≠ 0
  isSection : ∀ l, AbelianHeightsNs520 (2 * k) Ω (N ^ 2) (form l)
  core_arithmetic_prop_of_matrix_lem_110 : ∀ j, PolynomialRingsRepresentsNs (i.comp (algebraMap K L)) (z j) (form · (j • a))
  mvpoly_poly_eq_lem_1410 : ∀ x b, core_arithmetic_nonempty_lem N Ω ((N : ℝ) • x) b = factor * ∑ l, i (matrix b l) * form l x
  dense : ∀ (Q : MvPolynomial (Fin m) ℂ) n, Q.IsHomogeneous n → (∀ j : ℕ, eval (form · (j • a)) Q = 0) →
    ∀ x, eval (form · x) Q = 0

def polynomialRingsDef_1084 (g k N d : ℕ) : ℕ := (((4 * N ^ 2 * k) ^ (2 * g)).factorial * d * 16).factorial

def polynomialRingsDef_270 (g N d H : ℕ) : ℕ :=
  let B := 3 ^ (H + d)
  IsMvpolyPolyNeZeroPred g N (1 + ((IsWittSubspaceLePred60 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum)

end CoreArithmeticNs2522
