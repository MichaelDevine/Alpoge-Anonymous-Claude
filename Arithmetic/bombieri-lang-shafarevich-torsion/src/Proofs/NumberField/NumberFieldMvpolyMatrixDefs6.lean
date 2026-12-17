import Proofs.NumberField.NumberFieldMvpolyMatrix23
import Proofs.Matrix.MatrixDetComplex2
import Proofs.Matrix.MatrixDetLinearMapDefs
import Proofs.Calculus.ComplexDerivCompactDefs2

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Fintype AuxNs4304 AuxNs2315
open scoped Nat

variable {g M : ℕ}

structure AuxNs5572 (s : AuxNs312 g M) (Ω W : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ) (A : Matrix (Fin g) (Fin g) ℂ) :
    Prop where
  det : A.det ^ 4 = κ ^ 8
  null : matrixComplexDef_138 M Ω = κ • s.null W
  gradient : ∀ e j, matrixComplexMultisetDef_6 {j} M Ω 0 e = κ * s.phase e * ∑ i, matrixComplexMultisetDef_6 {i} M W 0 (s.map e) * A i j
  harmonic : ∀ c P, mvpolyMatrixComplexDef Ω c P = κ ^ 2 * s.phase c.1 * s.phase c.2 *
    mvpolyMatrixComplexDef W (s.map c.1, s.map c.2) (aeval (fun j => ∑ i, X i * C (A i j)) P)

def AuxNs3737 : Prop := ∀ g M, 0 < M → 4 ∣ M → ∀ T : AuxNs393 (Fin g), ∃ (s : AuxNs312 g M)
  (π : Equiv.Perm (auxDef_3815 g M)), (∀ e, (π e).1 = s.map e.1) ∧
    ∀ Ω W κ, AuxNs1421 Ω → AuxNs1421 W → T.AuxNs4634 Ω W κ → ∃ A, AuxNs5572 s Ω W κ A

def AuxNs6372 : Prop := ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : aux_sym_10374 g M × aux_sym_10374 g M),
  AuxNs1421 τ → IsLinearMap ℂ (mvpolyMatrixComplexDef τ c) ∧ ∀ (ι : Type) [DecidableEq ι] (s : Finset ι) (l : ι → Fin g),
    mvpolyMatrixComplexDef τ c (∏ i ∈ s, X (l i)) = ∑ t ∈ s.powerset, Complex.I ^ (s \ t).card *
      (matrixComplexMultisetDef_6 (t.val.map l) M τ 0 c.1 * matrixComplexMultisetDef_6 ((s \ t).val.map l) M τ 0 c.2)

section Vector
variable (M) {δ : Type} (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ)

def complexDef_379 (k : ℕ) : Prop := ∀ T : AuxNs393 (Fin g), ∃ (s : AuxNs312 g M) (π : Equiv.Perm δ) (ζ : δ → ℂ),
  (∀ j, ζ j ^ (4 * M ^ 2) = 1) ∧ ∀ Ω W κ, AuxNs1421 Ω → AuxNs1421 W → T.AuxNs4634 Ω W κ →
    matrixComplexDef_138 M Ω = κ • s.null W ∧ ∀ j, Φ Ω j ^ 4 = κ ^ (4 * k) * (ζ j * Φ W (π j)) ^ 4

structure aux_decl_627 [Fintype δ] (n A : ℕ) : Prop where
  pos : 0 < n
  card_le : card δ ≤ A
  aux_sym_1989 : ∀ j, AuxNs5558 {ξ | AuxNs1421 (aux_decl_145 M ξ)} A fun ξ => n * Φ (aux_decl_145 M ξ) j
  norm_le : ∀ Ω, AuxNs1421 Ω → AuxNs734 (1 / (4 * (g + 1)! : ℕ)) Ω → ∀ j, ‖n * Φ Ω j‖ ≤ A

def aux_decl_998 (r : ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∀ Ω, AuxNs143 Ω → ∃ j, c * Real.exp (-(r * AuxNs4304.matrixComplexSumDef_3 Ω)) ≤ ‖Φ Ω j‖
end Vector

def matrixComplexDef_139 (P : ∀ (g _ _ _ _ : ℕ) (δ : Type) [Fintype δ], (Matrix (Fin g) (Fin g) ℂ → δ → ℂ) → Prop) : Prop :=
  ∀ (g M k n A : ℕ) (δ : Type) [Fintype δ] (Φ : Matrix (Fin g) (Fin g) ℂ → δ → ℂ), aux_sym_5756 g ≤ M → 4 ∣ M → 0 < k →
    complexDef_379 M Φ k → aux_decl_627 M Φ n A → P g M k n A δ Φ

def matrixComplexDef_119 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → auxDef_3815 g M) : ℂ :=
  matrixDetComplexDef_47 M τ (Subtype.val ∘ E)

variable (G : ℕ → ℕ)

def auxDef_2253 : Prop := matrixComplexDef_139 fun g M k n A δ _ Φ => ∃ (S : Type) (_ : Fintype S)
  (X : AuxNs886 (Sym2 (Fin g)) (aux_sym_10374 g M) Unit δ S (4 * k) 0), X.AuxNs302 (G (g + M + A)) ∧
    (∀ χ, AuxNs1392 χ → X.auxDef_2499 χ (Real.pi / (32 * (g + 1)!))) ∧ (∀ r, aux_decl_998 Φ r → X.AuxNs6177 (4 * r)) ∧
    (∀ s ξ, X.fibre s ξ = 1) ∧ X.denominator = 0 ∧ ∃ s, ∀ Ω, AuxNs1421 Ω → ∃ ξ ∈ X.domain,
      X.base s ξ = matrixComplexDef_138 M Ω ∧ X.form s ξ = fun j => (n * Φ Ω j) ^ 4

def numberFieldFinrankRingHomDef_25 : Prop := matrixComplexDef_139 fun g M k _ A δ _ Φ => ∀ τ, AuxNs1421 τ → ∀ (L : Type) [Field L] [NumberField L]
  (i : L →+* ℂ) (y : aux_sym_10374 g M → L), ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : δ → L'),
      i'.comp (algebraMap L L') = i ∧ ringHomComplexDef_4 i' (Φ τ) w ∧
        numberFieldFinrankDef_41 L w ≤ (k + 1) * logHeight y + G (g + M + k + A) * finrank ℚ L

def numberFieldFinrankRingHomDef_50 : Prop := matrixComplexDef_139 fun g M k _ A δ _ Φ => ∀ (e : ℕ) (r : ℝ), aux_decl_998 Φ r →
  4 ^ g * (e + 1) * (4 * r) < Real.pi / (32 * (g + 1)!) → ∀ τ, AuxNs1421 τ → Φ τ ≠ 0 ∧ ∀ (L : Type) [Field L]
    [NumberField L] (i : L →+* ℂ) (y : aux_sym_10374 g M → L) (w : δ → L), ringHomComplexDef_4 i (matrixComplexDef_138 M τ) y →
      ringHomComplexDef_4 i (Φ τ) w →
        (k - 1 / (e + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + M + k + A + e) * finrank ℚ L

def auxDef_641 : Prop := ∀ g M, 0 < M → 4 ∣ M → complexDef_379 M (matrixComplexDef_119 (g := g) M) (g + 2) ∧
  ∀ s D, complexDef_379 M (fun τ => matrixComplexProdDef (g := g) (M := M) (s := s) (D := D) τ) (D * (g + 1) + 2 * s)

def auxDef_4212 : Prop := ∀ g M, 0 < M → aux_decl_627 M (matrixComplexDef_119 (g := g) M) (M ^ g) (G (g + M)) ∧
  ∀ s D, aux_decl_627 M (fun τ => matrixComplexProdDef (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D)) (G (g + M + s + D))

def AuxNs6866 (N : ℕ → ℕ) : Prop := ∀ g M, N g ≤ M → 4 ∣ M → aux_decl_998 (matrixComplexDef_119 (g := g) M) (N g / M ^ 2)

def auxDef_823 (M₁ : ℕ → ℕ → ℕ) (N : ℕ → ℕ) (g n : ℕ) : ℕ :=
  M₁ g n * (4 * (aux_sym_5756 g + 128 * 4 ^ g * (n + 1) * (g + 1)! * N g))

def AuxNs3253 : Prop := ∀ G G', Lift G G' → auxDef_2253 G'
def AuxNs4569 : Prop := ∀ G G', Lift G G' → auxDef_2253 G → numberFieldFinrankRingHomDef_25 G'
def AuxNs5914 : Prop := ∀ G G', Lift G G' → auxDef_2253 G → numberFieldFinrankRingHomDef_50 G'
def AuxNs6288 : Prop := AuxNs3737 → AuxNs6372 → auxDef_641
def AuxNs2944 : Prop := AuxNs6372 → ∀ G G', Lift G G' → auxDef_4212 G'
def AuxNs4219 : Prop := AuxNs3253 → AuxNs4569 → AuxNs5914 → auxDef_641 →
  (∀ G G', Lift G G' → auxDef_4212 G') → ∀ M₁ N, AuxNs1032 M₁ → AuxNs6866 N →
    auxDef_125 (auxDef_823 M₁ N)

end aux_sym_5167.aux_sym_6953.AuxNs6656
