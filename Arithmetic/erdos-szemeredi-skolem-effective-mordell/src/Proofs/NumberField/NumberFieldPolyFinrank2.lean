module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation22
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank6

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs4620

open NumberField Height IsDedekindDomain Real Module Polynomial aux_sym_5167.AuxNs1866

def AuxNs5459 (N r : ℕ) : Prop := 2 ≤ N ∧ r + 1 < N / Nat.gcd N r * (r - 1)

def auxDef_10682 (N s : ℕ) : Prop := if N ∣ s then AuxNs5459 N (s - 1) else AuxNs5459 N s

def polyEvalDef_37 {F : Type} [Field F] (N : ℕ) (f : F[X]) : Set (F × F) := {p | p.2 ^ N = f.eval p.1}

def numberFieldPolyFinrankDef_8 : Prop :=
  ∀ N s d : ℕ, auxDef_10682 N s → ∃ B : ℕ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = s → (polyEvalDef_37 N f).encard ≤ B

section Roots

variable {L : Type} [Field L] {k : ℕ}

def aux_decl_388 (ρ : Fin (k + 1) → L) : Fin (k + 2) → L := Fin.cons 0 ρ

def auxDef_1262 (ρ : Fin (k + 1) → L) : Prop := ρ 0 = 1 ∧ Function.Injective (aux_decl_388 ρ)

def prodDef_77 (ρ : Fin (k + 1) → L) (x : L) : L := ∏ a, (x - aux_decl_388 ρ a)

def finsetProdDef_15 (ρ : Fin (k + 1) → L) (x : L) : L :=
  (∏ a, (x - aux_decl_388 ρ a)⁻¹) *
    ∏ p ∈ Finset.univ.filter (fun p : Fin (k + 2) × Fin (k + 2) => p.1 < p.2),
      ((x - aux_decl_388 ρ p.1)⁻¹ - (x - aux_decl_388 ρ p.2)⁻¹)

variable [NumberField L]

def auxDef_13439 (ρ : Fin (k + 1) → L) (x : L) : ℝ := logHeight fun a => (x - aux_decl_388 ρ a)⁻¹

def sumDef_41 (ρ : Fin (k + 1) → L) : ℝ := ∑ j, logHeight₁ (ρ j)

def auxDef_7956 (ρ : Fin (k + 1) → L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a b, a ≠ b ∧ aux_sym_7900 v (aux_decl_388 ρ a - aux_decl_388 ρ b) ≠ 0}

def auxDef_8720 (ρ : Fin (k + 1) → L) (x : L) : Set (HeightOneSpectrum (𝓞 L)) :=
  {v | ∃ a, aux_sym_7900 v (x - aux_decl_388 ρ a) ≠ 0}

def sumDef_93 (S : Set (HeightOneSpectrum (𝓞 L))) : ℝ := ∑ᶠ v ∈ S, aux_sym_4393 v

end Roots

def finsetDef_298 (N k e B : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ →
    ∀ (c : L) (X : Finset L), (∀ x ∈ X, prodDef_77 ρ x ≠ 0 ∧ ∃ y : L, y ≠ 0 ∧ y ^ N = c * prodDef_77 ρ x) →
      X.card ≤ B

def AuxStruct11 (N k e : ℕ) : Prop := ∃ B : ℕ, finsetDef_298 N k e B

def auxDef_5947 (N k e : ℕ) (κ : ℝ) : Prop :=
  ∃ B : ℕ, ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L = e → ∀ ρ : Fin (k + 1) → L, auxDef_1262 ρ →
    ∀ (x₀ : L) (Y : Finset L), prodDef_77 ρ x₀ ≠ 0 →
      (∀ x ∈ Y, prodDef_77 ρ x ≠ 0 ∧ (∃ z : L, z ^ N * prodDef_77 ρ x₀ = prodDef_77 ρ x) ∧
        logHeight₁ x₀ ≤ logHeight₁ x ∧ log |(discr L : ℝ)| ≤ κ * (logHeight₁ x + sumDef_41 ρ + e)) →
      Y.card ≤ B

end aux_sym_5167.AuxNs4620
