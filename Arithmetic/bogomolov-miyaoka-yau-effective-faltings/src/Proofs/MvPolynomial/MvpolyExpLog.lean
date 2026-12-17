module
public import Proofs.Derivation.DerivationMvpolyPoly27

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1303.AuxNs47
open MvPolynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs6472 (aux_sym_270 mvpolyCoeffSumDef_18)
open aux_sym_5167.V.AuxNs1934.AuxNs47 (subst AuxNs5252)
open Fintype (card)

def aux_sym_217 (a A L : ℕ) : ℕ → ℕ
  | 0 => L
  | i + 1 => A * (aux_sym_217 a A L i + aux_sym_4185 a 1) + 2

def auxDef_10465 (a A L m n : ℕ) : ℕ → ℕ
  | 0 => m + 1
  | k + 1 => 2 * (auxDef_10465 a A L m n k + 2) ^ size (A * (aux_sym_217 a A L (n - k) + aux_sym_4185 a 1))

def aux_sym_177 (a A L m n i : ℕ) : ℕ := auxDef_10465 a A L m n (n - i)

def mvpolyAevalDef_65 (N m : ℕ) (J : ℝ) {ι : Type} (y : ι → ℚ) : Prop :=
  ∀ H : MvPolynomial ι ℤ, H ≠ 0 → aux_sym_5167.AuxNs296 N m J H → aeval y H ≠ 0

def System (X L : ℕ) {σ τ : Type} [Fintype τ] (p : σ → ℚ) (ω : τ → ℚ) (U : Finset τ) : Prop :=
  ∃ ρ : τ → MvPolynomial (σ ⊕ τ) ℤ, (∀ i, aux_sym_270 X (size L) (ρ i)) ∧ mvpolyFinsetAevalDef_14 U (fun i => subst p (ρ i)) ω

def AuxNs1195 : Prop := ∀ (σ υ : Type) (p : σ → ℚ) (H : MvPolynomial (σ ⊕ υ) ℤ), H ≠ 0 → subst p H = 0 →
  ∃ H' : MvPolynomial σ ℤ, H' ≠ 0 ∧ H'.totalDegree ≤ H.totalDegree ∧ (∀ b, ∃ e, H'.coeff b = H.coeff e) ∧
    aeval p H' = 0

def mvpolyFinsetAevalDef : Prop := ∀ (σ τ : Type) [Fintype τ] [DecidableEq τ] (p : σ → ℚ) (U : Finset τ)
  (ρ : τ → MvPolynomial (σ ⊕ τ) ℤ) (ω : τ → ℚ) (H : MvPolynomial (σ ⊕ U) ℤ),
  mvpolyFinsetAevalDef_14 U (fun i => subst p (ρ i)) ω → subst p H ≠ 0 → aeval (Sum.elim p (ω ∘ Subtype.val)) H = 0 →
    ∃ j ∈ U, ∃ H' : MvPolynomial (σ ⊕ τ) ℤ, H'.totalDegree ≤ H.totalDegree ∧
      mvpolyCoeffSumDef_18 H' ≤ H.totalDegree ^ H.totalDegree * mvpolyCoeffSumDef_18 H ∧
      mvpolyFinsetAevalDef_14 (U.erase j) (fun i => subst p (Function.update ρ j H' i)) ω

def AuxNs5095 : Prop := ∀ (ι : Type) [Fintype ι] (a ℓ m X : ℕ) (J : ℝ) (H : MvPolynomial ι ℤ), card ι ≤ a → a ≤ ℓ →
  0 < m → 2 ≤ X → aux_sym_5167.AuxNs296 (size ℓ) m J H →
    size ℓ ^ size ℓ * mvpolyCoeffSumDef_18 H ≤ max X ⌈Real.exp (J / m)⌉₊ ^ size (ℓ + 2)

def AuxNs57 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L ℓ m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ) (U : Finset τ), s + card τ ≤ a → a ≤ ℓ → L ≤ ℓ + 2 → 0 < m → 2 ≤ X → System X L p ω U →
  ¬ mvpolyAevalDef_65 (size ℓ) m J (Sum.elim p (ω ∘ Subtype.val : U → ℚ)) →
    ¬ mvpolyAevalDef_65 (size ℓ) m J p ∨ ∃ j ∈ U, System (max X ⌈Real.exp (J / m)⌉₊) (ℓ + 2) p ω (U.erase j)

def AuxNs4506 : Prop := ∀ a A L i : ℕ, aux_sym_4185 a 3 ≤ A → 0 < L →
  L ≤ aux_sym_217 a A L i ∧ aux_sym_217 a A L i ≤ aux_sym_217 a A L (i + 1) ∧ aux_sym_217 a A L i + aux_sym_4185 a 1 ≤ A ^ (2 * i + 1) * L

def AuxNs5958 : Prop := ∀ a A L n : ℕ, aux_sym_4185 a 3 ≤ A → 0 < L → n ≤ a →
  A * (aux_sym_217 a A L n + aux_sym_4185 a 1) + n + 1 ≤ A ^ (2 * n + 2) * L

def auxDef_12939 : Prop := ∀ (a A L m n X : ℕ) (J : ℝ), aux_sym_4185 a 3 ≤ A → 0 < L → 2 ≤ X → n ≤ a →
  ((m + 2) ^ size (A ^ (2 * n + 2) * L) : ℕ) * Real.log X ≤ J → ∀ i ≤ n,
    0 < aux_sym_177 a A L m n i ∧ m ≤ aux_sym_177 a A L m n i ∧
    4 * ((aux_sym_177 a A L m n i + 2) ^ size (A * (aux_sym_217 a A L i + aux_sym_4185 a 1)) : ℕ) * Real.log X ≤ J ∧
    (i < n → aux_sym_177 a A L m n i = 2 * (aux_sym_177 a A L m n (i + 1) + 2) ^ size (A * (aux_sym_217 a A L (i + 1) + aux_sym_4185 a 1)))

def aux_sym_5257 : Prop := ∀ (s : ℕ) (τ : Type) [Fintype τ] [DecidableEq τ] (a X L A m : ℕ) (J : ℝ) (p : Fin s → ℚ)
  (ω : τ → ℚ), s + card τ ≤ a → aux_sym_4185 a 3 ≤ A → a ≤ L → 0 < L → 2 ≤ X →
  ((m + 2) ^ size (A ^ (2 * card τ + 2) * L) : ℕ) * Real.log X ≤ J →
  mvpolyAevalDef_65 (size (A ^ (2 * card τ + 2) * L)) m J p →
    ∃ (U : Finset τ) (X' L' m' : ℕ), X ≤ X' ∧ L ≤ L' ∧ L' + aux_sym_4185 a 1 ≤ A ^ (2 * card τ + 1) * L ∧
      System X' L' p ω U ∧ ((m' + 2) ^ size (A * (L' + aux_sym_4185 a 1)) : ℕ) * Real.log X' ≤ J ∧
      mvpolyAevalDef_65 (size (A * (L' + aux_sym_4185 a 1))) m' J (Sum.elim p (ω ∘ Subtype.val : U → ℚ))

def aux_sym_214 : Prop := derivationMvpolyLogDef → mvpolyAlgHomFinsetDef_7 → aux_sym_5257 → auxDef_78

def AuxNs6502 : Prop := AuxNs5252 → mvpolyFinsetAevalDef
def AuxNs6565 : Prop := AuxNs1195 → mvpolyFinsetAevalDef → AuxNs5095 → AuxNs57
def AuxNs5227 : Prop := AuxNs4506 → AuxNs5958 → auxDef_12939
def AuxNs2215 : Prop := AuxNs57 → AuxNs4506 → auxDef_12939 → aux_sym_5257

end aux_sym_5167.V.AuxNs1303.AuxNs47
