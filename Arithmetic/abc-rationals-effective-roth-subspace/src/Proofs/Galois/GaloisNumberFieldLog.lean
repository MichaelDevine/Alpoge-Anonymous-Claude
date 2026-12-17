import Proofs.WittVector.WittGaloisNumberField3

noncomputable section

namespace aux_sym_4781.AuxNs2868

open NumberField

def galoisNumberFieldDef_3 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ)
    (y : L), aux_sym_8528.auxDef_100 w q → (∀ h, aux_sym_8528.auxDef_1375 w h → h y = y) →
    ∃ n : ℤ, aux_sym_8528.aux_sym_4704 w q y = n

def numberFieldDef_186 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ) (v : ℤ) (y y' : L),
    aux_sym_8528.auxDef_100 w q → v ≠ 0 → y * y' = 1 →
    IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') →
    |aux_sym_8528.aux_sym_4704 w q y| ≤ padicValInt q v

def numberFieldDef_68 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : aux_sym_8528.numberFieldDef_206 L) (q : ℕ),
    aux_sym_8528.auxDef_100 w q →
    (∀ a : ℚ, a ≠ 0 → aux_sym_8528.aux_sym_4704 w q (a : L) = padicValRat q a) ∧
    (∀ y y' : L, y ≠ 0 → y' ≠ 0 →
      aux_sym_8528.aux_sym_4704 w q (y * y') =
        aux_sym_8528.aux_sym_4704 w q y + aux_sym_8528.aux_sym_4704 w q y') ∧
    ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ aux_sym_8528.aux_sym_4704 w q y) ∧
      (w.valuation L y = 1 ↔ aux_sym_8528.aux_sym_4704 w q y = 0)

def auxDef_1042 : Prop :=
  ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
    ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def logFinsetSumDef_18 : Prop :=
  ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (aux_sym_5119 : Nat.Primes → ℕ), v ≠ 0 →
    (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → aux_sym_5119 q ≤ 2 * padicValInt q v) →
    ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
      ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = aux_sym_5167.aux_sym_17 v ∧
      (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * aux_sym_5167.aux_sym_17 v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = aux_sym_5119 q

def logFinsetSumDef_12 : Prop :=
  ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
    (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
    ∑ q ∈ Ps, Real.log (q : ℕ) ≤ aux_sym_5167.aux_sym_17 v / A + aux_sym_5167.aux_sym_17 E + δ ^ 2

end aux_sym_4781.AuxNs2868
