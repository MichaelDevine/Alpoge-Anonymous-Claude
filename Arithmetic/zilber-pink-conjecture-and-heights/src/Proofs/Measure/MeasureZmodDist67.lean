module
public import Proofs.Measure.MeasurableMeasureZmod55

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def aux_sym_406 (τ h : ℝ) : ℝ := Real.sqrt (3 * τ ^ ((3 : ℝ) / 4) + τ * h)

def aux_sym_358 (S : ℝ) : ℝ := S⁻¹ ^ 20

def AuxNs6363 (ω : AuxNs26) (S G : ℝ) : Prop :=
  100 ≤ S ∧ S ^ 50 ≤ G ∧ Real.log G ≤ S ∧ G ^ 1000 ≤ ω.Λ

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def AuxNs1163 {m : ℕ} [NeZero m] (τ : ℝ) (E : σ → aux_sym_1797 → ZMod m) (V : σ → aux_sym_1797 → ℤ) : Prop :=
  AuxNs2909 (fun o α => E α o) ∧ ∀ α, aux_sym_297 (fun o => E α o ≠ aux_sym_4713 m (V α) o) ≤ τ

def AuxNs5212 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, AuxNs5949 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V

def AuxNs2627 (ω : AuxNs26) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

namespace AuxNs1686
variable (w : AuxNs1686)

def aux_decl_413 (P : Nat.Primes) (n : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) :
    (w.A.res P).M.F :=
  aux_sym_4518 Finset.univ fun α => w.aux_decl_194 P n (a α) (E α)

def AuxNs524 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) (R B e : ℝ) : Prop :=
  ∃ (y : w.A.M.F) (f : Nat.Primes → ℝ), IsRat w.d y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), AuxNs1163 (aux_sym_358 S) E V →
        dist (w.A.auxDef_6224 P y) (w.aux_decl_413 P n (a P) E) ≤ f P

def AuxNs3528 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → ℤ) (B e : ℝ) : Prop :=
  w.AuxNs524 ω S n a V (S ^ 3) B e

def AuxNs346 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) :
    Prop :=
  ∀ X : (α : σ) → aux_sym_1797 → ZMod (q α), AuxNs2909 (fun o α => X α o) → w.AuxNs3528 ω S n a (fun α => aux_sym_1850 (X α)) B e

end AuxNs1686
end Family

end aux_sym_9833
