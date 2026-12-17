module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs12
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

namespace AuxNs1686
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : AuxNs1686 L)

def AuxNs6363 (ω : AuxNs26) (S G : ℝ) : Prop := aux_sym_9833.AuxNs6363 ω S G ∧ w.AuxStruct101 ω ∧ w.aux_sym_9065 ^ 10 ≤ S

section Family
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def AuxNs2627 (ω : AuxNs26) (S : ℝ) (n : ℕ) (q : σ → ℕ) : Prop :=
  ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ S ∧ ∀ P ∈ ω.S, 4 * (P : ℝ) ^ n * S ^ 20 ≤ q α

def AuxNs1163 (P : Nat.Primes) (n : ℕ) (τ : ℝ) (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (V : σ → aux_sym_1797 → 𝓞 L) : Prop :=
  AuxNs2909 (fun o α => E α o) ∧ ∀ α, aux_sym_297 (fun o => E α o ≠ w.aux_sym_3555 P n (V α o)) ≤ τ

def AuxNs5212 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → 𝓞 L) : Prop :=
  (∀ α, Loc (V α)) ∧ (Fintype.card σ : ℝ) ≤ S ∧
    ∀ P ∈ ω.S, (∀ α, AuxNs5949 n (a P α)) ∧ (∀ α m μ, (a P α m μ : ℝ) ≤ S) ∧ (n : ℝ) * Real.log P ≤ S ∧
      ∃ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V

def AuxNs524 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → 𝓞 L)
    (R B e : ℝ) : Prop :=
  ∃ (y : w.W.M.F) (f : Nat.Primes → ℝ), w.IsRat y R B ∧ (∀ P, 0 ≤ f P) ∧
    ∑ P ∈ ω.S, ω.w P * f P ≤ e ∧
      ∀ P ∈ ω.S, ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n), w.AuxNs1163 P n (aux_sym_358 S) E V →
        dist (w.aux_sym_27 P y) (w.aux_sym_345.aux_decl_413 P n (a P) E) ≤ f P

def AuxNs3528 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (V : σ → aux_sym_1797 → 𝓞 L) (B e : ℝ) :
    Prop :=
  w.AuxNs524 ω S n a V (S ^ 3) B e

def AuxNs346 (ω : AuxNs26) (S : ℝ) (n : ℕ) (a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) (q : σ → ℕ)
    [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : (α : σ) → aux_sym_1797 → aux_sym_8728 w.D (q α), AuxNs2909 (fun o α => X α o) →
    w.AuxNs3528 ω S n a (fun α o => aux_sym_1850 (w.aux_decl_33 β) (X α o)) B e

end Family

end AuxNs1686

end aux_sym_9833.Field.AuxNs305
