module

public import Proofs.Finset.ExpLogNnreal10
public import Proofs.Measure.MeasureGaloisNumberField207
public import Proofs.Measure.MeasureGaloisNumberField243
public import Proofs.General.Nnreal42
public import Proofs.Metric.ZmodPrimeDist25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section AuxNs1686

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_9833.Field.AuxNs305.AuxNs1686 L)

def auxDef_9001 {σ : Type} {q : σ → ℕ} (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) :
    σ × (L ≃ₐ[ℚ] L) → aux_sym_1797 → 𝓞 L :=
  fun i o => i.2 • w.algHomDef_175 1 (X i.1) o

open Classical in
def AuxNs6885 (ω : AuxNs26) (S : ℝ) (n : ℕ) {σ : Type} [Fintype σ]
    (a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (q : σ → ℕ) [∀ α, NeZero (q α)] (B e : ℝ) : Prop :=
  ∀ X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α), AuxNs2909 (fun o α => X α o) → w.AuxNs3528 ω S n a (auxDef_9001 w X) B e

def AuxNs5183 (ω : AuxNs26) (y : w.W.M.F) (x : ∀ P : Nat.Primes, (w.A.res P).M.F) (e δ : ℝ) : Prop :=
  ∃ g : Nat.Primes → ℝ, (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e ∧
    ω.AuxNs6603 δ fun P => dist (w.aux_sym_27 P y) (x P) ≤ g P + δ

end AuxNs1686

section Data

variable {N n M : ℕ} (f : Fin N → ℤ → ℕ) (h η : ℝ)

def aux_sym_9270 (β : Fin N × Fin n × Fin M) : ℕ → ℝ → ℝ≥0 :=
  aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f β.1 k - β.2.1) h η

def nnrealSumDef_2 (t : Fin N) : ℕ → ℝ → ℝ≥0 :=
  ∑ k' : Fin n, aux_sym_2427.aux_sym_3831 (aux_sym_2427.aux_decl_583 fun k => f t k - k') h η

def aux_sym_3673 (r : ℕ) (β : Fin N × Fin n × Fin M) : AuxNs829.aux_decl_584 r :=
  nnrealDef_146 r (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := n) f h η β.1)

def auxDef_8707 (r : ℕ) (ℏ : ℝ) (β : Fin N × Fin n × Fin M) : AuxNs829.aux_decl_584 r :=
  nnrealDef_140 r ℏ (aux_sym_9270 f h η β) (nnrealSumDef_2 (n := n) f h η β.1)

end Data

end aux_sym_10207.AuxNs214
