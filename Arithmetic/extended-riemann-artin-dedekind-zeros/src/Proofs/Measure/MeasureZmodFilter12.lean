module

public import Proofs.Measure.MeasureZmodFilter4
public import Proofs.Measure.MeasureZmodFilter25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureZmodNs111

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

def nnrealDef_48 (ρ₀ : ℝ≥0) (g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0) (φ : Φ) : aux_decl_584 r :=
  fun i => (((r - (i : ℕ) : ℕ) : ℝ≥0) + ρ₀) • g (φ, i)

def zmodNnrealDef_6 {sc : AuxStruct286} (ρ₀ : ℝ≥0) {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q α) (g α)) :
    AuxStruct302 w (∀ α, ZMod (Q α)) :=
  AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) (J α).toAuxStruct96.toAuxStruct302

def zmodFinsetDef_11 (P : Nat.Primes) (n : ℕ) (a : Φ → aux_decl_584 r) (E : aux_sym_1797 → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n))
    (v : AuxNs269) : (w.core P).W'.M.F :=
  if h : 7 ≤ (P : ℕ) then aux_sym_4518 Finset.univ fun φ => zmodDef_159 (w.sys P h) n (a φ) (fun o l => E o (φ, l)) v
  else 0

def zmodNnrealFinsetDef_23 (P : Nat.Primes) (ρ₀ : ℝ≥0) (A : aux_sym_1797 → ∀ α : Φ × Fin (r + 1), ZMod (Q α)) :
    (w.core P).W'.M.F :=
  aux_sym_4518 (Finset.range r) (fun i => aux_sym_9505 (w.core P).W' fun o => zmodDef_88 i (A o)) ⊞₂
    ρ₀ • aux_sym_9505 (w.core P).W' A

end aux_sym_10207.aux_sym_86.MeasureZmodNs111
