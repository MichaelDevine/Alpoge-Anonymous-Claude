module
public import Proofs.Galois.GaloisNumberFieldAlgHom44

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs6046.AuxNs4789
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
  {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

def aux_sym_204 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => a) (fun j => k + 1 + j)

abbrev auxDef_7395 (k : ℕ) : Type := (a : {i : Fin G.n // (i : ℕ) < k}) → aux_sym_8728 D (G.aux_sym_10933 a.1)

abbrev auxDef_12692 (k : ℕ) : Type :=
  ((a : {i : Fin G.n // k < (i : ℕ)}) → aux_sym_8728 D (G.aux_sym_10933 a.1)) × aux_sym_8728 D G.B₀ × aux_sym_8728 D G.aux_sym_447

def low (k : ℕ) (ω : aux_sym_1797) : auxDef_7395 G k := fun a => G.X a.1 ω

def high (k : ℕ) (ω : aux_sym_1797) : auxDef_12692 G k := (fun a => G.X a.1 ω, G.Z ω, G.R ω)

def auxDef_6721 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ := Sum.elim (fun a => G.aux_sym_10933 a) (fun j => G.M (k + 1 + j))

instance h_step_28205 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (auxDef_6721 G k γ) := by
  rcases γ with a | j
  · exact G.h_step_26104 _
  · exact G.h_step_55024 _

def auxDef_832 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : aux_sym_1797 → aux_sym_8728 D (auxDef_6721 G k γ) :=
  fun ω => zmodDef_268 b (auxDef_6721 G k γ) (G.auxDef_4538 k (aux_sym_204 G k γ) ω)

def auxDef_11316 (k : ℕ) : Fin k ⊕ Fin (G.n - k) → ℕ :=
  Sum.elim (fun a => G.aux_sym_10933 a) (fun j => if k + 1 + (j : ℕ) < G.n then G.aux_sym_10933 (k + 1 + j) else G.aux_sym_447)

instance h_step_36689 (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : NeZero (auxDef_11316 G k γ) := by
  rcases γ with a | j
  · exact G.h_step_26104 _
  · simp only [auxDef_11316, Sum.elim_inr]
    split_ifs
    · exact G.h_step_26104 _
    · exact G.h_step_44674

def auxDef_13575 (c₀ : ℤ) (k : ℕ) (γ : Fin k ⊕ Fin (G.n - k)) : aux_sym_1797 → aux_sym_8728 D (auxDef_11316 G k γ) :=
  fun ω => zmodDef_268 b (auxDef_11316 G k γ) (G.auxDef_2327 c₀ k (aux_sym_204 G k γ) ω)

end aux_sym_9833.Field.AuxNs6046.AuxNs4789
