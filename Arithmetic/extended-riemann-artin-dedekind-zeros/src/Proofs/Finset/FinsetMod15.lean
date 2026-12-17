module

public import Proofs.Matrix.MatrixTendstoNhds7

@[expose] public section

open Finset
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset auxDef_9505} {E : Finset ℝ}

abbrev aux_sym_1848 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j n : ℕ) (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) :
    (finsetDef_450 E → Fin n → finsetDef_84 ρ κ I j) → ℚ :=
  aux_decl_365 (Λ := fun _ => κ ⊕ ρ) (fun _ a => a.1) (aux_sym_2084 s I E j) n τ

def finsetDef_121 (s : aux_sym_10109 auxDef_9505 ρ κ) (I : Finset auxDef_9505) (E : Finset ℝ) (j : ℕ) : finsetDef_450 E → κ ⊕ ρ → ℝ
  | .inl false, .inl i => s.β i - integralFinsetDef_2 (s.x i) I j
  | _, _ => 0

abbrev auxDef_4518 (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (i : κ) : ℕ := τ (.inl false) (.inl i)
abbrev auxDef_1875 (τ : finsetDef_450 E → κ ⊕ ρ → ℕ) (r : ρ) : ℕ := τ (.inl true) (.inr r)

end aux_sym_4249.AuxNs65
