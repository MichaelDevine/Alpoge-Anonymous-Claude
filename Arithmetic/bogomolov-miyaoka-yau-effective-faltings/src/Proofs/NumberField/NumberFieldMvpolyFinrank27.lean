module
public import Proofs.NumberField.NumberFieldPlaceMvpoly

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
open AuxNs2565 NumberField Height MvPolynomial Module aux_sym_5167.V.AuxNs417
open Fintype (card)

def numberFieldFinrankDef_52 (S : System) (lead : S.B → S.σ) (d : ℕ) (ε : ℝ) (e : ℕ) (C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    S.AuxNs327 x v → S.auxDef_3065 lead x → S.aux_sym_6190 e x ∨ logHeight (S.aux_decl_650 v) ≤ aux_sym_5167.V.AuxNs3104.rhs S ε C x

def cardDef_129 (G : ℕ → ℕ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (n d : ℕ), S.auxDef_12805 lead → card (S.σ ⊕ S.ν) ≤ n → (∀ i, aux_sym_270 S.β n (S.ρ i)) →
    numberFieldFinrankDef_52 S lead d (1 / (n + 1)) (G (n + d)) (G (n + d))

def auxDef_14019 (G : ℕ → ℕ) : ℕ → ℕ := G^[99 ^ 3]

def auxDef_12056 (G : ℕ → ℕ) (d n : ℕ) : ℕ := auxDef_14019 G (n + d)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs3104
