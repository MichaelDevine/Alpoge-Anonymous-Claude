module
public import Proofs.IntermediateField.IntermediateFieldDerivationKaehlerDefs5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly65
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly9
public import Proofs.IntermediateField.IntermediateFieldKaehlerPoly6
public import Proofs.Derivation.DerivationLocalizationAlgHom

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open Polynomial IntermediateField aux_sym_5167.V
open AuxNs3019.AuxNs6255 (AuxNs699 auxDef_682 aux_decl_512 AuxNs143 AuxNs19 auxDef_5886 kaehlerSubmoduleLinIndepDef_2 AuxNs6020 AuxNs1765
  auxDef_11249 aux_decl_755)

def auxDef_8481 : Prop := AuxNs357 → AuxNs6158 → AuxNs6890 → AuxNs2665 → aux_sym_431 →
  AuxNs3074 → AuxNs5270 → AuxNs5365 → AuxNs3721 →
  AuxNs3019.AuxNs6255.AuxNs6020

def auxDef_6693 : Prop := kaehlerPolyTraceDef → AuxNs3019.AuxNs6255.AuxNs1765

def AuxNs5634 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K],
  AuxNs699 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → AuxNs19 k t s → AuxNs19 k t (t * s) →
    Module.finrank k⟮t⟯ K + 1 ≤ 2 * AuxNs3019.AuxNs6255.aux_sym_2928 k K

def AuxNs4745 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → ∀ (k K : Type) [Field k] [CharZero k] [Field K]
  [Algebra k K], AuxNs699 k K → ∀ t s : K, Transcendental k t → s ≠ 0 → AuxNs19 k t s → AuxNs19 k t (t * s) →
    ∀ σ : Fin (AuxNs3019.AuxNs6255.aux_sym_2928 k K) → K, LinearIndependent k σ → (∀ a, AuxNs19 k t (σ a)) →
      adjoin k (insert t (Set.range σ)) = ⊤

def AuxNs6809 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (t : K) (g : ℕ)
  (σ : Fin g → K), Transcendental k t → FiniteDimensional k⟮t⟯ K → adjoin k (insert t (Set.range σ)) = ⊤ →
    ∃ e : ℕ, e ≤ g * Module.finrank k⟮t⟯ K ^ 2 ∧ k⟮t, ∑ a : Fin g, σ a * (e : K) ^ a.val⟯ = ⊤

def AuxNs3900 : Prop := auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → ∀ g m : ℕ, ∃ n : ℕ, ∀ (k K : Type) [Field k] [CharZero k]
  [Field K] [Algebra k K], AuxNs699 k K → AuxNs3019.AuxNs6255.aux_sym_2928 k K = g → ∀ t y : K, Transcendental k t →
    Module.finrank k⟮t⟯ K = m → AuxNs19 k t y → k⟮t, y⟯ = ⊤ →
      ∃ G : k[X][X], AuxNs3019.AuxNs6255.AuxNs6188 G t y ∧ auxDef_682 G n ∧ G.IsPrimitive

def auxDef_9516 : Prop := AuxNs5634 → AuxNs4745 → AuxNs6809 → AuxNs3900 →
  AuxNs3019.AuxNs6255.auxDef_11249

def auxDef_9861 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (w : Ω[K⁄k]),
  w ∈ aux_decl_512 k K ↔ auxDef_7682 k K w

def auxDef_3509 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K], AuxNs699 k K →
  2 ≤ AuxNs3019.AuxNs6255.aux_sym_2928 k K → ∃ t s : K, Transcendental k t ∧ s ≠ 0 ∧ AuxNs19 k t s ∧ AuxNs19 k t (t * s)

def auxDef_8855 : Prop := auxDef_9785 → AuxNs2665 → AuxNs3721 → auxDef_9861 → auxDef_3509

def auxDef_2577 : Prop := auxDef_3509 → auxDef_5886 → kaehlerSubmoduleLinIndepDef_2 → (∃ n, aux_decl_755 n) → AuxNs5932

def AuxNs1432 : Prop := AuxNs6409 → AuxNs6608 → AuxNs6546 → AuxNs3019.AuxNs6255.derivationLinIndepAlgHomDef


end aux_sym_5167.aux_sym_9420
