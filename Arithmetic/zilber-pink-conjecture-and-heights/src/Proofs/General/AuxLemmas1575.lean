import Proofs.Prime.PrimeMod17
import Proofs.General.AuxLemmas1456
import Proofs.NumberField.NumberFieldMatrixFinrank53

set_option autoImplicit false
namespace aux_sym_4729
open aux_sym_6671
def X.auxDef_8946 (F : ℕ → ℕ) (S : aux_sym_10109) : Prop := ∀ D U₀ R, aux_sym_5021.AuxNs3660 R D U₀ → AuxNs4961.PrimeStruct S D U₀ (F R)
theorem J.aux_sym_8977 {F : J.Sc} {S : aux_sym_10109} (b : aux_sym_5021.primeDef_121) (g : AuxStruct114 F) (n : AuxNs3439 F S) (a : X.auxDef_3853 F S) (o : X.auxDef_12822 F S) : X.auxDef_8946 F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, aux_sym_10448⟩ := b R D U₀ h
  obtain ⟨-, aux_sym_6762, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.aux_sym_862 s.1)
  exact ⟨⟨aux_sym_6762, E, p, al, r, q⟩, J.aux_decl_53 (J.aux_lem_26632 s (J.aux_le_lem_12 g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.aux_le_lem_12 g R), _, r2, aux_sym_10448,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end aux_sym_4729
