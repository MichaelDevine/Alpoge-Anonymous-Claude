import Proofs.MvPolynomial.MvpolyPolyPowerSeriesDefs3
import Proofs.IntermediateField.IntermediateFieldPadicPolyEq

set_option autoImplicit false
namespace aux_sym_6671.AuxNs3605.aux_sym_1455
open aux_sym_6671.aux_sym_6091

theorem aux_sym_3635 : auxDef_11659 := fun _ ν K b r hp aux_sym_2268 lt hK iso hb r1 => AuxNs3154.aux_sym_3635 ν K b r hp aux_sym_2268 lt hK iso hb r1
theorem aux_sym_9905 {p : ℕ} [Fact p.Prime] (u : AuxNs2111.aux_sym_10408 p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem aux_sym_7594 : AuxNs6879 := fun p _ u => by
  obtain ⟨g1, g2, aux_sym_8244⟩ := AuxNs3154.aux_sym_7594 u.v.ν u.K u.W u.v.aux_sym_2268 (aux_sym_9905 u) u.hW u.aux_sym_7045
    (fun a ha h => (u.aux_sym_4978.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : AuxNs2111.aux_sym_5908, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, aux_sym_8244⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end aux_sym_6671.AuxNs3605.aux_sym_1455
