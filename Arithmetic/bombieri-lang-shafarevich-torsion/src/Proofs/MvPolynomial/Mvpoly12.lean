import Proofs.NumberField.NumberFieldFinrankLog12

namespace aux_sym_5167.AuxNs1036
open aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037

namespace AuxNs5004

theorem aux_sym_6714 {τ : Type} {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial τ ℤ}
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

end AuxNs5004

theorem aux_lem_2363 : AuxNs5004 := by
  intro σ r 𝓛 g g' hg h
  exact ⟨h.1.trans hg, fun i => AuxNs5004.aux_sym_6714 hg (h.2.1 i),
    fun i => AuxNs5004.aux_sym_6714 hg (h.2.2 i)⟩

end aux_sym_5167.AuxNs1036
