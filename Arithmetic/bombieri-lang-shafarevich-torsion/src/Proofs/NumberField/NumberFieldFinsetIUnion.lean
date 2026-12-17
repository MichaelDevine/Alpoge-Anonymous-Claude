import Proofs.Scheme.SchemeNumberFieldRingHomEq
import Proofs.NumberField.NumberFieldCard

namespace AuxNs372.aux_sym_2639

open NumberField AuxNs1944
variable {K : AuxStruct297}

theorem aux_lem_4415 (h : auxDef_264) (X : AuxNs4256 K) {n : ℕ} (hn : n ≠ 0) :
    Finite (nsmulAddMonoidHom (α := AuxStruct92 X) n).ker :=
  Nat.finite_of_card_ne_zero (by rw [(h K X n hn).2]; positivity)

theorem finset_eq_lem_165 {X : AuxNs4256 K} {s : Set (AuxStruct92 X)} (hs : s.Finite) :
    ∃ S : Finset aux_sym_4014, ∀ g : AuxNs181 K, (∀ z ∈ S, g.1 z = z) → ∀ P ∈ s, g • P = P := by
  classical
  choose S hS using fun P : AuxStruct92 X => aux_lem_8912 P
  exact ⟨hs.toFinset.biUnion S, fun g hg P hP => hS P g fun z hz =>
    hg z (Finset.mem_biUnion.2 ⟨P, hs.mem_toFinset.2 hP, hz⟩)⟩

variable [NumberField K]
end AuxNs372.aux_sym_2639
