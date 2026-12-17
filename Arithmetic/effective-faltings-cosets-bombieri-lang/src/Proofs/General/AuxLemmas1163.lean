import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.AuxLemmas627
import Proofs.General.ExpLe

namespace aux_sym_5167.AuxStruct14

theorem aux_lem_27289 : cardDef_107 E.AuxStruct286.auxDef_4038 :=
  fun _ _ hT hτ hι hn => E.AuxStruct286.of_card_lem_26 E.AuxStruct286.aux_sym_7389 hT hτ hι hn

section
variable (hL : auxDef_789) (hH : auxDef_3064) (hF : auxDef_6727) (hT : AuxNs6786)
include hL hH hF

theorem aux_lem_19994 : cardDef_135 AuxStruct12 auxDef_10945 := hH _ (hL _ aux_lem_27289)

theorem aux_lem_5067 (d t : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_9218 d t) :=
  hF _ (aux_lem_19994 hL hH hF) d t

include hT

theorem aux_lt_lem_192 (d t : ℕ) : aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_9218 d t) ∧
    auxDef_9218 d t < aux_sym_4157.aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2)) :=
  ⟨aux_lem_5067 hL hH hF d t, (hT d t).trans_le (E.AuxNs6786.aux_lem_28060 3 (Nat.sub_le _ _))⟩

theorem aux_lem_19999 (hN : auxDef_2375) (n : ℕ) :
    aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 4 (2 * 10 ^ 5 * (n + 2)) : ℕ) := by
  have e : 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1 = 2 * 10 ^ 5 * (n + 2) := by
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (by positivity))]
    ring
  have h := hN n _ _ (hT 1 n) (aux_lem_5067 hL hH hF 1 n)
  rwa [e] at h

end

end aux_sym_5167.AuxStruct14
