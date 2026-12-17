import Proofs.Scheme.SchemeMvpolyIdealEq
import Proofs.Scheme.SchemeMvpolyRingHomEq
import Proofs.Scheme.SchemeMvpolyRingHomExists
import Proofs.Scheme.SchemeMvpolySubmodule2
import Proofs.Scheme.SchemeMvpolyIdeal

namespace AuxNs4304

open SchemeGaloisNs NumberField CategoryTheory

theorem aux_lem_27156 : numberFieldDef_120 := by
  intro K _ A w ι _ c π hπ law
  have : Finite (IsLocalRing.ResidueField (aux_sym_5398 w)) := by
    rw [aux_sym_5398, ← w.valuationSubringAtPrime_eq_valuationSubring]
    exact .of_equiv _ (IsLocalization.AtPrime.equivQuotMaximalIdeal w.asIdeal (w.valuationSubringAtPrime K)).toEquiv
  obtain ⟨G, j, h⟩ := aux_exists_lem_424 c (aux_sym_5398 w)
  obtain ⟨d, hd⟩ := h.aux_exists_lem_431 law
  obtain ⟨_, k⟩ := h.aux_exists_lem_555 hd
  exact ⟨Grp.mk G, h.proper, h.aux_lem_163 (h.local_ring_lem hπ law), k⟩

end AuxNs4304
