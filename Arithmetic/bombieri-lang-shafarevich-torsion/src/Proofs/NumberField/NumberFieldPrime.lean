import Proofs.Scheme.SchemeRingHomSubgroupDefs
import Proofs.Computability.PrimeComputableFinset
import Proofs.Scheme.SchemeIdealLocalRing2

namespace AuxNs1944

open NumberField
section
variable {F : AuxStruct297} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem aux_lem_33256 {m m' : ℕ} {g : RingAut aux_sym_4014} (h : ringHomPrimeDef_5 m' g) (hm : m ≤ m') :
    ringHomPrimeDef_5 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end AuxNs1944
