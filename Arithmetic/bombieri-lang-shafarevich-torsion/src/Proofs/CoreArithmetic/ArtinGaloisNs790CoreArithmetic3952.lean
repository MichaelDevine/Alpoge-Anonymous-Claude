import Proofs.SchemesCurves.ArtinGaloisNs790SchemesCurvesNs602
import Proofs.LinearRecurrence.LinearRecurrenceNatNs8NatId
import Proofs.SchemesCurves.SchemesCurvesNs456CoreArithmetic62

namespace ArtinGaloisNs790

open NumberField
section
variable {F : AlgClosureLoc10} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem core_arithmetic_prop_lem_3952 {m m' : ℕ} {g : RingAut AlgebraicNumbers} (h : IsPrimeExistsPred200 m' g) (hm : m ≤ m') :
    IsPrimeExistsPred200 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end ArtinGaloisNs790
