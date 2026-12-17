import Proofs.Measure.MeasurableMeasureIntegral9
import Proofs.MvPolynomial.MvpolyIdealRingHomNeZero

set_option autoImplicit false
namespace AuxNs891.AuxNs4234

theorem aux_sym_3032 : AuxNs891.MeasurableMeasureNs61.mvpolyIdealRingHomDef_40 := fun _ k _ _ _ _ _ m J => by
  obtain ⟨G, f, h⟩ := mvpoly_ring_hom_ne_zero_of_ideal_lem (k := k) m J ⊥
  exact ⟨f.toFinset, fun φ p q z => (h φ bot_le p q z).imp fun _ a => ⟨f.mem_toFinset.2 a.1, a.2⟩⟩

end AuxNs891.AuxNs4234
