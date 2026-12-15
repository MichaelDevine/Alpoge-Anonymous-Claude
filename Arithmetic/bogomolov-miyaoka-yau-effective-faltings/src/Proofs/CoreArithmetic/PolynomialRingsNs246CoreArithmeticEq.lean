module
public import Proofs.PolynomialRings.PolynomialRingsNs246PolynomialRingsIff
public import Proofs.LinearRecurrence.LinearRecurrenceNs120LinearRecurrenceEq

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
open Polynomial

theorem core_arithmetic_eq_lem_3612 : PolyNatDegStruct4 := by
  intro R _ _ W f hW
  refine ⟨LinearRecurrenceNs120.nat_deg_eq_zero_lem_4 hW, fun h K _ _ ϑ val_fld_2606 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, val_fld_2606, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs74.PolynomialRingsNs246
