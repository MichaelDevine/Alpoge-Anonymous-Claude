module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom7
public import Proofs.Polynomial.PolyMatrixIdealEqZero

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
open Polynomial

theorem aux_lem_4721 : polyAevalDef_17 := by
  intro R _ _ W f hW
  refine ⟨PolyMatrixNs26.poly_eq_zero_of_aeval_lem hW, fun h K _ _ ϑ aux_sym_4395 => ?_⟩
  rw [modByMonic_eq_zero_iff_dvd hW] at h
  obtain ⟨q, hq⟩ := h
  have h2 : aeval ϑ f ^ W.natDegree = 0 := by
    rw [← map_pow, hq, map_mul, aux_sym_4395, zero_mul]
  exact pow_eq_zero_iff'.mp h2 |>.1

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs285.AuxNs836
