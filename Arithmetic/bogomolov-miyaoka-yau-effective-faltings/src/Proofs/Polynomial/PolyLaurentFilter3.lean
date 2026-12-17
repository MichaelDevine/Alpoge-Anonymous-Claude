import Proofs.Polynomial.PolyLaurentSubalgebraEq3
import Proofs.Polynomial.PolyLaurentMatrixEq7
import Proofs.Polynomial.PolyLaurentIdeal
import Proofs.Polynomial.PolyLaurentSubmodule

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_22562 : polyLaurentSubalgebraDef_2 := by
  intro A γ k φ f hA hk hφ hf
  obtain ⟨n, b, -, hb⟩ := aux_exists_lem_175 hA hk hφ hf
  obtain ⟨c, hc⟩ := hb.aux_lem_10249 hk hφ hf
  exact ⟨⟨b, hb⟩, ⟨c, hc, fun c' hc' => eq_of_complex_lem_649 hφ hf hc' hc⟩, hb.aux_lem_6506, fun d u hu =>
    ⟨eventually_lem_22 hk hφ hf hu, fun T => ⟨poly_of_complex_lem_4 hk u T, poly_eq_of_complex_lem_6 hk u T, hb.complex_lem_43 hk hφ hf hu⟩⟩⟩

end aux_sym_5167.aux_sym_7962.AuxNs5282
