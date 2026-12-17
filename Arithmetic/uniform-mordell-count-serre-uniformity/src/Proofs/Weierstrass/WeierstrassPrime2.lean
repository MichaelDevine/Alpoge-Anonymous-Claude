import Proofs.General.AuxLemmas1264
import Proofs.General.AuxLemmas1045

namespace aux_sym_5167.AuxNs404.AuxNs2272

open AuxNs3019 aux_sym_5167.AuxNs105.aux_sym_66

theorem aux_lem_27771 : weierstrassNumberFieldDef_9 := aux_lem_14214

theorem aux_lem_9271 : primeDef_190 := aux_lem_4368 aux_lem_19793

theorem of_weierstrass_prime_lem_3 (W : WeierstrassCurve ℚ) (p : ℕ) (hΔ : W.Δ ≠ 0)
    (hj : ¬ IsIntegral ℤ (aux_sym_4971 W)) (hp : p.Prime) (hB : bound 1 1 < p) : weierstrassMatrixZmodDef_3 W p :=
  aux_lem_9598 W p hΔ (aux_lem_27771.1 ℚ W hΔ hj) hp hB

end aux_sym_5167.AuxNs404.AuxNs2272
