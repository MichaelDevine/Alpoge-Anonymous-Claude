import Proofs.NumberField.NumberFieldPlaceMvpoly21
import Proofs.Prime.Coprime2
import Proofs.Prime.PrimeFinsetSumLt2
import Proofs.Prime.PrimeCoprimeFinsetLe2
import Proofs.Polynomial.PolyPowerSeriesPrimeLe
import Proofs.Polynomial.PolyPowerSeriesFinsetEq2
import Proofs.Polynomial.PolyPowerSeriesFinsetEq
import Proofs.Polynomial.PolyCoeffEvalEq
import Proofs.Polynomial.PolyPowerSeriesMatrixEqZero

namespace aux_sym_5167.AuxNs108
open Polynomial aux_sym_5167.One aux_sym_5167.AuxNs105.AuxNs6835.AuxNs276

private theorem aux_lem_32206 (hU : AuxNs1092) (hT : polyPowerSeriesFinsetDef_3) (hN : AuxNs6629) (hP : AuxNs2562)
    (hC : primeDef_59) (h₂ : primeFinsetSumDef_5) (h₃ : primeFinsetSumDef_3) (hS : AuxNs6827) : auxDef_13101 := by
  intro aux_sym_8794 hSp hB L _ _ _ w d n q N ρ g x hn hg aux_sym_8921 hx hx0 hsym hq h_step_49406 hna hwq hN1 hρ hcong
  have step := hS hC hB hU hT hN (hP hSp aux_sym_8794 hU) h₂ h₃
  have base : polyPowerSeriesCoeffDef_6 w q N ρ 0 := by
    intro g hg hd _ _ x hx _
    rw [Polynomial.eq_one_of_monic_natDegree_zero hg hd, eval_one] at hx
    exact absurd hx one_ne_zero
  have all : ∀ m ≤ d, polyPowerSeriesCoeffDef_6 w q N ρ m := by
    intro m
    induction m with
    | zero => intro _; exact base
    | succ m ih => intro hm; exact step L w q m N ρ hq (by omega) hna hwq hN1 hρ (ih (by omega))
  exact all n hn g hg aux_sym_8921 (fun s hs => hsym s hs) (fun s hs h => hcong s hs h) x hx hx0

theorem aux_lem_29657 : auxDef_13101 :=
  aux_lem_32206 aux_lem_20543 aux_decl_577 aux_lem_15126 aux_lem_13249 aux_lem_19147 aux_lem_25645 aux_lem_32627 aux_lem_31226

end aux_sym_5167.AuxNs108
