module
public import Proofs.Polynomial.PolyComputable2
public import Proofs.NumberField.NumberFieldPolyPrime2
public import Proofs.Polynomial.PolyExpLogLe
public import Proofs.Polynomial.PolyFinsetLe2
public import Proofs.General.ExpLog3
public import Proofs.General.LogLe23
public import Proofs.Polynomial.PolyExpLog2
public import Proofs.Polynomial.Poly5
public import Proofs.Polynomial.Poly3
public import Proofs.Polynomial.PolyRingHomComplexEq6
public import Proofs.Polynomial.PolyAlgHomComplexEq2
public import Proofs.Polynomial.PolyLogFinset4
public import Proofs.General.Log12
public import Proofs.Polynomial.PolyMatrixPrimeLe
public import Proofs.Finset.FinsetCard21
public import Proofs.Polynomial.PolyEq2
public import Proofs.Polynomial.PolyEq
public import Proofs.Polynomial.PolyRingHom2
public import Proofs.Polynomial.PolyMatrixCoeffLe
public import Proofs.Polynomial.PolyCoeffLe
public import Proofs.Polynomial.PolyPrimeFinsetLe3
public import Proofs.Finset.FinsetCardProdLe5
public import Proofs.Integration.IntegralFinsetSumLe
public import Proofs.Polynomial.PolyNormFinsetLe2
public import Proofs.Polynomial.PolyCard2
public import Proofs.Polynomial.PolyFinsetCardLe8
public import Proofs.Polynomial.PolySqrtFinsetLe2
public import Proofs.Computability.Computable107
public import Proofs.Computability.Computable108
public import Proofs.Computability.Computable90
public import Proofs.Computability.Computable81

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs3164.AuxNs3439

variable {T : ℕ → ℕ → ℕ}

theorem aux_lem_31719 (hT : auxDef_10262 T) : polyCoeffDef_47 (auxDef_3431 T) :=
  aux_lem_18526 aux_lem_5300 aux_lem_25498 aux_lem_29497 T hT

theorem aux_lem_12721 (hT : auxDef_10262 T) : polyCoeffDef_9 (auxDef_6347 T) :=
  aux_lem_12073 aux_lem_5300 aux_lem_25498 aux_lem_9045 T hT

theorem aux_lem_2283 (hT : auxDef_10262 T) : polyCoeffDef_35 (auxDef_11879 T) (auxDef_4717 T) :=
  aux_lem_31818 aux_lem_30237
    (aux_lem_19984 (aux_lem_2873 aux_lem_22985) (aux_lem_31180 aux_lem_2313 aux_lem_23144)
      aux_lem_30009)
    (aux_lem_21948 (aux_lem_29293 aux_lem_8119 aux_lem_7723) (aux_lem_31770 aux_lem_905)
      (aux_lem_22291 aux_lem_12102) aux_lem_12102
      (aux_lem_5290 (aux_lem_32051 aux_lem_15682 (aux_lem_11137 aux_lem_26917 aux_lem_9680)
        aux_lem_31261 aux_lem_30525) aux_lem_19973)
      (aux_lem_30298 aux_lem_19973) (aux_lem_2100 aux_lem_27057) aux_lem_27057) hT

theorem aux_lem_9279 : polyPrimeEvalDef_4 := aux_lem_30425

theorem prime_eval_of_poly_lem_4 (hT : auxDef_10262 T) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) (hl : polyPrimeEvalDef_14 f) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite := by
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact prime_eval_of_poly_lem hsep hr hl hA

theorem computable_lem_612 (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_3431 T x.1 x.2.1 x.2.2) ∧ Computable₂ (auxDef_6347 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_11879 T x.1 x.2.1 x.2.2) ∧ Computable (auxDef_4717 T) :=
  computable_lem_207 (aux_lem_6316 aux_lem_26729 aux_lem_7161)
    aux_lem_28540 hT

end aux_sym_5167.AuxNs6011.AuxNs3439
