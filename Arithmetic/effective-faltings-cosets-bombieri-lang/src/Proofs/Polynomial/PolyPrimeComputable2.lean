import Proofs.Polynomial.PolyPrimeComputable3
import Proofs.Computability.Computable82

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_11019 : polyCoeffDef_47 (auxDef_3431 auxDef_10931) :=
  aux_lem_31719 aux_lem_19602

theorem aux_lem_12871 : polyCoeffDef_9 (auxDef_6347 auxDef_10931) :=
  aux_lem_12721 aux_lem_19602

theorem aux_lem_31341 : polyCoeffDef_35 (auxDef_11879 auxDef_10931) (auxDef_4717 auxDef_10931) :=
  aux_lem_2283 aux_lem_19602

theorem prime_eval_of_poly_lem_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable)
    (hr : 1 ≤ f.natDegree) (hl : polyPrimeEvalDef_14 f) : {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  prime_eval_of_poly_lem_4 aux_lem_19602 hsep hr hl

theorem computable_lem_31 :
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_3431 auxDef_10931 x.1 x.2.1 x.2.2) ∧
      Computable₂ (auxDef_6347 auxDef_10931) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_11879 auxDef_10931 x.1 x.2.1 x.2.2) ∧
      Computable (auxDef_4717 auxDef_10931) :=
  computable_lem_612 computable_lem_565

end aux_sym_5167.AuxNs6011.AuxNs3439
