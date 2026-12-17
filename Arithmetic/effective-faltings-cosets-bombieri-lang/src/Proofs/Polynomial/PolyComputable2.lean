module
public import Proofs.Polynomial.PolyExpLog
public import Proofs.Polynomial.PolyPrimeEval
public import Proofs.Polynomial.PolyComputableCoeff
public import Proofs.Polynomial.PolyFinsetCard9
public import Proofs.Computability.Computable91

@[expose] public section

namespace aux_sym_5167.AuxNs6011.AuxNs3439
open Polynomial aux_sym_5167.AuxNs3164.AuxNs3439

theorem aux_lem_31818 (hF : AuxNs3668) (hB : AuxNs2253) (hS : auxDef_8149) {T : ℕ → ℕ → ℕ}
    (hT : auxDef_10262 T) : polyCoeffDef_35 (auxDef_11879 T) (auxDef_4717 T) := by
  intro f H k hsep hr hH hk X
  have hA := hT (3 * f.natDegree + 1) 3 (by omega)
  have h4 : 1 / (((3 : ℕ) : ℝ) + 1) = (1 / 4 : ℝ) := by norm_num
  rw [h4] at hA
  exact hF auxDef_11682 auxDef_12077 hB hS f H k _ hsep hr hH hk hA X

theorem computable_lem_207 (hF : AuxNs4278) (hM : AuxNs5950)
    {T : ℕ → ℕ → ℕ} (hT : Computable₂ T) :
    Computable (fun x : ℕ × ℕ × ℕ => auxDef_3431 T x.1 x.2.1 x.2.2) ∧ Computable₂ (auxDef_6347 T) ∧
      Computable (fun x : ℕ × ℕ × ℕ => auxDef_11879 T x.1 x.2.1 x.2.2) ∧ Computable (auxDef_4717 T) :=
  ⟨(computable_lem_810 hT).1, (hM T hT).1, hF T hT, (hM T hT).2⟩

end aux_sym_5167.AuxNs6011.AuxNs3439
