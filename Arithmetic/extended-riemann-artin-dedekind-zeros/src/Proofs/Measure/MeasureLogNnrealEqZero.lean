module
public import Proofs.Measure.MeasureZmodNnreal17
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Measure.MeasurableMeasureIntegralIff3
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasurableMeasureEnnreal3
public import Proofs.Measure.MeasureZmodFinsetIff2
public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem aux_eq_zero_lem_707 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) (B : aux_sym_788) :
    w.A.auxDef_6224 P (B.top w.A.toAuxStruct53) ⊞₂ w.A.auxDef_6224 P (B.aux_sym_191 w.A.toAuxStruct53) = 0 := by
  have aux_sym_5944 : B.Is (Quotient.mk'' : aux_sym_1797 → Quotient B.aux_sym_353) := Setoid.ker_mk_eq B.aux_sym_353
  have htop : w.A.auxDef_6224 P (B.top w.A.toAuxStruct53) = B.top (w.A.res P) := by
    rw [aux_sym_5944.top, aux_eq_lem_6944 P aux_sym_5944.aux_decl_367, ← aux_sym_5944.top]
  have hneg : w.A.auxDef_6224 P (B.aux_sym_191 w.A.toAuxStruct53) = B.aux_sym_191 (w.A.res P) := by
    unfold aux_sym_788.aux_sym_191 finsetDef_215
    rw [aux_eq_lem_8263, aux_sym_279.aux_eq_lem_9831 _ _ (of_finset_lem_193 _)]
  rw [htop, hneg, aux_sym_7494]
  exact AuxNs2796.aux_eq_zero_lem_9 (W := w.A.res P) B

theorem aux_eq_lem_2182 (w : aux_sym_9833.AuxNs1686) (B : aux_sym_788) : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) = aux_sym_2804 (B.top w.A.toAuxStruct53) := by
  have hnt : B.aux_sym_191 w.A.toAuxStruct53 ⊞₂ B.top w.A.toAuxStruct53 = 0 := AuxNs2796.aux_eq_zero_lem_9 (W := w.A.toAuxStruct53) B
  have hsq : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) ^ 2 + aux_sym_2804 (B.top w.A.toAuxStruct53) ^ 2 +
      2 * aux_sym_6129 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53) = 0 := by
    rw [← aux_eq_lem_15214, hnt, aux_eq_zero_lem_2150]
    ring
  have hip := aux_le_lem_2748 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53)
  have aux_sym_1561 : -(aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) * aux_sym_2804 (B.top w.A.toAuxStruct53)) ≤
      aux_sym_6129 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53) := by
    linarith [neg_abs_le (aux_sym_6129 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53))]
  have h1 : (aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) - aux_sym_2804 (B.top w.A.toAuxStruct53)) ^ 2 ≤ 0 := by nlinarith
  have h2 : aux_sym_2804 (B.aux_sym_191 w.A.toAuxStruct53) - aux_sym_2804 (B.top w.A.toAuxStruct53) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h1 (sq_nonneg _))
  linarith

theorem log_card_le_lem_87 (w : aux_sym_9833.AuxNs1686) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (B : aux_sym_788) (Z : aux_sym_1797 → Γ)
    (hB : B.Is Z) (aux_sym_5944 : AuxNs2909 Z) (f : Γ → Δ) :
    aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => f (Z o))) ^ 2 ≤ Real.log (Fintype.card Γ) := by
  have hloc : Loc Z := hB.aux_decl_367
  have hl : Loc (fun o => f (Z o)) := hloc.comp f
  calc aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (fun o => f (Z o))) ^ 2 = H (fun o => f (Z o)) := aux_eq_lem_12804 hl
    _ ≤ H Z := aux_le_lem_9674 hloc (aux_sym_1069.aux_lem_24822 Z f)
    _ = Real.log (Fintype.card Γ) := aux_sym_5944.H

end aux_sym_10207.AuxNs124.AuxNs3147
