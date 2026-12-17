module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Galois.GaloisNumberFieldDist27
public import Proofs.Measure.MeasureGaloisNumberField363
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureIntegralMatrix9
import Proofs.Measure.MeasureFilterDistEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs3481
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

theorem aux_le_lem_4177 (p : aux_sym_360 L) : 0 ≤ h.logCardDef_9 p :=
  div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)

theorem dist_le_lem_43 (p : aux_sym_360 L) (u u' : h.W.M.F) {n : (h.aux_sym_195 p).T.toAuxStruct262.X} (hn : (h.aux_sym_195 p).aux_sym_10069 n = 0) :
    |(h.aux_sym_195 p).b u n - (h.aux_sym_195 p).b u' n| ≤ dist u u' * dist n AuxNs423.o := by
  have key := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem u u').2.2.2.2 n AuxNs423.o hn (h.aux_sym_195 p).aux_eq_zero_lem_1065
  simp only [(h.aux_sym_195 p).aux_eq_zero_lem_492, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (aux_sym_6440.dist_le_lem_184 (h.aux_sym_195 p).aux_sym_1852 u u') dist_nonneg)

theorem dist_le_lem_314 (ν : h.AuxNs3) (u u' : h.W.M.F) :
    |aux_sym_2836 ν u - aux_sym_2836 ν u'| ≤ dist u u' * h.distSumDef ν := by
  unfold aux_sym_2836 AuxStruct6.distSumDef
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have hw := aux_le_lem_4177 h p
  calc |h.logCardDef_9 p * (h.aux_sym_195 p).b u (ν.n p) - h.logCardDef_9 p * (h.aux_sym_195 p).b u' (ν.n p)|
      = h.logCardDef_9 p * |(h.aux_sym_195 p).b u (ν.n p) - (h.aux_sym_195 p).b u' (ν.n p)| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    _ ≤ h.logCardDef_9 p * (dist u u' * dist (ν.n p) AuxNs423.o) :=
        mul_le_mul_of_nonneg_left (dist_le_lem_43 h p u u' (ν.aux_sym_10069 p)) hw
    _ = dist u u' * (h.logCardDef_9 p * dist (ν.n p) AuxNs423.o) := by ring

theorem aux_le_lem_9430 (ν : h.AuxNs3) : 0 ≤ h.distSumDef ν :=
  Finset.sum_nonneg fun p _ => mul_nonneg (aux_le_lem_4177 h p) dist_nonneg

theorem aux_le_lem_8705 {Γ Δ : Type} {W₀ : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Δ} (hW : Loc W₀) (aux_sym_5944 : Loc Z)
    (aux_sym_1113 : Indep W₀ Z) {S t : h.W.M.F} (hS : AuxNs3846 S) (h_step_18485 : aux_sym_34 Z S) (ht : AuxNs3846 t) (h_step_26790 : aux_sym_34 W₀ t)
    (htP : AuxNs6591 h t) (p : aux_sym_360 L) : 0 ≤ (h.aux_sym_195 p).b S ((h.aux_sym_195 p).aux_sym_344 t) := by
  haveI := h.aux_lem_6289
  have h0 : aux_sym_6129 t S = 0 := aux_sym_1256.aux_eq_zero_lem_338 aux_sym_1113 ht h_step_26790 h_step_18485
  have hc : aux_sym_6129 S.aux_sym_2728 t.aux_sym_2728 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_6867 (h.aux_sym_195 p).aux_sym_1852, aux_sym_1256.AuxNs3846.aux_sym_181 hS, aux_sym_876, h0]; ring
  exact hc ▸ ((h.aux_sym_195 p).dist_eq_zero_lem_4 S t).1

end aux_sym_9833.Field.AuxNs305.AuxNs3481
