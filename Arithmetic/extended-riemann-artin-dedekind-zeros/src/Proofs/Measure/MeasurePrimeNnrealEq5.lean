module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasureZmodPrimeEq57
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureSubmoduleZmodEq8
public import Proofs.Submodule.SubmoduleZmodPrime7
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem of_nnreal_lem_483 (t : ℝ≥0) :
    integralPrimeNnrealDef p (t • aux_sym_9676 U) (t • aux_sym_9676 U) = (t : ℝ) ^ 2 * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sum_lem_221 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (v : AuxNs269) :
    aux_sym_2804 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v) ^ 2 =
      (∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have hb := aux_lem_3949 (p := p) (r := r) hW hUo hUI
  rw [← aux_sym_2604, aux_eq_lem_2989 S hb hb (aux_lem_29704 (ι := ι)) v, primeSumDef, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : auxDef_280 r 1 (aux_sym_9676 U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U) := by
    funext k μ
    simp only [auxDef_280, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  have e0 : (((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)) 0 = ((r - (i : ℕ) : ℕ) : ℝ≥0) • aux_sym_9676 U := by
    funext μ
    simp [aux_sym_9833.Cone.auxDef_5939]
  rw [e, aux_sym_9833.Cone.aux_decl_156, Finset.sum_range_one, e0, aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 hUI, of_nnreal_lem_483]
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_natCast, Nat.cast_sub hi]

theorem aux_sym_1218 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (v : AuxNs269) :
    aux_sym_2804 (aux_sym_283 S U lam ι r v) ^ 2 = (∑ i, aux_sym_7793 r i ^ 2) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U) := by
  have h_step_19063 := (S.aux_lem_12406 (ι := ι) h_step_6258 0 (r + 1)).1
  have h_step_1592 := aux_lem_14290 S (r := r) (ι := ι) hW hUo hUI h_step_6258 v
  have aux_sym_5649 := (h_step_19063.symm.aux_sym_6701 _).1 h_step_1592
  have hT := sum_lem_221 S (ι := ι) (r := r) hW hUo hUI v
  have h_step_37116 := MeasureZmodNs82.sum_lem_251 S (r := r) (ι := ι) hW hUo hUI h_step_6258 v
  have h_step_25364 := (dist_eq_lem_16 (show S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) ⊞₂ S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1) = 0 from h_step_19063)).1
  have aux_sym_5944 := (S.aux_lem_12830 (ι := ι) (m := 0) h_step_6258).aux_eq_lem_13490 (aux_lem_15755 (r + 1))
  rw [S.aux_eq_lem_9022 (lam := lam) (aux_lem_15755 (r + 1)), MeasureSubmoduleNs3.aux_eq_lem_11951, sum_eq_lem_775 (fun _ => le_rfl),
    ← MeasureSubmoduleNs3.aux_eq_lem_11951] at aux_sym_5944
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at aux_sym_5944
  unfold aux_sym_283
  rw [aux_eq_lem_15214, ← aux_sym_2604 (((r : ℝ≥0) / 2) • _), aux_sym_3973, aux_sym_2604, eq_of_nnreal_lem_359, hT, h_step_25364, aux_sym_5944]
  have h_step_37502 : aux_sym_6129 (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) v) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) =
      -((∑ i : Fin (r + 1), ((r : ℝ) - i)) * integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U)) := by
    linarith
  rw [h_step_37502]
  have hρ : ∑ i, aux_sym_7793 r i ^ 2 =
      ∑ i : Fin (r + 1), ((r : ℝ) - i) ^ 2 - r * ∑ i : Fin (r + 1), ((r : ℝ) - i) + (r + 1) * ((r : ℝ) / 2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hc : (r + 1 : ℝ) * ((r : ℝ) / 2) ^ 2 = ∑ _i : Fin (r + 1), ((r : ℝ) / 2) ^ 2 := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [hc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [aux_sym_7793]
    ring
  rw [hρ]
  push_cast
  ring

end aux_sym_10207.AuxNs829.AuxNs1876
