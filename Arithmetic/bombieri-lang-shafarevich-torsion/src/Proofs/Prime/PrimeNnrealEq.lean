module
public import Proofs.Measure.MeasureZmodPrime14
import all Proofs.Measure.MeasureZmodPrime14
import Proofs.Measure.MeasureZmodPrime45
import Proofs.Measure.MeasurableMeasureIntegralEq7

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.aux_sym_5838
open aux_sym_10020 AuxNs355 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

open AuxNs4037 in
theorem aux_lem_6461 [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_1256.aux_sym_5591 p η l) (T : AuxNs896 D η l) (n : ℕ) :
    ∃ T' : AuxNs218 D n η l, ∀ j, T'.G j = (T.G j).up n := by
  choose O hG' hq aux_sym_3679 using T.step
  have hG := T.good
  have hf := fun j => (O j).aux_lem_468 h (hG j)
  exact ⟨{
    G j := (T.G j).up n
    f j := (auxDef_6216 (T.G j)).up n
    q j := (T.q j).up n
    aux_sym_478 E := by rw [T.zero]
    aux_sym_10068 j hj := aux_lem_33210 hj (hG j).aux_sym_2841
    zmod_fld_2 j hj E E' := eq_of_zmod_lem_344 hj _
    aux_sym_2542 j hj β E := eq_of_zmod_lem_99 hj (hG j).unit β
    aux_sym_5971 j j' := T.aux_lem_32471 h
    aux_sym_9613 j hj := aux_lem_895 hj (hG j).aux_sym_2841.eqv ((hG j).aux_sym_10656 h)
    aux_sym_3703 j hj E hE := ⟨((hG j).zmod_lt_lem_8 h hj).2.2.2.2.1 E hE, (hG j).aux_sym_9005 h (aux_lem_6633 hj hE)⟩
    aux_sym_8155 j hj := ((hG j).zmod_lt_lem_8 h hj).2.2.2.2.2
    aux_sym_3470 j hj L L' hL := by simpa only [one_smul] using aux_lem_8059 h (hG j) hj (hG' j) hL
    aux_sym_7143 j hj := aux_lem_33210 hj (hf j).aux_sym_2841
    aux_sym_3726 j hj := aux_lem_895 hj (hf j).aux_sym_2841.eqv ((hG j).aux_sym_3726 h)
    log_fld_37 j hj E hE := ((hG j).log_eq_lem_108 h (aux_lem_6633 hj hE)).2
    zmod_fld j hj E E' := eq_of_zmod_lem_344 hj _
    aux_sym_8879 j hj := AuxNs4037.aux_lem_32471 hj ((hG j).aux_sym_8879 h)
    aux_sym_2203 j hj L L' hL := by simpa only [one_smul] using aux_lem_8059 h (hG j) hj (hf j) hL
    fld_2407 j hj := AuxNs4037.aux_lem_32471 hj ((hG' j).mono h (hG j) (hf j) le_rfl fun μ _ =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) μ)
    fld_474 j hj := aux_lem_33210 hj (hq j).aux_sym_2841
    zmod_fld_9 j hj E E' := eq_of_zmod_lem_344 hj _
    aux_sym_10394 j hj β E := eq_of_zmod_lem_99 hj (fun β _ => (hq j).aux_sym_303 h (hG j) β) β
    fld_1400 j hj := AuxNs4037.aux_lem_32471 hj ((hq j).mono h (hG j) (hq j) le_rfl fun _ _ => le_rfl)
    aux_sym_2672 j hj := of_nnreal_lem_50 hj (hq j).aux_sym_2841.eqv (hq j).le
    fld_686 j hj E hE := aux_le_lem_5166 h (hG j) (hq j) hj.le (aux_lem_6633 hj hE)
    fld_2596 j hj L L' := aux_lem_8059 h (hG j) hj (hq j)
    aux_sym_2680 j hj α := aux_sym_2680 h (hG j) hj (hG' j)
    aux_sym_8949 j hj α hα α' hα' E := aux_sym_8949 h (hG j) hj (hG' j) hα hα'
    aux_sym_8709 j hj α hα L L' := aux_sym_8709 h (hG j) hj (hG' j) hα
    aux_sym_11003 j hj α hα E E' := aux_sym_11003 h (hG j) hj (hG' j) (hq j) hα
    aux_sym_9155 j hj x hx E₁ E₂ := aux_sym_9155 h (hG j) hj (hG' j) (hq j) hx
    aux_sym_9367 j hj ρ hρ := aux_sym_9367 h (hG j) hj (hq j) hρ (aux_sym_3679 j ρ hρ)
    zmod_nnreal_fld j hj c ϱ h_step_2350 E E' := eq_of_nnreal_lem_336 h (hG j) hj h_step_2350
    aux_sym_4599 j hj α hα C E₁ E₂ s := aux_sym_4599 h (hG j) hj (hG' j) hα C s
    aux_sym_2384 j hj C E₁ E₂ s := aux_sym_2384 h (hG j) hj (hq j) C s }, fun _ => rfl⟩

end aux_sym_4249.AuxNs4096.aux_sym_5838
