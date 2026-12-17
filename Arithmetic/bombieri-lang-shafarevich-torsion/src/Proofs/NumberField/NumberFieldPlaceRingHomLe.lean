import Mathlib
import Proofs.NumberField.NumberFieldPlaceFinrank19
import Proofs.IntermediateField.IntermediateFieldMatrixDet7

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.G.NumberFieldPlaceNs19

open NumberField

noncomputable section

theorem norm_log_le_of_number_field_lem {K : Type} [Field K] [NumberField K] (φ : K →+* ℂ) (x : K) :
    Real.log ‖φ x‖ ≤ Height.logHeight₁ x := by
  have h := NumberField.logHeight₁_eq x
  set w := InfinitePlace.mk φ
  have hw : w x = ‖φ x‖ := InfinitePlace.apply φ x
  have h1 : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun v => Real.posLog_nonneg
  have h2 : (w.mult : ℝ) * Real.posLog (w x) ≤
      ∑ v : InfinitePlace K, (v.mult : ℝ) * Real.posLog (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace K => (v.mult : ℝ) * Real.posLog (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ w)
  have h3 : Real.posLog (w x) ≤ (w.mult : ℝ) * Real.posLog (w x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h4 : Real.log (w x) ≤ Real.posLog (w x) := by
    rw [Real.posLog]; exact le_max_right _ _
  have h5 : Real.log (w x) = Real.log ‖φ x‖ := by rw [hw]
  linarith

end

end aux_sym_1422.G.NumberFieldPlaceNs19

namespace aux_sym_1422.G

open aux_sym_1422.G.NumberFieldPlaceNs19

theorem aux_lem_14943 : aux_sym_1422.G.AuxNs4928.intermediateFieldFinrankComplexDef_7 := by
  intro F hF x
  have : NumberField F := {}
  rw [← aux_sym_8266.G.aux_lem_28578 F x]
  exact norm_log_le_of_number_field_lem F.val.toRingHom x

theorem aux_lem_11194 : aux_sym_1422.G.AuxNs4928.logDef_57 := by
  intro x hx
  have hx0 : 0 < x := by linarith
  set t := x ^ ((1 : ℝ) / 4) with ht
  have aux_sym_799 : 1 ≤ t := Real.one_le_rpow hx (by norm_num)
  have hlt : Real.log t = (1 / 4) * Real.log x := Real.log_rpow hx0 _
  have hle : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have aux_sym_10106 : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_mul (by norm_num) hx0.ne']
  nlinarith

end aux_sym_1422.G
