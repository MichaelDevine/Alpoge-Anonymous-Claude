import Proofs.NumberField.NumberFieldMvpolyPolyEq28
import Proofs.NumberField.NumberFieldPolyComplexLe5
import Proofs.NumberField.NumberFieldMvpolyPoly51
import Proofs.Galois.GaloisIntermediateFieldNumberFieldIff3
import Proofs.NumberField.NumberFieldPlacePolyLe12
import Proofs.NumberField.NumberFieldPlacePolyLe10
import Proofs.NumberField.NumberFieldPolyRingHomLe
import Proofs.NumberField.NumberFieldPolyNorm2
import Proofs.NumberField.NumberFieldMvpolyPolyEq25
import Proofs.NumberField.NumberFieldPolyAlgHomExists
import Proofs.NumberField.NumberFieldMvpolyPoly52
import Proofs.NumberField.NumberFieldMvpolyPoly58
import Proofs.NumberField.NumberFieldPolyRingHomLe4
import Proofs.NumberField.NumberFieldPolyAlgHomEq3
import Proofs.NumberField.NumberFieldPlacePolyLe7
import Proofs.NumberField.NumberFieldPlacePolyIff
import Proofs.Galois.GaloisNumberFieldPlaceIff
import Proofs.NumberField.NumberFieldPlacePolyLe13
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe36
import Proofs.NumberField.NumberFieldPolyFinrankLe11
import Proofs.NumberField.NumberFieldMvpolyPolyEq26
import Proofs.General.AuxLemmas523
import Proofs.NumberField.NumberFieldPlaceMvpoly99

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938

open NumberField Height Module Polynomial aux_sym_5167.V.aux_sym_7037
open aux_sym_279

namespace AuxNs1626

theorem aux_le_lem_7261 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G b ≤ G^[99] b := by
  have aux_sym_8526 : id ≤ G := fun x => by
    have h1 : x ≤ (x + 2) ^ (x + 2) :=
      le_trans (Nat.le_add_right x 2) (Nat.le_self_pow (by omega) _)
    exact le_trans h1 (hG.2 x)
  rw [Function.iterate_succ_apply']
  exact hG.1 (Function.id_le_iterate_of_id_le aux_sym_8526 98 b)

theorem le_of_poly_lem_84 (f : ℤ[X]) (hdisc : f.discr ≠ 0) : aux_sym_6549 f.discr ≤ aux_sym_8815 f := by
  have h_step_51003 : 1 ≤ aux_sym_6549 f.discr := aux_sym_279.aux_le_lem_5503 f.discr
  have h_step_8318 : aux_sym_6549 f.discr ≤ |(f.discr : ℝ)| := aux_sym_279.aux_le_lem_494 f.discr hdisc
  have h_step_16006 : (1 : ℝ) ≤ |(f.discr : ℝ)| := by
    have : (1 : ℤ) ≤ |f.discr| := Int.one_le_abs hdisc
    exact_mod_cast this
  have aux_sym_4200 : (0 : ℝ) ≤ 1 / ((f.natDegree : ℝ) * ((f.natDegree : ℝ) - 1)) := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ f.natDegree := by exact_mod_cast h
      apply div_nonneg zero_le_one
      apply mul_nonneg (Nat.cast_nonneg _)
      linarith
  unfold aux_sym_8815
  apply le_min h_step_8318
  have := Real.one_le_rpow h_step_16006 aux_sym_4200
  nlinarith

end AuxNs1626

theorem AuxNs1626 : auxDef_13137 := by
  intro G G' hL hD g d aux_sym_4448 f hm aux_sym_8921 hdisc α hα β hβ
  have h1 := (hD g d aux_sym_4448 f aux_sym_8921 hdisc α hα β hβ).1
  rw [hm.leadingCoeff, one_mul] at h1
  set ε : ℝ := 1 / ((g : ℝ) + 1) with hε
  have hε0 : 0 ≤ ε := by positivity
  have aux_sym_9763 := AuxNs1626.le_of_poly_lem_84 f hdisc
  have h_step_51003 : 1 ≤ aux_sym_6549 f.discr := aux_sym_279.aux_le_lem_5503 f.discr
  have hdb : 0 < aux_sym_8815 f := lt_of_lt_of_le (by linarith) aux_sym_9763
  have h_step_35702 : ((G g : ℕ) : ℝ) ≤ ((G' g : ℕ) : ℝ) := by
    exact_mod_cast le_trans (AuxNs1626.aux_le_lem_7261 hL.1 g) (hL.2 g)
  calc ‖α - β‖ ≤ (G g : ℝ) * aux_sym_8815 f * aux_sym_6549 f.discr ^ ε := h1
    _ ≤ (G' g : ℝ) * aux_sym_8815 f * aux_sym_6549 f.discr ^ ε := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_35702 hdb.le)
          (Real.rpow_nonneg (by linarith) _)
    _ ≤ (G' g : ℝ) * aux_sym_8815 f * aux_sym_8815 f ^ ε := by
        gcongr
    _ = (G' g : ℝ) * aux_sym_8815 f ^ (1 + ε) := by
        rw [Real.rpow_add hdb, Real.rpow_one, mul_assoc]

end aux_sym_5167.aux_sym_7962.AuxNs2938
