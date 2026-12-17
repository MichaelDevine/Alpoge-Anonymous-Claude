module

public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

theorem sum_le_of_nnreal_lem_8 {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (aux_sym_2202 : AuxNs207.auxDef_4804 ν pt) {t : ℝ≥0} (ht : 0 < t) (R : ℕ) (z : Fin k → AuxStruct302 w Γ) (X : aux_sym_1797 → Γ)
    (y : w.A.M.F) (hy : y.aux_sym_181 = 0) :
    ((k : ℝ) * t)⁻¹ * ∑ v, aux_sym_6129 (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) y ≤ aux_sym_6129 ((AuxNs207.aux_sym_5632 hν pt t R z).Y X) y := by
  classical
  set D := AuxNs207.nnrealDef_29 hν t R z X with hD
  let nd : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ)
  have h_step_6253 : Function.Injective nd := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  let N : Finset (OnePoint ℚ) := Finset.univ.image nd
  let aux_sym_5578 : OnePoint ℚ → w.A.M.F := fun u => if h : ∃ v, nd v = u then D.z h.choose else 0
  have h_step_45611 : ∀ v, D.z v = aux_sym_5578 (nd v) := by
    intro v
    have h : ∃ v', nd v' = nd v := ⟨v, rfl⟩
    simp only [aux_sym_5578, h, dite_true]
    rw [h_step_6253 h.choose_spec]
  have hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd := by
    intro u
    simp [N]
  have aux_sym_8385 : ∀ v, D.aux_sym_378 v (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [aux_sym_10033.AuxStruct29.aux_sym_378, D, AuxNs207.nnrealDef_29, aux_sym_9833.matrixDetDef_15, AuxNs207.aux_sym_439, aux_sym_10033.aux_sym_283, nd]
  let Λ := aux_sym_10033.AuxNs1460.aux_sym_62 ℚ
  have hHN := D.aux_lem_29606 Λ N aux_sym_5578 nd hN aux_sym_8385 h_step_45611
  have h1 := hHN.le (aux_sym_10033.AuxNs4528.aux_sym_2745 Λ y) (by
    unfold aux_sym_10033.AuxNs4528.AuxNs1207
    rw [aux_sym_10033.AuxNs4528.aux_eq_zero_lem_167]
    simp)
  rw [aux_sym_10033.AuxNs4528.sum_eq_lem_863] at h1
  have hoff : D.aux_sym_10349 (aux_sym_154 pt) := by
    refine aux_sym_9833.of_matrix_det_lem_11 _ _ (Int.isCoprime_iff_gcd_eq_one.2 aux_sym_2202.1) (fun v => ?_) _ R _
    have := aux_sym_2202.2 v
    simp only [AuxNs207.aux_sym_439]
    simp
    intro h
    apply this
    linarith
  obtain ⟨s, c, hc, hs⟩ := aux_sym_10033.aux_lem_27891 hoff.1
  have h2 := aux_sym_10033.AuxNs4528.aux_le_lem_412 (aux_sym_10033.AuxNs4528.aux_sym_2745 Λ y) (D.aux_sym_228.auxDef_782 Λ 0) s
  rw [aux_sym_10033.AuxNs4528.aux_eq_lem_12057, aux_sym_10033.AuxStruct209.aux_eq_lem_3806, aux_sym_10033.AuxNs1460.aux_eq_lem_237] at h2
  have h3 : D.aux_sym_228.aux_sym_347 (aux_sym_10033.aux_sym_283 s) = D.aux_sym_228.aux_sym_347 (aux_sym_154 pt) := by
    rw [aux_sym_9833.aux_eq_lem_7153 D (aux_sym_10033.aux_ne_zero_lem_515 s) hoff (by rw [hs]; simp; ring), aux_sym_10033.AuxStruct29.aux_eq_lem_13012 D hoff]
  have hsum : ∑ u ∈ N, aux_sym_6129 (aux_sym_5578 u) y = ∑ v, aux_sym_6129 (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) y := by
    rw [Finset.sum_image (fun a _ b _ h => h_step_6253 h)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← h_step_45611]
    rfl
  have hyc : y.aux_sym_2728 = y := by
    unfold aux_sym_6440.aux_sym_2728
    rw [hy, neg_zero, aux_sym_6440.aux_eq_lem_6083]
  have h_step_46732 : aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_154 pt)).aux_sym_2728 y = aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_154 pt)) y := by
    have e := aux_sym_6440.aux_eq_lem_6867 (L := w.A.M.Sub Unit) (by exact w.A.mass) (D.aux_sym_228.aux_sym_347 (aux_sym_154 pt)) y
    rw [hyc, hy, mul_zero, sub_zero] at e
    exact e
  have key : ∑ v, aux_sym_6129 (aux_sym_10033.aux_decl_664 R (t • (z v).Y X)) y ≤ aux_sym_6129 (D.aux_sym_228.aux_sym_347 (aux_sym_154 pt)).aux_sym_2728 y := by
    rw [h_step_46732, aux_sym_876, ← h3, ← hsum]
    exact h1.trans h2
  show ((k : ℝ) * t)⁻¹ * _ ≤ aux_sym_6129 (((k : ℝ≥0) * t)⁻¹ • (D.aux_sym_228.aux_sym_347 ((pt.1 : ℚ), (pt.2 : ℚ))).aux_sym_2728) y
  rw [aux_sym_1725]
  push_cast
  exact mul_le_mul_of_nonneg_left key (by positivity)

end aux_sym_10207.Filter.MeasureFilterNs9
