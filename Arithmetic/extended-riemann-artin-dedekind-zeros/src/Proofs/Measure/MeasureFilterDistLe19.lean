module
public import Proofs.Measure.MeasureFilterNnreal11
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureZmodDistLe30
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.MeasureFilterNs10

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

private theorem dist_sum_le_of_list_lem_3 {w : aux_sym_9833.AuxNs1686} {ι : Type} (l : List ι) (u v : ι → w.A.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (aux_sym_10020.dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_sum_le_of_finset_lem_10 {w : aux_sym_9833.AuxNs1686} {ι : Type} (s : Finset ι) (u v : ι → w.A.M.F) :
    dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  exact dist_sum_le_of_list_lem_3 _ _ _

private theorem aux_le_lem_5297 {τ a b : ℝ} (hτ : 0 ≤ τ) (hab : a ≤ b) : aux_sym_406 τ a ≤ aux_sym_406 τ b := by
  unfold aux_sym_406
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left hab hτ]

theorem of_log_card_lem_2 {w : aux_sym_9833.AuxNs1686} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : AuxNs269)
    (T : Γ → Φ × Fin (m + 1) → ℤ) {S : ℝ} (hS : Real.log (Fintype.card Γ) ≤ S) :
    AuxNs207.AuxNs462 (auxDef_66 (w := w) m v T) S (2 * m) 0 := by
  intro X X' hX hX' τ h0 h1 hτ
  show dist (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o)))
    (aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X' o))) ≤ 0 + 2 * m * aux_sym_406 τ S
  have hN : ∀ (i : ℕ) (Z : aux_sym_1797 → Γ), (Set.range fun o => auxDef_10052 v i (T (Z o))).ncard ≤ Fintype.card Γ := by
    intro i Z
    have hsub : (Set.range fun o => auxDef_10052 v i (T (Z o))) ⊆ (fun g => auxDef_10052 v i (T g)) '' Set.univ := by
      rintro _ ⟨o, rfl⟩
      exact ⟨Z o, Set.mem_univ _, rfl⟩
    calc _ ≤ ((fun g => auxDef_10052 v i (T g)) '' Set.univ).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ (Set.univ : Set Γ).ncard := Set.ncard_image_le (Set.toFinite _)
      _ = Fintype.card Γ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  have hb : ∀ i, dist (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o)))
      (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X' o))) ≤ 2 * aux_sym_406 τ S := by
    intro i
    have hp : (aux_sym_297 fun o => auxDef_10052 v i (T (X o)) ≠ auxDef_10052 v i (T (X' o))) ≤ τ := by
      refine le_trans (AuxNs325.aux_le_lem_3747 fun o ho => ?_) hτ
      intro hc
      exact ho (by rw [hc])
    have b := dist_log_le_lem_18 w.A.toAuxStruct53 (Loc.comp hX.1 fun g => auxDef_10052 v i (T g))
      (Loc.comp hX'.1 fun g => auxDef_10052 v i (T g)) (hN i X) (hN i X') h0 h1 hp
    exact b.trans (mul_le_mul_of_nonneg_left (aux_le_lem_5297 h0 hS) (by norm_num))
  refine (dist_sum_le_of_finset_lem_10 _ _ _).trans ?_
  calc ∑ i ∈ Finset.range m, dist (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o)))
        (aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X' o))) ≤ ∑ _i ∈ Finset.range m, 2 * aux_sym_406 τ S :=
        Finset.sum_le_sum fun i _ => hb i
    _ = 0 + 2 * m * aux_sym_406 τ S := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring

end aux_sym_10207.AuxNs77.AuxNs909.MeasureFilterNs10
