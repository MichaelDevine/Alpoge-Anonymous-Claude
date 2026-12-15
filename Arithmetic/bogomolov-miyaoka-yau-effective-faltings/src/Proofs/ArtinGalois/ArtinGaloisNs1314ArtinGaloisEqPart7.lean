import Proofs.ArtinGalois.Data2ArtinGalois50
import Proofs.ArtinGalois.Data2ConvexMeasureNs74

noncomputable section

namespace Arithmetic2.Parshin.Data2.ArtinGaloisNs1314

open Module CoreArithmeticNs3662 IntermediateField LinearRecurrenceNs8 CoreArithmeticNs48 Filter DynamicalSetting Val
open scoped Classical NNReal

theorem artin_galois_eq_lem_5304 (core_arithmetic_ne_zero_lem_632 : ArtinGaloisStruct60) (core_arithmetic_eq_lem_17194 : LinearRecurrenceNs8.CoreArithmeticNs134) (core_arithmetic_eq_lem_16174 : PointBounds) (co : IsSumIffPred) : IsFinPlaceFinrankExistsPred2 := by
  intro S k K _ _ _ _ D hD v core_arithmetic_eq_lem_15176 h1 ν n
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938⟩ := co S k K D hD v core_arithmetic_eq_lem_15176 ν n
  choose ξ hξ using (core_arithmetic_ne_zero_lem_632 k K D.X S.s D.b hD.branch).1
  obtain ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106⟩ := witt_subspace_le_lem_868 S.n₀ S.n₁
  have bas := (hD.cell ν).2.2
  let d (w : ℕ) : ℝ := coreArithmeticDef_98 v (val_prod_le_lem D.Q (D.G ν w)) (wt v D.b D.abelian_heights_le_lem_14.ξ w)
  have key (w) (hw : w ∈ convex_measure_le_of_zmod_lem S.n₀ S.n₁) : 1 ≤ d w ∧ (∀ δ, d w ≤ Real.exp δ → MatrixLinearExpansionNs v D.X D.b w (D.G ν w) δ) ∧
      (MatrixLinearExpansionNs v D.X D.b w (D.G ν w) 0 → d w = 1) := by
    obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := artin_galois_le_lem_296 hD.low.2.1 hD.low.2.2.1 hw
    obtain ⟨p1, -, p2⟩ := core_arithmetic_eq_lem_16174 k K D.X S.s D.b hD.branch S.L w S.M D.Q _ (D.G ν w) (by omega) (hD.coreArithmeticDef_826.1.mono complexAnalyticDef_38)
      hD.measurableDef_6.1 (LinearRecurrenceNs4.convex_measure_mem_lem_12 (bas w hw))
    obtain ⟨p2, core_arithmetic_ne_zero_lem_70⟩ := p2 v
    replace core_arithmetic_ne_zero_lem_70 := core_arithmetic_ne_zero_lem_70 core_arithmetic_eq_lem_15176 h1
    have pos (j) : 0 < wt v D.b D.abelian_heights_le_lem_14.ξ w j := (p2 j).elim fun c h => (v.pos h.1).trans_eq h.2.symm
    obtain ⟨-, -, r1, -, r2⟩ := (core_arithmetic_eq_lem_17194.polynomial_rings_eq_lem_4394 k _ _ (val_prod_le_lem D.Q (D.G ν w))).2 v _ fun j => (pos j).le
    obtain ⟨d1, d2⟩ := core_arithmetic_eq_lem_17194.defect k _ _ v (val_prod_le_lem D.Q (D.G ν w)) (wt v D.b D.abelian_heights_le_lem_14.ξ w) core_arithmetic_eq_lem_15176 fun j => (p2 j).imp fun _ h => h.2
    refine ⟨r1, fun δ h => ⟨(bas w hw).2, fun a => ?_⟩, fun h => (d2 fun a => ?_).2⟩
    · obtain ⟨a1, a2⟩ := d1 (r2 (p1 (bas w hw).1) pos) a
      rw [core_arithmetic_ne_zero_lem_70]
      exact ⟨a1.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
        a2.trans (mul_le_mul_of_nonneg_right h (Real.iSup_nonneg fun j => v.nonneg _))⟩
    · have := h.2 a
      rw [core_arithmetic_ne_zero_lem_70, Real.exp_zero, one_mul, one_mul] at this
      exact le_antisymm this.2 this.1
  have e : (D.abelianHeightsDef_4 ν).delta v (wt v D.b D.abelian_heights_le_lem_14.ξ) =
    Real.log (d 2 * d S.n₀ * d S.n₁ * d (2 * S.n₀ + S.n₁ - 1) * d (2 * S.n₀ + S.n₁ + 1)) := rfl
  have op (t : ℝ) (ht : 0 ≤ t) : (∀ η ∈ artin_galois_prop_of_mvpoly_poly_lem_6 v D.X S.n₀ S.n₁ (D.G ν) (D.q ν) n, ∀ a, v (mvpoly_poly_eq_lem_28 D.X D.b (D.u a) η) ≤ t) ↔
      ∀ a, val_lt_lem_294 v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n) ((D.abelianHeightsDef_4 ν).p a) ≤ t := by
    have lin (a) (c : Fin (dim S.g 2) → k) : mvpoly_poly_eq_lem_28 D.X D.b (D.u a) (∑ i, c i • D.G ν 2 i) = ∑ i, c i * (D.abelianHeightsDef_4 ν).p a i := by
      rw [← hξ _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 (bas 2 m1) i)), map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hξ _ _ (LinearRecurrenceNs4.convex_measure_mem_lem_12 (bas 2 m1) i)]; rfl
    have o := (core_arithmetic_eq_lem_17194.val_fld_5158 k _ _ v _ _ core_arithmetic_eq_lem_15176 c1).2 c2
    refine ⟨fun h a => (o _ t ht).mp fun c hc => lin a c ▸ h _ ((matrix_linear_eq_lem_12938 _).mpr ⟨c, hc, rfl⟩) a, fun h η hη a => ?_⟩
    obtain ⟨c, hc, rfl⟩ := (matrix_linear_eq_lem_12938 η).mp hη
    exact lin a c ▸ (o _ t ht).mpr (h a) c hc
  have linear_recurrence_eq_lem_486 := (key _ m1).1
  have linear_recurrence_eq_lem_500 := (key _ log_sum_prod_exists_lem).1
  have linear_recurrence_eq_lem_320 := (key _ abelian_heights_eq_lem_2914).1
  have linear_recurrence_eq_lem_844 := (key _ val_fld_1812).1
  have linear_recurrence_eq_lem_372 := (key _ val_fld_5106).1
  have zmod_exists_lem_60 {a₁ a₂ a₃ a₄ a₅ : ℝ} (h₁ : 1 ≤ a₁) (h₂ : 1 ≤ a₂) (h₃ : 1 ≤ a₃) (h₄ : 1 ≤ a₄) (h₅ : 1 ≤ a₅) :
      a₁ ≤ a₁ * (a₂ * a₃ * (a₄ * a₅)) := le_mul_of_one_le_right (by linarith)
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h₂ h₃) (one_le_mul_of_one_le_of_one_le h₄ h₅))
  have t0 : (0 : ℝ) < max 1 (⨆ a, val_lt_lem_294 v ((D.abelianHeightsDef_4 ν).IsSubmoduleAbsExistsPred66 n) ((D.abelianHeightsDef_4 ν).artinGaloisDef_1142 v n) ((D.abelianHeightsDef_4 ν).p a)) :=
    lt_max_of_lt_left one_pos
  refine ⟨e ▸ Real.log_nonneg (by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372]), Real.log_nonneg (le_max_left _ _),
    fun δ hδ => ⟨(hD.cell ν).1, fun w hw => (key w hw).2.1 _ (le_trans ?_ (Real.exp_le_exp.mpr hδ)),
    (op _ (Real.exp_pos _).le).mpr fun a => ?_⟩, fun θ hθ h => ⟨?_, ?_⟩⟩
  · rw [e, Real.exp_log (by positivity)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    exacts [by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372], by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372], by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372],
      by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_372], by linarith [zmod_exists_lem_60 linear_recurrence_eq_lem_372 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_486]]
  · rw [PolynomialRingsNs50.matrixLinearDef_20, Real.exp_log t0]
    exact le_max_of_le_right (le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl)
  · rw [e, (key _ m1).2.2 (h.sum_ne_zero_of_abs_lem _ m1), (key _ log_sum_prod_exists_lem).2.2 (h.sum_ne_zero_of_abs_lem _ log_sum_prod_exists_lem), (key _ abelian_heights_eq_lem_2914).2.2 (h.sum_ne_zero_of_abs_lem _ abelian_heights_eq_lem_2914),
      (key _ val_fld_1812).2.2 (h.sum_ne_zero_of_abs_lem _ val_fld_1812), (key _ val_fld_5106).2.2 (h.sum_ne_zero_of_abs_lem _ val_fld_5106)]
    simp
  · rw [PolynomialRingsNs50.matrixLinearDef_20, Real.log_le_iff_le_exp t0]
    exact max_le (Real.one_le_exp hθ) (Real.iSup_le ((op _ (Real.exp_pos _).le).mp h.op) (Real.exp_pos _).le)

end Arithmetic2.Parshin.Data2.ArtinGaloisNs1314
