module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs2336ZmodEq760
public import Proofs.ArtinGalois.ArtinGaloisNs1726MatrixLinearEq
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_prop_lem_902 {E : SchemesCurvesNs564 L} {m r : ℕ} {δ δ' : ℝ} {a : ConvexMeasureNs884 L} (hδ : δ ≤ δ')
    (h : E.IsArtinGaloisLePred38 m r δ a) : E.IsArtinGaloisLePred38 m r δ' a :=
  fun hs X H h_mvpoly_poly_ne_zero_hyp_8 => (h hs X H h_mvpoly_poly_ne_zero_hyp_8).trans hδ

private theorem convex_measure_prop_lem_1070 {E : SchemesCurvesNs564 L} {m r q : ℕ} (h : E.SchemesCurvesNs40 m r q) : E.SchemesCurvesNs40 m r E.top := by
  have hq : q ≤ E.top := by
    rcases h.2.2 with h3 | h3
    · have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      exact le_trans (Nat.le_mul_of_pos_right q h_le_hyp_814) h3
    · exact h3.le
  exact ⟨h.1.trans (by exact_mod_cast hq), h.2.1.trans hq, Or.inr rfl⟩

private theorem artin_galois_exists_lem_288 {Z : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) {k k' : ℕ} (h : k ≤ k') : (Z ^ k')⁻¹ ≤ (Z ^ k)⁻¹ :=
  inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82) _) (pow_le_pow_right₀ IsConvexMeasureExistsPred82 h)

theorem artin_galois_le_lem_2 : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (a : ConvexMeasureNs884 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ConvexMeasureNs884.ArtinGaloisNs2186 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsArtinGaloisLePred38 m r (E.Z ^ k')⁻¹ a → E.ArtinGaloisNs1166 m r (E.Z ^ k)⁻¹ a := by
  intro k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2336.artin_galois_ne_lem_80 (L := L) (k + 3)
  obtain ⟨k₂, c₂, h₂⟩ := ArtinGaloisNs2336.artin_galois_ne_lem_150 (L := L) (k + 3)
  refine ⟨max k₂ (k + 3), max c₁ c₂, ?_⟩
  intro E hE m r a hm h_mem_hyp_2948 hmn ha hr hT q q' _ _ X X' hq hq' hX hX' hres
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hτ : 0 < E.sc.τ := E.sc.core_arithmetic_lt_lem_244
  set ε : ℝ := (E.Z ^ (k + 3))⁻¹ with hε
  have hε0 : 0 ≤ ε := by positivity
  have hT₂ : E.IsArtinGaloisLePred38 m r (E.Z ^ k₂)⁻¹ a :=
    artin_galois_prop_lem_902 (artin_galois_exists_lem_288 val_fld_588 (le_max_left _ _)) hT
  have hT₃ : E.IsArtinGaloisLePred38 m r ε a := artin_galois_prop_lem_902 (artin_galois_exists_lem_288 val_fld_588 (le_max_right _ _)) hT
  have lift : ∀ (q₀ : ℕ) [NeZero q₀] (X₀ : towerBound → convexMeasureDef_696 E.w.D q₀), E.SchemesCurvesNs40 m r q₀ → MatrixLinearNs1134 X₀ →
      ∃ Y : towerBound → convexMeasureDef_696 E.w.D E.top, MatrixLinearNs1134 Y ∧ card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r X₀ o) ≤ E.sc.τ / 16 ∧
        dist (E.core_arithmetic_le_lem_14 a q₀ X₀) (E.core_arithmetic_le_lem_14 a E.top Y) ≤ ε := by
    intro q₀ _ X₀ hq₀ h_step_hyp_40824
    rcases hq₀.2.2 with hqt | hqt
    · exact h₂ E (hE.mono (le_max_right _ _)) m r a hm h_mem_hyp_2948 hmn ha hr hT₂ q₀ X₀ hq₀ hqt h_step_hyp_40824
    · subst hqt
      refine ⟨X₀, h_step_hyp_40824, ?_, ?_⟩
      · rw [ConvexMeasureNs506.abs_eq_zero_lem_78 (fun o h => h rfl)]
        positivity
      · exact le_of_eq_of_le (dist_eq_zero.mpr rfl) hε0
  obtain ⟨Y, hY, h_step_hyp_59806, h_tot_deg_le_hyp_96⟩ := lift q X hq hX
  obtain ⟨Y', hY', h_step_hyp_46010, h_diff_on_diff_hyp_38⟩ := lift q' X' hq' hX'
  have h_step_hyp_14118 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r Y' o) ≤ E.sc.τ / 4 := by
    have h12 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r X' o) ≤ E.sc.τ / 16 + E.sc.τ / 8 :=
      ConvexMeasureNs506.convex_measure_le_lem_1206 h_step_hyp_59806 hres (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2)))
    have h_eq_hyp_5674 : card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r Y o ≠ E.tensor_liouville_le_lem_2 r Y' o) ≤ (E.sc.τ / 16 + E.sc.τ / 8) + E.sc.τ / 16 :=
      ConvexMeasureNs506.convex_measure_le_lem_1206 h12 h_step_hyp_46010 (fun o h1 h2 h3 => h3 ((not_not.mp h1).trans (not_not.mp h2).symm))
    linarith
  have hmid := h₁ E (hE.mono (le_max_left _ _)) m r a hm h_mem_hyp_2948 hmn ha hr (convex_measure_prop_lem_1070 hq) ε hT₃ Y Y' hY hY' h_step_hyp_14118
  have h_lt_hyp_1880 : 5 * ε ≤ (E.Z ^ k)⁻¹ := by
    have h_le_hyp_14548 : (5 : ℝ) ≤ E.Z ^ 3 :=
      le_trans (by norm_num) (le_trans E.prop_fld_1142 (le_self_pow₀ val_fld_588 (by norm_num)))
    have hpos : 0 < E.Z ^ k := pow_pos (lt_of_lt_of_le one_pos val_fld_588) _
    rw [hε, pow_add, mul_inv, ← mul_assoc, mul_comm 5, mul_assoc]
    calc (E.Z ^ k)⁻¹ * (5 * (E.Z ^ 3)⁻¹) ≤ (E.Z ^ k)⁻¹ * 1 := by
          gcongr
          rw [mul_inv_le_iff₀ (by positivity)]
          linarith
      _ = (E.Z ^ k)⁻¹ := mul_one _
  calc dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a q' X')
      ≤ dist (E.core_arithmetic_le_lem_14 a q X) (E.core_arithmetic_le_lem_14 a E.top Y) + dist (E.core_arithmetic_le_lem_14 a E.top Y) (E.core_arithmetic_le_lem_14 a E.top Y') +
          dist (E.core_arithmetic_le_lem_14 a E.top Y') (E.core_arithmetic_le_lem_14 a q' X') := dist_triangle4 _ _ _ _
    _ ≤ ε + (2 * ε + ε) + ε := by
          rw [dist_comm (E.core_arithmetic_le_lem_14 a E.top Y')]
          gcongr
    _ = 5 * ε := by ring
    _ ≤ (E.Z ^ k)⁻¹ := h_lt_hyp_1880

end ArtinDedekindLSeries.SchemesCurvesNs564

end
