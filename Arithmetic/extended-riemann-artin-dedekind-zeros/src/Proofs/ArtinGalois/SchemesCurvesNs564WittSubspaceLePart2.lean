module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart8
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564WittSubspaceLe
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2072

theorem witt_subspace_le_of_log_exp_lem {Z x : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff_hyp : 0 < Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  calc x * (Z ^ (j + κ))⁻¹ ≤ Z ^ κ * (Z ^ (j + κ))⁻¹ :=
        mul_le_mul_of_nonneg_right hx (inv_nonneg.2 (pow_pos h_diff_hyp _).le)
    _ = (Z ^ j)⁻¹ := by rw [pow_add]; field_simp

theorem artin_galois_le_lem_2304 {Z : ℝ} (IsConvexMeasureExistsPred82 : 2 ≤ Z) (j : ℕ) : 2 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff_hyp : 0 < Z := by linarith
  have hq : 0 < Z ^ j := pow_pos h_diff_hyp j
  rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  have : 2 * Z⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; exact IsConvexMeasureExistsPred82
  calc (Z ^ j)⁻¹ * (2 * Z⁻¹) ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left this (inv_nonneg.2 hq.le)
    _ = (Z ^ j)⁻¹ := mul_one _

def propIndicator {M : ℕ} (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then 1 else 0

theorem sum_exists_lem_228 {M : ℕ} (A : Finset (Fin M)) : propIndicator A ≤ 1 := by
  intro j
  unfold propIndicator
  split_ifs
  · exact le_rfl
  · exact zero_le_one

theorem abs_exists_lem_98 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem inv_le_one' {M : ℕ} : (fun _ : Fin M => (M : ℝ≥0)⁻¹) ≤ 1 := by
  intro j
  exact inv_le_one_of_one_le₀ (by exact_mod_cast j.pos)

theorem artin_galois_eq_lem_9780 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (A : Finset (Fin F.M)) :
    ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ F.coreArithmeticDef_926 A = F.CoreArithmeticNs1612 (propIndicator A) := by
  unfold ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem ArtinGaloisNs3050.CoreArithmeticNs1612 propIndicator
  congr 1
  funext j
  split_ifs <;> simp

theorem card_abs_sum_ne_zero_lem_2 {M : ℕ} (x : ℝ) : (∑ _j : Fin M, (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2) * x = x / M := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_inv,
    NNReal.coe_natCast]
  rcases Nat.eq_zero_or_pos M with h0 | h0
  · simp [h0]
  · have : (M : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
    field_simp

theorem sum_eq_lem_1216 {M : ℕ} (j : Fin M) :
    (∑ i : Fin M, ((Pi.single j 1 : Fin M → ℝ≥0) i : ℝ) * (((M : ℝ≥0)⁻¹ : ℝ≥0) : ℝ)) = (M : ℝ)⁻¹ := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

end ArtinGaloisNs2072

theorem sum_eq_zero_lem_170 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ n : E.S.X, E.S.convex_measure_eq_lem_7024 n = 0 → dist n Chain2.o ≤ E.A * E.Z ^ κ →
        ∑ j, E.S.b (F.coreArithmeticDef_926 j) n ≤ E.S.b F.C n + E.g.β * (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h₁⟩ := artin_galois_eq_zero_lem_784 (L := L) (κ + 1) (k + κ)
  obtain ⟨c₂, h₂⟩ := artin_galois_eq_zero_lem_832 hH κ (k' + 1)
  obtain ⟨c₃, h₃⟩ := artin_galois_eq_zero_lem_204 (L := L) κ
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM n core_arithmetic_le_lem_1142 hnd => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have val_fld_2138 : E.ConvexMeasureSitesNs2 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have IsConvexMeasureExistsPred82 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have prop_fld_1538 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hβ : 0 ≤ E.g.β := E.g.val_fld_5168.le
  set δ : ℝ := E.g.β * (E.Z ^ (k + κ))⁻¹ with hδ
  have h_step_hyp_410 : dist n Chain2.o ≤ E.A * E.Z ^ (κ + 1) :=
    hnd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_588 (Nat.le_succ κ)) (E.A).2)
  have polynomial_rings_eq_lem_496 : E.S.b 0 n = 0 := by
    have e := E.S.norm_iff_lem.convex_measure_eq_lem_1024 0 0 (0 : E.w.W.M.F) n
    rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, FilteredRingGrading.convex_measure_eq_lem_2798, NNReal.coe_zero, zero_mul] at e
    exact e
  have key : ∑ j ∈ Finset.univ, E.S.b (F.coreArithmeticDef_926 j) n ≤
      E.S.b (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ F.coreArithmeticDef_926 Finset.univ) n + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * δ := by
    refine ConvexMeasureNs6.convex_measure_prop_lem_1704 Finset.univ (fun A => ∑ j ∈ A, E.S.b (F.coreArithmeticDef_926 j) n ≤
      E.S.b (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ F.coreArithmeticDef_926 A) n + (A.card : ℝ) * δ) ?_ ?_
    · simp [ConvexMeasureNs6.witt_subspace_eq_lem_2930, polynomial_rings_eq_lem_496]
    · intro A k₀ _ _ h_step_hyp_62032 coreArithmeticDef_2274 hQ
      show ∑ j ∈ insert k₀ A, E.S.b (F.coreArithmeticDef_926 j) n ≤
        E.S.b (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ F.coreArithmeticDef_926 (insert k₀ A)) n + ((insert k₀ A).card : ℝ) * δ
      rw [coreArithmeticDef_2274 _ F.coreArithmeticDef_926, Finset.sum_insert h_step_hyp_62032, Finset.card_insert_of_notMem h_step_hyp_62032, ArtinGaloisNs2072.artin_galois_eq_lem_9780]
      rw [ArtinGaloisNs2072.artin_galois_eq_lem_9780] at hQ
      obtain ⟨-, h_step_hyp_56996, h_step_hyp_18182⟩ := h₃ E val_fld_2138 F hM (Pi.single k₀ 1) (ArtinGaloisNs2072.abs_exists_lem_98 k₀)
      rw [F.artin_galois_eq_lem_7368] at h_step_hyp_56996 h_step_hyp_18182
      obtain ⟨-, h_norm_sum_le_hyp_2, h_mem_hyp_3560⟩ := h₃ E val_fld_2138 F hM (ArtinGaloisNs2072.propIndicator A) (ArtinGaloisNs2072.sum_exists_lem_228 A)
      have ho := h₂ E val_fld_1674 F hM (ArtinGaloisNs2072.propIndicator A) k₀ (ArtinGaloisNs2072.sum_exists_lem_228 A) (by simp [ArtinGaloisNs2072.propIndicator, h_step_hyp_62032])
      have h_step_hyp_26672 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.coreArithmeticDef_926 k₀)) (E.S.zmodZmodDef (F.CoreArithmeticNs1612 (ArtinGaloisNs2072.propIndicator A))) - tensorLiouvilleDef_126 (F.coreArithmeticDef_926 k₀) (F.CoreArithmeticNs1612 (ArtinGaloisNs2072.propIndicator A)) ≤
          (E.Z ^ k')⁻¹ := by
        have := ArtinGaloisNs2072.artin_galois_le_lem_2304 IsConvexMeasureExistsPred82 k'
        linarith [ho.1, ho.2]
      have hs := h₁ E val_fld_2826 (F.coreArithmeticDef_926 k₀) (F.CoreArithmeticNs1612 (ArtinGaloisNs2072.propIndicator A)) n h_step_hyp_56996 h_norm_sum_le_hyp_2 h_step_hyp_18182 h_mem_hyp_3560 h_step_hyp_26672 core_arithmetic_le_lem_1142 h_step_hyp_410
      push_cast
      linarith
  rw [ConvexMeasureNs6.sum_le_lem_166, Finset.card_univ, Fintype.card_fin] at key
  have hC : core_arithmetic_prop_lem_1546 Finset.univ F.coreArithmeticDef_926 = F.C := rfl
  rw [hC] at key
  have hnum : (F.M : ℝ) * δ ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hδ, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ArtinGaloisNs2072.witt_subspace_le_of_log_exp_lem val_fld_588 hM k) hβ
  linarith

theorem artin_galois_le_lem_82 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      ∀ j : Fin F.M, dist (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782 ^ 2 ≤ F.artinGaloisDef_302 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := sum_le_lem_594 hH κ (k + 2)
  obtain ⟨c₂, h₂⟩ := sum_le_lem_742 hH κ (k + 2)
  obtain ⟨c₃, h₃⟩ := artin_galois_exists_lem_694 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM j => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have val_fld_2138 : E.ConvexMeasureSitesNs2 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have IsConvexMeasureExistsPred82 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hn := h₁ E val_fld_2826 F hM _ ArtinGaloisNs2072.inv_le_one'
  rw [F.artin_galois_eq_lem_3200, ArtinGaloisNs2072.card_abs_sum_ne_zero_lem_2] at hn
  have hi := h₂ E val_fld_1674 F hM (Pi.single j 1) _ (ArtinGaloisNs2072.abs_exists_lem_98 j) ArtinGaloisNs2072.inv_le_one'
  rw [F.artin_galois_eq_lem_7368, F.artin_galois_eq_lem_3200, ArtinGaloisNs2072.sum_eq_lem_1216] at hi
  have hd := abs_le_lem_16 (F.coreArithmeticDef_926 j) F.CoreArithmeticNs782
  rw [h₃ E val_fld_2138 F j] at hd
  have he : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have a := ArtinGaloisNs2072.artin_galois_le_lem_2304 IsConvexMeasureExistsPred82 (k + 1)
    have b := ArtinGaloisNs2072.artin_galois_le_lem_2304 IsConvexMeasureExistsPred82 k
    have c0 : 0 ≤ (E.Z ^ (k + 2))⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith) _)
    linarith
  have hρ : F.artinGaloisDef_302 = F.combinatoricsGraphDef_36 ^ 2 * (1 - (F.M : ℝ)⁻¹) := rfl
  rw [hρ]
  have log_height_le_lem_26 : F.combinatoricsGraphDef_36 ^ 2 / F.M = (F.M : ℝ)⁻¹ * F.combinatoricsGraphDef_36 ^ 2 := by rw [div_eq_inv_mul]
  rw [log_height_le_lem_26] at hn
  nlinarith

theorem artin_galois_le_lem_1406 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
      norm_integral_eq_of_measurable_lem F.CoreArithmeticNs782 ^ 2 ≤ F.combinatoricsGraphDef_36 ^ 2 / F.M + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := sum_le_lem_594 hH κ k
  refine ⟨c₁, fun E hE F hM => ?_⟩
  have hn := h₁ E hE F hM _ ArtinGaloisNs2072.inv_le_one'
  rwa [F.artin_galois_eq_lem_3200, ArtinGaloisNs2072.card_abs_sum_ne_zero_lem_2] at hn

end ArtinDedekindLSeries.SchemesCurvesNs564

end
