module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEq
public import Proofs.ConvexMeasure.ConvexMeasureNs6PolyTotDeg
public import Proofs.ArtinGalois.ArtinGaloisNs3072ArtinGaloisLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1682

theorem witt_subspace_le_of_log_exp_lem {Z x : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) {κ : ℕ} (hx : x ≤ Z ^ κ) (j : ℕ) :
    x * (Z ^ (j + κ))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_diff_hyp : 0 < Z := lt_of_lt_of_le one_pos IsConvexMeasureExistsPred82
  have hp : 0 < Z ^ κ := pow_pos h_diff_hyp κ
  have hq : 0 < Z ^ j := pow_pos h_diff_hyp j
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

def core_arithmetic_prop_lem_2 {M : ℕ} (w : Fin M → ℝ≥0) (A : Finset (Fin M)) : Fin M → ℝ≥0 := fun j => if j ∈ A then w j else 0

theorem artin_galois_le_lem_1730 {M : ℕ} {w : Fin M → ℝ≥0} (hw : w ≤ 1) (A : Finset (Fin M)) : core_arithmetic_prop_lem_2 w A ≤ 1 := by
  intro j
  unfold core_arithmetic_prop_lem_2
  split_ifs
  · exact hw j
  · exact zero_le_one

theorem abs_exists_lem_98 {M : ℕ} (i : Fin M) : (Pi.single i 1 : Fin M → ℝ≥0) ≤ 1 := by
  intro j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem artin_galois_eq_zero_lem_372 {M : ℕ} (w : Fin M → ℝ≥0) {A : Finset (Fin M)} {k : Fin M} (hk : k ∉ A) : core_arithmetic_prop_lem_2 w A k = 0 := by
  simp [core_arithmetic_prop_lem_2, hk]

theorem artin_galois_eq_lem_9780 {E : SchemesCurvesNs564 L} (F : E.ArtinGaloisNs3050) (w : Fin F.M → ℝ≥0) (A : Finset (Fin F.M)) :
    ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) A = F.CoreArithmeticNs1612 (core_arithmetic_prop_lem_2 w A) := by
  unfold ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem ArtinGaloisNs3050.CoreArithmeticNs1612 core_arithmetic_prop_lem_2
  congr 1
  funext j
  split_ifs <;> simp

end ArtinGaloisNs1682

theorem sum_le_lem_742 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w w' : Fin F.M → ℝ≥0, w ≤ 1 → w' ≤ 1 →
      (∑ j, (w j : ℝ) * w' j) * F.combinatoricsGraphDef_36 ^ 2 - (E.Z ^ k)⁻¹ ≤ tensorLiouvilleDef_126 (F.CoreArithmeticNs1612 w) (F.CoreArithmeticNs1612 w') := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := artin_galois_eq_zero_lem_832 hH κ (k + κ + κ)
  obtain ⟨c₂, h₂⟩ := artin_galois_exists_lem_694 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w w' hw hw' => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have IsConvexMeasureExistsPred82 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  set e : ℝ := (E.Z ^ (k + κ + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have prop_fld_1538 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have hoff : ∀ i j : Fin F.M, i ≠ j → -e ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.coreArithmeticDef_926 i) := by
    intro i j hij
    have h := (h₁ E val_fld_2826 F hM (Pi.single i 1) j (ArtinGaloisNs1682.abs_exists_lem_98 i)
      (by simp [hij.symm])).2
    rwa [F.artin_galois_eq_lem_7368] at h
  have artin_galois_le_lem_3434 : ∀ j : Fin F.M, (w j : ℝ) * F.combinatoricsGraphDef_36 ^ 2 - F.M * e ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 w) := by
    intro j
    have hsum := ConvexMeasureNs6.sum_le_lem_294 Finset.univ (fun i => w i • F.coreArithmeticDef_926 i) (F.coreArithmeticDef_926 j)
    have h_abs_hyp_36 : ∀ i : Fin F.M, (if i = j then (w j : ℝ) * F.combinatoricsGraphDef_36 ^ 2 else 0) - e ≤ tensorLiouvilleDef_126 (F.coreArithmeticDef_926 j) (w i • F.coreArithmeticDef_926 i) := by
      intro i
      rw [convex_measure_eq_lem_5064]
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, convex_measure_eq_zero_lem_266, h₂ E val_fld_1674 F i]
        linarith
      · rw [if_neg hij]
        have h1 := hoff i j hij
        have hwi : (w i : ℝ) ≤ 1 := by exact_mod_cast hw i
        have h_step_hyp_28534 : (0 : ℝ) ≤ w i := (w i).2
        nlinarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h_abs_hyp_36 i
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact hs.trans hsum
  have hcol := ConvexMeasureNs6.sum_le_lem_294 Finset.univ (fun j => w' j • F.coreArithmeticDef_926 j) (F.CoreArithmeticNs1612 w)
  have h_le_hyp_6342 : ∀ j : Fin F.M, (w j : ℝ) * w' j * F.combinatoricsGraphDef_36 ^ 2 - F.M * e ≤ tensorLiouvilleDef_126 (F.CoreArithmeticNs1612 w) (w' j • F.coreArithmeticDef_926 j) := by
    intro j
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500]
    have h_eq_hyp_1886 : (w' j : ℝ) ≤ 1 := by exact_mod_cast hw' j
    have h_step_hyp_28784 : (0 : ℝ) ≤ w' j := (w' j).2
    have := artin_galois_le_lem_3434 j
    have h_exp_hyp_50 : 0 ≤ (F.M : ℝ) * e := mul_nonneg prop_fld_1538 he0
    nlinarith
  have det_eq_lem_132 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h_le_hyp_6342 j
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_mul] at det_eq_lem_132
  have hnum : (F.M : ℝ) * (F.M * e) ≤ (E.Z ^ k)⁻¹ :=
    (mul_le_mul_of_nonneg_left (ArtinGaloisNs1682.witt_subspace_le_of_log_exp_lem (by linarith) hM (k + κ)) prop_fld_1538).trans
      (ArtinGaloisNs1682.witt_subspace_le_of_log_exp_lem (by linarith) hM k)
  calc (∑ j, (w j : ℝ) * w' j) * F.combinatoricsGraphDef_36 ^ 2 - (E.Z ^ k)⁻¹
      ≤ (∑ j, (w j : ℝ) * w' j) * F.combinatoricsGraphDef_36 ^ 2 - F.M * (F.M * e) := by linarith
    _ ≤ tensorLiouvilleDef_126 (F.CoreArithmeticNs1612 w) (F.CoreArithmeticNs1612 w') := det_eq_lem_132.trans hcol

theorem sum_le_lem_594 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 → norm_integral_eq_of_measurable_lem (F.CoreArithmeticNs1612 w) ^ 2 ≤ (∑ j, (w j : ℝ) ^ 2) * F.combinatoricsGraphDef_36 ^ 2 + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := artin_galois_eq_zero_lem_832 hH κ (k + 1 + κ)
  obtain ⟨c₂, h₂⟩ := artin_galois_exists_lem_694 (L := L)
  refine ⟨max c₁ c₂, fun E hE F hM w hw => ?_⟩
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have IsConvexMeasureExistsPred82 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  set e : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with he
  have he0 : 0 ≤ e := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have prop_fld_1538 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : norm_integral_eq_of_measurable_lem (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) Finset.univ) ^ 2 ≤
      (∑ j ∈ Finset.univ, (w j : ℝ) ^ 2 * F.combinatoricsGraphDef_36 ^ 2) + ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * e) := by
    refine ConvexMeasureNs6.convex_measure_prop_lem_1704 Finset.univ (fun A => norm_integral_eq_of_measurable_lem (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) A) ^ 2 ≤
      (∑ j ∈ A, (w j : ℝ) ^ 2 * F.combinatoricsGraphDef_36 ^ 2) + (A.card : ℝ) * (2 * e)) ?_ ?_
    · simp [ConvexMeasureNs6.witt_subspace_eq_lem_2930]
    · intro A k' _ _ h_step_hyp_62032 coreArithmeticDef_2274 hQ
      show norm_integral_eq_of_measurable_lem (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) (insert k' A)) ^ 2 ≤
        (∑ j ∈ insert k' A, (w j : ℝ) ^ 2 * F.combinatoricsGraphDef_36 ^ 2) + ((insert k' A).card : ℝ) * (2 * e)
      rw [coreArithmeticDef_2274 _ (fun j => w j • F.coreArithmeticDef_926 j), convex_measure_le_lem_3988, Finset.sum_insert h_step_hyp_62032, Finset.card_insert_of_notMem h_step_hyp_62032,
        convex_measure_eq_lem_6884, h₂ E val_fld_1674 F k', convex_measure_eq_lem_1146, ArtinGaloisNs1682.artin_galois_eq_lem_9780]
      have ho := (h₁ E val_fld_2826 F hM (ArtinGaloisNs1682.core_arithmetic_prop_lem_2 w A) k' (ArtinGaloisNs1682.artin_galois_le_lem_1730 hw A)
        (ArtinGaloisNs1682.artin_galois_eq_zero_lem_372 w h_step_hyp_62032)).1
      have hr := ArtinGaloisNs3072.artin_galois_le_lem_3468 E.S (F.coreArithmeticDef_926 k') (F.CoreArithmeticNs1612 (ArtinGaloisNs1682.core_arithmetic_prop_lem_2 w A))
      rw [ArtinGaloisNs1682.artin_galois_eq_lem_9780] at hQ
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_le_hyp_5886 : (0 : ℝ) ≤ w k' := (w k').2
      have hip : (w k' : ℝ) * tensorLiouvilleDef_126 (F.coreArithmeticDef_926 k') (F.CoreArithmeticNs1612 (ArtinGaloisNs1682.core_arithmetic_prop_lem_2 w A)) ≤ e := by
        have := hr.trans ho
        nlinarith
      push_cast
      nlinarith
  rw [ConvexMeasureNs6.sum_le_lem_166] at key
  have hnum : (F.M : ℝ) * (2 * e) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := ArtinGaloisNs1682.witt_subspace_le_of_log_exp_lem (by linarith) hM (k + 1)
    have h2 := ArtinGaloisNs1682.artin_galois_le_lem_2304 IsConvexMeasureExistsPred82 k
    nlinarith
  rw [Finset.card_univ, Fintype.card_fin, ← Finset.sum_mul] at key
  exact key.trans (by linarith)

theorem artin_galois_le_lem_3488 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ w : Fin F.M → ℝ≥0, w ≤ 1 →
      dist (E.S.zmodZmodDef (F.CoreArithmeticNs1612 w)) (core_arithmetic_prop_lem_1546 Finset.univ fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := artin_galois_eq_zero_lem_832 hH κ (2 * (k + 1 + κ))
  refine ⟨c₁, fun E hE F hM w hw => ?_⟩
  have IsConvexMeasureExistsPred82 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  set t : ℝ := (E.Z ^ (k + 1 + κ))⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := inv_nonneg.2 (pow_nonneg (by linarith) _)
  have he : (E.Z ^ (2 * (k + 1 + κ)))⁻¹ = t ^ 2 := by rw [ht, pow_mul', inv_pow]
  have prop_fld_1538 : (0 : ℝ) ≤ F.M := Nat.cast_nonneg _
  have key : dist (E.S.zmodZmodDef (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) Finset.univ))
      (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) Finset.univ) ≤
      ((Finset.univ : Finset (Fin F.M)).card : ℝ) * (2 * t) := by
    refine ConvexMeasureNs6.convex_measure_prop_lem_1704 Finset.univ (fun A => dist (E.S.zmodZmodDef (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) A))
      (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) A) ≤ (A.card : ℝ) * (2 * t)) ?_ ?_
    · have hr0 : E.S.zmodZmodDef 0 = 0 := by
        have h0 := ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886 E.S 0 0
        simpa using h0
      simp [ConvexMeasureNs6.witt_subspace_eq_lem_2930, hr0]
    · intro A k' _ _ h_step_hyp_62032 coreArithmeticDef_2274 hQ
      show dist (E.S.zmodZmodDef (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • F.coreArithmeticDef_926 j) (insert k' A)))
        (ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) (insert k' A)) ≤ ((insert k' A).card : ℝ) * (2 * t)
      rw [coreArithmeticDef_2274 _ (fun j => w j • F.coreArithmeticDef_926 j), coreArithmeticDef_2274 _ (fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)), Finset.card_insert_of_notMem h_step_hyp_62032]
      rw [ArtinGaloisNs1682.artin_galois_eq_lem_9780] at hQ ⊢
      set P := F.CoreArithmeticNs1612 (ArtinGaloisNs1682.core_arithmetic_prop_lem_2 w A)
      set Q := ConvexMeasureNs6.poly_tot_deg_mem_of_mvpoly_lem Finset.univ (fun j => w j • E.S.zmodZmodDef (F.coreArithmeticDef_926 j)) A
      have ho := (h₁ E hE F hM (ArtinGaloisNs1682.core_arithmetic_prop_lem_2 w A) k' (ArtinGaloisNs1682.artin_galois_le_lem_1730 hw A)
        (ArtinGaloisNs1682.artin_galois_eq_zero_lem_372 w h_step_hyp_62032))
      rw [he] at ho
      have hwk : (w k' : ℝ) ≤ 1 := by exact_mod_cast hw k'
      have h_le_hyp_5886 : (0 : ℝ) ≤ w k' := (w k').2
      have hsq := ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_826 E.S (w k' • F.coreArithmeticDef_926 k') P
      rw [ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146] at hsq
      have core_arithmetic_eq_lem_3242 : dist (E.S.zmodZmodDef (w k' • F.coreArithmeticDef_926 k' ⊞₂ P)) (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k') ⊞₂ E.S.zmodZmodDef P) ≤ 2 * t := by
        have core_arithmetic_exists_lem_828 := dist_nonneg (x := E.S.zmodZmodDef (w k' • F.coreArithmeticDef_926 k' ⊞₂ P)) (y := w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k') ⊞₂ E.S.zmodZmodDef P)
        have hb : dist (E.S.zmodZmodDef (w k' • F.coreArithmeticDef_926 k' ⊞₂ P)) (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k') ⊞₂ E.S.zmodZmodDef P) ^ 2 ≤ (2 * t) ^ 2 := by
          have h3 : (w k' : ℝ) * tensorLiouvilleDef_126 (E.S.zmodZmodDef (F.coreArithmeticDef_926 k')) (E.S.zmodZmodDef P) - (w k') * tensorLiouvilleDef_126 (F.coreArithmeticDef_926 k') P ≤ 2 * t ^ 2 := by
            nlinarith [ho.1, ho.2]
          nlinarith
        nlinarith
      have has_deriv_eq_lem_62 := convex_measure_eq_lem_7224 (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k')) (E.S.zmodZmodDef P) (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k')) Q
      rw [dist_self, zero_add] at has_deriv_eq_lem_62
      have := dist_triangle (E.S.zmodZmodDef (w k' • F.coreArithmeticDef_926 k' ⊞₂ P)) (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k') ⊞₂ E.S.zmodZmodDef P)
        (w k' • E.S.zmodZmodDef (F.coreArithmeticDef_926 k') ⊞₂ Q)
      push_cast
      linarith
  rw [ConvexMeasureNs6.sum_le_lem_166, ConvexMeasureNs6.sum_le_lem_166, Finset.card_univ, Fintype.card_fin] at key
  have hnum : (F.M : ℝ) * (2 * t) ≤ (E.Z ^ k)⁻¹ := by
    have h1 := ArtinGaloisNs1682.witt_subspace_le_of_log_exp_lem (by linarith) hM (k + 1)
    have h2 := ArtinGaloisNs1682.artin_galois_le_lem_2304 IsConvexMeasureExistsPred82 k
    nlinarith
  exact key.trans hnum

end ArtinDedekindLSeries.SchemesCurvesNs564

end
