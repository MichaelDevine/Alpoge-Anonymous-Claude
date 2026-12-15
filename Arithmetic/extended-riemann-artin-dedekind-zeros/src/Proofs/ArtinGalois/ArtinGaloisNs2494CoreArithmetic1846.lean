module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ConvexMeasureEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs2494LogCardSum
public import Proofs.ConvexMeasure.ArtinGaloisNs2494ConvexMeasureLt
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1346

open Classical in
def coreArithmeticDef_1846 (E : SchemesCurvesNs564 L) (r : ℕ) : ArtinGaloisNs950 L := fun τ j => if j < E.CoreArithmeticNs2718 ∧ E.IsLogExpLePred8 (τ, j) = (τ, j) then r else 0

open Classical in
def IsArtinGaloisLePred88 (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : ArtinGaloisNs950 L := fun τ j => if (τ, j) = W then r else 0

theorem artin_galois_eq_lem_2696 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.CoreArithmeticNs2718 - E.m₁ ≤ j) (hj : j < E.CoreArithmeticNs2718) :
    E.IsLogExpLePred8 (τ, j) = (τ, j) := by
  have hk : (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.prop_fld_324; omega)
  show (E.MatrixLinearNs718⁻¹ ^ ((E.CoreArithmeticNs2718 - 1 - j) / E.m₁) * τ, j + (E.CoreArithmeticNs2718 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem artin_galois_le_lem_1136 (E : SchemesCurvesNs564 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred) :
    V.2 < E.CoreArithmeticNs2718 ∧ E.CoreArithmeticNs2718 - E.m₁ ≤ V.2 ∧ E.IsLogExpLePred8 V = V := by
  classical
  have hm := E.prop_fld_324
  simp only [SchemesCurvesNs564.IsSumProdNeZeroPred, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.CoreArithmeticNs2718 - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.CoreArithmeticNs2718 - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.IsLogExpLePred8 (τ', j')).2 < E.CoreArithmeticNs2718 := by
    show j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁ < E.CoreArithmeticNs2718
    omega
  have IsSumExistsPred28 : E.CoreArithmeticNs2718 - E.m₁ ≤ (E.IsLogExpLePred8 (τ', j')).2 := by
    show E.CoreArithmeticNs2718 - E.m₁ ≤ j' + (E.CoreArithmeticNs2718 - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, IsSumExistsPred28, artin_galois_eq_lem_2696 E _ IsSumExistsPred28 hlt⟩

theorem exp_le_lem_588 (E : SchemesCurvesNs564 L) {a b : ℕ} (h : a ≤ b) : E.expDef_24 a ≤ E.expDef_24 b := by
  unfold SchemesCurvesNs564.expDef_24
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.val_fld_5168.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.val_fld_6058.le

open Classical in
theorem inj_eq_lem_10 (E : SchemesCurvesNs564 L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.IsSumProdNeZeroPred)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := artin_galois_le_lem_1136 E hV
  simp only [SchemesCurvesNs564.matrixDef_392, SchemesCurvesNs564.IsArtinGaloisLtPred38]
  by_cases hx : (τ, j) = V
  · subst hx
    have h_eq_hyp_8490 : j < E.CoreArithmeticNs2718 := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨h_eq_hyp_8490, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem artin_galois_le_lem_3650 (E : SchemesCurvesNs564 L) {v : ConvexMeasureNs1294 L} {f : ArtinGaloisNs950 L} (core_arithmetic_eq_lem_15176 : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.convex_measure_ne_zero_lem_166 v τ k μ ≤ E.IsSubmoduleIffPred f τ k μ := by
  simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (core_arithmetic_eq_lem_15176 τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem artin_galois_le_lem_3764 (E : SchemesCurvesNs564 L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.sumDef_312 (coreArithmeticDef_1846 E r) V ≤ r := by
  classical
  unfold SchemesCurvesNs564.sumDef_312
  rw [Finset.sum_eq_single V]
  · simp only [coreArithmeticDef_1846]
    split_ifs <;> omega
  · intro b hb h_step_hyp_40382
    simp only [Finset.mem_filter] at hb
    simp only [coreArithmeticDef_1846]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact h_step_hyp_40382 (hfix.symm.trans hb.2)
  · intro hV
    simp only [coreArithmeticDef_1846]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem artin_galois_le_lem_268 (E : SchemesCurvesNs564 L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.sumDef_312 (IsArtinGaloisLePred88 W r) V ≤ r := by
  unfold SchemesCurvesNs564.sumDef_312
  simp only [IsArtinGaloisLePred88, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem artin_galois_eq_lem_420 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.IsArtinGaloisLePred72 m (2 * r) q) : E.SchemesCurvesNs40 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_hyp_11730 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_step_hyp_57772 : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right h_le_hyp_11730 (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have h_le_hyp_14954 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast h_step_hyp_57772
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left h_le_hyp_14954 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) h_step_hyp_57772
      _ ≤ q := h2

end ArtinGaloisNs1346

open ArtinGaloisNs1346 in
theorem sum_le_lem_4 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁)) →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := convex_measure_eq_lem_1400 hH (k + 4)
  obtain ⟨c₂, hR⟩ := artin_galois_le_lem_806 hH k'
  obtain ⟨c₃, hU⟩ := artin_galois_eq_zero_lem_842 hH (k + 2)
  obtain ⟨c₄, hN⟩ := log_card_sum_eq_zero_lem (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm h_mem_hyp_2948 hmn hanti h_step_hyp_31414 h_le_hyp_11494 core_arithmetic_exists_lem_630 polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_14174
    val_fld_1558 h_le_hyp_1200 hX => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (by omega)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (by omega)
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (by omega)
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (by omega)
  have hβ := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ h_diff_hyp).le
  have h_ne_zero_hyp_1938 : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ h_diff_hyp
  have h_ne_zero_hyp_1368 : (E.A : ℝ) ≠ 0 := h_ne_zero_hyp_1938.ne'
  have h_le_hyp_4830 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [h_le_hyp_11494 r le_rfl] at this
      exact this
    · rw [h_le_hyp_11494 j (by omega)]
  have h_lin_indep_hyp_70 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) h_mem_hyp_2948
  have h_le_hyp_12142 : (r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_hyp_70.trans (by nlinarith)
  have h_step_hyp_59220 : E.SchemesCurvesNs40 m r q := artin_galois_eq_lem_420 E val_fld_1558
  have h_mem_hyp_2898 : ∀ V ∈ E.IsSumProdNeZeroPred, E.artinGaloisDef_610 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) V)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := artin_galois_le_lem_1136 E hV
    have hi' : i < E.CoreArithmeticNs2718 := hi
    have h_step_hyp_56588 : E.CoreArithmeticNs2718 - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [inj_eq_lem_10 E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one h_ne_zero_hyp_1938).mpr (h_step_hyp_31414 k))
      · exact zero_le_one
    have h_step_hyp_30996 : ∀ τ' j k, E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [inj_eq_lem_10 E σ r hV, inj_eq_lem_10 E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) h_ne_zero_hyp_1938.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [inj_eq_lem_10 E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have h_eq_hyp_4564 := ConvexMeasureNs1238.convex_measure_prop_lem_1750 E hv1 h_step_hyp_30996 hvm
    have hvf : ∀ τ' j k, E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < IsArtinGaloisLePred88 (τ, i) r τ' j := by
      intro τ' j k h
      rw [inj_eq_lem_10 E σ r hV] at h
      split_ifs at h with hc
      · simp only [IsArtinGaloisLePred88]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have h_abs_mem_hyp_16 := hR E h_step_hyp_29610 m r _ (IsArtinGaloisLePred88 (τ, i) r) hm h_mem_hyp_2948 hmn h_le_hyp_12142
      (fun τ' j => by simp only [IsArtinGaloisLePred88]; split_ifs <;> omega) h_eq_hyp_4564
      (fun τ' j μ => artin_galois_le_lem_3650 E hv1 hvf τ' j μ) (fun V' => artin_galois_le_lem_268 E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.expDef_24 i) := by
      intro j
      by_cases hj : j < r
      · rcases core_arithmetic_exists_lem_630 j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (polynomial_rings_le_of_mvpoly_poly_lem_152 j).trans (exp_le_lem_588 E h_step_hyp_56588)⟩
      · left
        rw [h_le_hyp_11494 j (by omega), h_le_hyp_11494 (j + 1) (by omega), sub_zero]
    have hc := hC E h_step_hyp_23638 m m r q σ σ τ i _ X hm le_rfl hrm h_mem_hyp_2948 hmn hi' hanti
      (fun j => (h_step_hyp_31414 j).trans_eq hA) h_le_hyp_11494 h_le_hyp_11494 (fun _ => le_rfl) hst ⟨hm, hmn, h_mem_hyp_2948, h_eq_hyp_4564, h_step_hyp_14174⟩ h_abs_mem_hyp_16 h_step_hyp_59220
      h_le_hyp_1200 hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.matrixDef_392 (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [inj_eq_lem_10 E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (h_le_hyp_4830 j) h_ne_zero_hyp_1938.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.convex_measure_eq_lem_7024 (E.S.nu_2 (E.prodDef_2 σ r X)) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.prodDef_2 σ r X) (E.prodDef_2 σ r X)).2.1
  have h_sqrt_le_hyp_16 := hN E h_ne_zero_hyp_986 m r q σ X hanti h_step_hyp_31414 h_le_hyp_11494 h_step_hyp_14174 val_fld_1558 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos h_diff_hyp
    linarith
  have h_log_le_hyp_12 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have artin_galois_le_lem_914 : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (h_le_hyp_4830 j) (h_step_hyp_31414 j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h_lin_indep_hyp_70 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at h_sqrt_le_hyp_16
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd artin_galois_le_lem_914 hs0 h_diff_hyp.le
    have h_le_hyp_6160 : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have h_le_hyp_1730 : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le h_le_hyp_6160 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have h_card_le_hyp_46 : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have core_arithmetic_le_lem_1142 : 0 ≤ norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) := convex_measure_eq_zero_lem_728 _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.norm_iff_lem.abs_eq_zero_lem_38 (E.prodDef_2 σ r X)
    calc dist (E.S.nu_2 (E.prodDef_2 σ r X)) Chain2.o = norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X).matrix_linear_eq_lem_3254 := h0
      _ ≤ norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) := FilteredRingGrading.matrix_linear_le_lem_668 E.S.norm_iff_lem.convex_measure_eq_lem_1214 _
      _ ≤ E.A * E.Z ^ 2 := h_step_hyp_16176
  have h_le_hyp_10488 : ∀ τ j k, E.IsArtinGaloisLtPred38 (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => ConvexMeasureNs1238.convex_measure_le_lem_1258 E (σ := fun _ => σ) r (fun _ _ k => h_step_hyp_31414 k) τ j k
  have h_step_hyp_59108 : ∀ τ j k, E.IsArtinGaloisLtPred38 (fun _ => σ) r τ j (k + 1) ≤ E.IsArtinGaloisLtPred38 (fun _ => σ) r τ j k :=
    fun τ j k => ConvexMeasureNs1238.convex_measure_le_lem_1038 E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have h_eq_hyp_642 : ∀ τ j k, m ≤ k → E.IsArtinGaloisLtPred38 (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => ConvexMeasureNs1238.convex_measure_eq_zero_lem_206 E _ (by omega : r ≤ k) τ j
  have h_eq_hyp_268 := ConvexMeasureNs1238.convex_measure_prop_lem_1750 E h_le_hyp_10488 h_step_hyp_59108 h_eq_hyp_642
  have h_step_hyp_29952 : ∀ τ j k, E.IsArtinGaloisLtPred38 (fun _ => σ) r τ j k ≠ 0 → k < coreArithmeticDef_1846 E r τ j := by
    intro τ j k h
    simp only [SchemesCurvesNs564.IsArtinGaloisLtPred38] at h
    split_ifs at h with hc
    · simp only [coreArithmeticDef_1846]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have h_step_hyp_39754 := hU E h_eq_hyp_5152 m r q (E.IsArtinGaloisLtPred38 (fun _ => σ) r) (coreArithmeticDef_1846 E r) X (E.S.nu_2 (E.prodDef_2 σ r X)) hm h_mem_hyp_2948 hmn h_le_hyp_12142
    (fun τ j => by simp only [coreArithmeticDef_1846]; split_ifs <;> omega) h_eq_hyp_268
    (fun τ j μ => artin_galois_le_lem_3650 E h_le_hyp_10488 h_step_hyp_29952 τ j μ) (fun V => artin_galois_le_lem_3764 E r V) h_step_hyp_14174 h_step_hyp_59220 hX hvol hdist
  have h_step_hyp_47116 := Finset.sum_le_sum h_mem_hyp_2898
  rw [Finset.sum_const, nsmul_eq_mul] at h_step_hyp_47116
  have hsum : (E.IsSumProdNeZeroPred.card : ℝ) * (E.artinGaloisDef_610 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
    linarith
  clear hC hR hU hN h_mem_hyp_2898
  have supp_deg_mem_lem : E.S.b (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
    have h := E.S.norm_iff_lem.convex_measure_eq_lem_1024 E.A 0 (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred38 (fun _ => σ) r)) q X) (E.S.nu_2 (E.prodDef_2 σ r X))
    rw [FilteredRingGrading.convex_measure_eq_lem_2798] at h
    exact h
  have ht : (E.IsSumProdNeZeroPred.card : ℝ) ≤ E.Z ^ 2 := ArtinGaloisNs1624.card_le_lem_596 E
  have key : E.Z * ((E.IsSumProdNeZeroPred.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have h_step_hyp_61310 : E.Z * ((E.IsSumProdNeZeroPred.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.IsSumProdNeZeroPred.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have h_lt_hyp_1880 : E.Z ^ k ≠ 0 := pow_ne_zero _ h_diff_hyp.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [h_step_hyp_61310]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have h_eq_hyp_5980 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have h_sum_hyp_8 : (E.A : ℝ) * E.g.β * ((E.IsSumProdNeZeroPred.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [h_eq_hyp_5980, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have matrix_linear_le_lem_506 : (E.A : ℝ) * ((E.IsSumProdNeZeroPred.card : ℝ) * (E.artinGaloisDef_610 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.IsSumProdNeZeroPred.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.artinGaloisDef_610 * (E.IsSumProdNeZeroPred.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum h_ne_zero_hyp_1938.le
  rw [supp_deg_mem_lem]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs2494

end
