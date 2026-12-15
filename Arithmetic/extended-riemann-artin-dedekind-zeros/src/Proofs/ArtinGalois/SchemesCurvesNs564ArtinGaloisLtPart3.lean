module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ConvexMeasureEq
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisEqPart4
public import Proofs.ArtinGalois.ArtinGaloisNs124ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs124ArtinGaloisLtPart2
public import Proofs.ArtinGalois.ArtinGaloisNs124ArtinGaloisLt
public import Proofs.ArtinGalois.ArtinGaloisNs124CardLe208

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1552

open Classical in
def IsArtinGaloisLtPred46 (τ : L ≃ₐ[ℚ] L) (i F : ℕ) : ConvexMeasureNs1294 L :=
  fun τ' j k => if τ' = τ ∧ j = i ∧ k < F then 1 else 0

theorem artin_galois_lt_lem_664 (τ : L ≃ₐ[ℚ] L) (i F k : ℕ) :
    ((IsArtinGaloisLtPred46 τ i F τ i k : ℝ≥0) : ℝ) = if k < F then 1 else 0 := by
  unfold IsArtinGaloisLtPred46
  by_cases hk : k < F <;> simp [hk]

theorem artin_galois_eq_lem_6324 (E : SchemesCurvesNs564 L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) :
    E.convex_measure_ne_zero_lem_166 (IsArtinGaloisLtPred46 τ i F) = E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i F) := by
  funext τ' k μ
  simp only [convex_measure_ne_zero_lem_166, IsSubmoduleIffPred, IsArtinGaloisLtPred46, artinGaloisDef_1080]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : τ' = τ ∧ j = i
  · obtain ⟨rfl, rfl⟩ := h
    by_cases hk : k < F <;> simp [hk]
  · have h' : ¬ (τ' = τ ∧ j = i ∧ k < F) := fun h'' => h ⟨h''.1, h''.2.1⟩
    simp [h, h']

theorem sum_le_lem_1398 {ι : Type*} (S : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ x ∈ S, g x ≤ n)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, g x ≠ 0 → g y ≠ 0 → x = y) : ∑ x ∈ S, g x ≤ n := by
  by_cases h : ∃ x ∈ S, g x ≠ 0
  · obtain ⟨x, hx, hgx⟩ := h
    rw [Finset.sum_eq_single_of_mem x hx fun y hy hyx => by
      by_contra hgy
      exact hyx (h1 y hy x hx hgy hgx)]
    exact hg x hx
  · push_neg at h
    rw [Finset.sum_eq_zero h]
    exact Nat.zero_le _

theorem sum_mem_lem_14 (r : ℝ) (F : ℕ) :
    ∑ i ∈ Finset.range F, (r - i) = r * F - (F : ℝ) * ((F : ℝ) - 1) / 2 := by
  induction F with
  | zero => simp
  | succ F ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem artin_galois_eq_lem_420 (E : SchemesCurvesNs564 L) {m r q : ℕ} (h : E.IsArtinGaloisLePred72 m r q) : E.SchemesCurvesNs40 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have h_le_hyp_814 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have h_le_hyp_12376 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast h_le_hyp_814
  refine ⟨?_, ?_, h3⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · calc E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.sc.Y ^ m * (E.Υ : ℝ) ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_12376 (by norm_num)) hY
        _ ≤ q := h1
    · have h0 : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hY.le (pow_nonneg (by linarith) 2)
      exact h0.trans (Nat.cast_nonneg q)
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ r * E.Υ ^ 4 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_814 (by norm_num))
      _ ≤ q := h2

end ArtinGaloisNs1552

open ArtinGaloisNs1552 ArtinGaloisNs124

theorem artin_galois_ne_zero_lem_844 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (n r q : ℕ) [NeZero q] (f : ArtinGaloisNs950 L) (t : ℝ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ n → n ≤ r → (r : ℝ) ≤ E.Z → (∀ τ j, f τ j ≤ n) →
      (∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.CoreArithmeticNs2718 → y.2 < E.CoreArithmeticNs2718 → f x.1 x.2 ≠ 0 → f y.1 y.2 ≠ 0 →
        E.IsLogExpLePred8 x = E.IsLogExpLePred8 y → x = y) →
      (∀ τ j, j < E.CoreArithmeticNs2718 → f τ j ≠ 0 → (r : ℝ) * E.expDef_24 j ≤ t) → t ≤ E.g.β * E.Z →
      E.ArtinGaloisNs1154 n (E.IsSubmoduleIffPred f) q → E.IsArtinGaloisLePred72 n r q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      ∑ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
          E.artinGaloisDef_610 * E.expDef_24 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred f) q X) (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) := by
  intro k
  obtain ⟨k', c1, hc1⟩ := convex_measure_eq_lem_1400 hH (k + 3)
  obtain ⟨c2, norm_le_lem_26⟩ := artin_galois_le_lem_806 hH k'
  obtain ⟨matrix_linear_eq_lem_12938, hc3⟩ := sum_ne_zero_lem_48 hH (k + 1)
  obtain ⟨combinatoricsGraphDef_634, h_eq_hyp_1426⟩ := artin_galois_eq_zero_lem_212 (L := L)
  refine ⟨max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634), ?_⟩
  intro E hE n r q _ f t X hn hnr h_lin_indep_hyp_70 matrix_eq_lem_224 matrix_linear_le_lem_796 polynomial_rings_le_of_mvpoly_poly_lem_152 ht h_eq_hyp_5914 h_step_hyp_57970 h_le_hyp_1200 hX
  classical
  have val_fld_2826 : E.ConvexMeasureSitesNs2 c1 := hE.mono (by omega)
  have val_fld_1674 : E.ConvexMeasureSitesNs2 c2 := hE.mono (by omega)
  have val_fld_2138 : E.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 := hE.mono (by omega)
  have val_fld_2596 : E.ConvexMeasureSitesNs2 combinatoricsGraphDef_634 := hE.mono (by omega)
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have h_le_hyp_1136 : 0 ≤ E.g.β * E.Z := mul_nonneg hβ.le h_diff_hyp.le
  have h_le_hyp_7872 : r ≤ E.sc.n := by
    have := E.prop_fld_2272
    exact_mod_cast h_lin_indep_hyp_70.trans this
  have h_step_hyp_15810 : (n : ℝ) ≤ E.Z := (Nat.cast_le.mpr hnr).trans h_lin_indep_hyp_70
  have h_le_hyp_6420 : n ≤ E.sc.n := hnr.trans h_le_hyp_7872
  have hr1 : 1 ≤ r := hn.trans hnr
  have h_le_hyp_12142 : (r : ℝ) ≤ E.Z ^ 3 := h_lin_indep_hyp_70.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_eq_hyp_2352 := artin_galois_eq_lem_420 E h_step_hyp_57970
  have hmax : (max t 0).toNNReal = t.toNNReal := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_zero, Real.toNNReal_of_nonpos h]
  obtain ⟨hvol, hdist⟩ := h_eq_hyp_1426 E val_fld_2596 n r q (max t 0) X hn h_lin_indep_hyp_70 (le_max_right _ _) (max_le ht h_le_hyp_1136) h_step_hyp_57970 hX
  rw [hmax] at hvol hdist
  obtain ⟨f', hf'⟩ : ∃ f' : ArtinGaloisNs950 L, f' = fun τ j => if j < E.CoreArithmeticNs2718 then f τ j else 0 := ⟨_, rfl⟩
  have h_mem_hyp_1784 : E.IsSubmoduleIffPred f' = E.IsSubmoduleIffPred f := by
    funext τ k μ
    simp only [IsSubmoduleIffPred, hf']
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (Finset.mem_range.mp hj)]
  have h_le_hyp_13318 : ∀ τ j, f' τ j ≤ n := by
    intro τ j
    rw [hf']
    simp only
    split_ifs
    exacts [matrix_eq_lem_224 τ j, Nat.zero_le _]
  have h_ne_zero_hyp_824 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → x.2 < E.CoreArithmeticNs2718 ∧ f x.1 x.2 ≠ 0 := by
    intro x hx
    rw [hf'] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h, hx⟩
    · exact absurd rfl hx
  have h_submodule_mem_hyp_18 : ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f' x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 →
      E.IsLogExpLePred8 x = E.IsLogExpLePred8 y → x = y := by
    intro x y hx hy hxy
    obtain ⟨hx1, hx2⟩ := h_ne_zero_hyp_824 x hx
    obtain ⟨hy1, hy2⟩ := h_ne_zero_hyp_824 y hy
    exact matrix_linear_le_lem_796 x y hx1 hy1 hx2 hy2 hxy
  have h_eq_hyp_7156 : ∀ V, E.sumDef_312 f' V ≤ r := by
    intro V
    unfold sumDef_312
    refine (sum_le_lem_1398 _ _ n (fun x _ => h_le_hyp_13318 _ _) fun x hx y hy hfx hfy => ?_).trans hnr
    exact h_submodule_mem_hyp_18 x y hfx hfy (by rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h_step_hyp_10744 : E.ArtinGaloisNs1154 n (E.IsSubmoduleIffPred f') q := by
    rw [h_mem_hyp_1784]
    exact h_eq_hyp_5914
  have hsum := hc3 E val_fld_2138 n r q f' X (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) hn h_le_hyp_12142 h_le_hyp_13318 h_submodule_mem_hyp_18
    h_eq_hyp_7156 h_step_hyp_10744 h_eq_hyp_2352 hX hvol hdist
  rw [h_mem_hyp_1784] at hsum
  have he : ∀ τ, ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f' τ j))) q X) (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) =
      ∑ j ∈ Finset.range E.CoreArithmeticNs2718,
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f τ j))) q X) (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) := by
    intro τ
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf']
    simp only [if_pos (Finset.mem_range.mp hj)]
  simp only [he] at hsum
  have h_step_hyp_22144 : ∀ τ, ∀ j ∈ Finset.range E.CoreArithmeticNs2718,
      E.artinGaloisDef_610 * E.expDef_24 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) -
          E.g.β * (E.Z ^ (k + 3))⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ j (f τ j))) q X)
          (E.S.nu_2 (t.toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.tensor_liouville_le_lem_2 r X))) := by
    intro τ j hj
    have h_step_hyp_45132 := Finset.mem_range.mp hj
    have matrix_linear_eq_lem_5150 : 1 ≤ Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) E.g.val_fld_6058.le)
    have h_le_hyp_4022 : 0 ≤ E.expDef_24 j := mul_nonneg hβ.le (Real.exp_pos _).le
    have h_le_hyp_1772 : E.g.β / E.sc.T ≤ E.expDef_24 j := by
      have h1 : E.g.β / E.sc.T ≤ E.g.β := div_le_self hβ.le (by linarith [E.sc.artin_galois_le_lem_1846])
      have h2 : E.g.β * 1 ≤ E.g.β * Real.exp ((j : ℝ) * E.N₁ * E.g.η) :=
        mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 hβ.le
      unfold expDef_24
      linarith
    have prop_fld_1538 : (0 : ℝ) ≤ max t 0 := le_max_right _ _
    have h_step_hyp_15548 : t ≤ max t 0 := le_max_left _ _
    have h_step_hyp_47798 : max t 0 ≤ E.g.β * E.Z := max_le ht h_le_hyp_1136
    obtain ⟨σ, hσ⟩ : ∃ σ : ℕ → ℝ, σ = fun i => if i < r then max t 0 else 0 := ⟨_, rfl⟩
    obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, α = fun i =>
        if f τ j = 0 then 0 else if i < r then ((r : ℝ) - i) * E.expDef_24 j else 0 := ⟨_, rfl⟩
    have hanti : Antitone σ := by
      intro a b hab
      rw [hσ]
      simp only
      split_ifs <;> first | exact le_rfl | exact prop_fld_1538 | omega
    have h_step_hyp_2640 : ∀ i, σ i ≤ E.g.β * E.Z := by
      intro i
      rw [hσ]
      simp only
      split_ifs
      exacts [h_step_hyp_47798, h_le_hyp_1136]
    have h_le_hyp_11494 : ∀ i, r ≤ i → σ i = 0 := by
      intro i hi
      rw [hσ]
      simp only
      rw [if_neg (by omega)]
    have hα0 : ∀ i, r ≤ i → α i = 0 := by
      intro i hi
      rw [hα]
      simp only
      split_ifs <;> first | rfl | omega
    have h_le_hyp_12688 : ∀ i, α i ≤ σ i := by
      intro i
      rw [hα, hσ]
      simp only
      by_cases h0 : f τ j = 0
      · simp only [h0, ↓reduceIte]
        split_ifs
        exacts [prop_fld_1538, le_rfl]
      · by_cases hi : i < r
        · simp only [h0, hi, ↓reduceIte]
          have hl := polynomial_rings_le_of_mvpoly_poly_lem_152 τ j h_step_hyp_45132 h0
          have h3 : ((r : ℝ) - i) * E.expDef_24 j ≤ r * E.expDef_24 j :=
            mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) h_le_hyp_4022
          linarith
        · simp [h0, hi]
    have h_eq_hyp_126 : ∀ i, α i - α (i + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ α i - α (i + 1) ∧ α i - α (i + 1) ≤ E.expDef_24 j) := by
      intro i
      rw [hα]
      simp only
      by_cases h0 : f τ j = 0
      · left
        simp [h0]
      · by_cases hi1 : i + 1 < r
        · have hi : i < r := by omega
          simp only [h0, hi, hi1, ↓reduceIte]
          right
          have h4 : ((r : ℝ) - i) * E.expDef_24 j - ((r : ℝ) - ((i + 1 : ℕ) : ℝ)) * E.expDef_24 j =
              E.expDef_24 j := by
            push_cast
            ring
          rw [h4]
          exact ⟨h_le_hyp_1772, le_rfl⟩
        · by_cases hi : i < r
          · have hri : (r : ℝ) - i = 1 := by
              have h5 : r = i + 1 := by omega
              rw [h5]
              push_cast
              ring
            simp only [h0, hi, hi1, ↓reduceIte]
            right
            rw [hri, one_mul, sub_zero]
            exact ⟨h_le_hyp_1772, le_rfl⟩
          · have h_le_hyp_11778 : ¬ i + 1 < r := by omega
            simp only [h0, hi, h_le_hyp_11778, ↓reduceIte]
            left
            ring
    have complex_analytic_eq_lem_858 : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, artinGaloisDef_1080 τ j (f τ j) x.1 x.2 ≠ 0 → x = (τ, j) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [artinGaloisDef_1080]
      rw [if_neg]
      intro h
      exact hc (Prod.ext h.1 h.2)
    have h_step_hyp_2786 : E.ArtinGaloisNs1154 n (E.convex_measure_ne_zero_lem_166 (IsArtinGaloisLtPred46 τ j (f τ j))) q := by
      rw [artin_galois_eq_lem_6324]
      obtain ⟨h1, h2, h3, h4, h5⟩ := h_eq_hyp_5914
      exact ⟨h1, h2, h3, artin_galois_prop_lem_82 E h4 τ j, h5⟩
    have h_step_hyp_7410 : E.ArtinGaloisNs1166 n r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 (IsArtinGaloisLtPred46 τ j (f τ j))) := by
      refine norm_le_lem_26 E val_fld_1674 n r (IsArtinGaloisLtPred46 τ j (f τ j)) (artinGaloisDef_1080 τ j (f τ j)) hn h_step_hyp_15810 h_le_hyp_6420 h_le_hyp_12142 ?_ ?_ ?_ ?_
      · intro τ' j'
        simp only [artinGaloisDef_1080]
        split_ifs
        exacts [matrix_eq_lem_224 τ j, Nat.zero_le _]
      · rw [artin_galois_eq_lem_6324]
        exact artin_galois_prop_lem_82 E h_eq_hyp_5914.2.2.2.1 τ j
      · intro τ' j' μ
        exact (congrFun (congrFun (congrFun (artin_galois_eq_lem_6324 E τ j (f τ j)) τ') j') μ).le
      · intro V
        unfold sumDef_312
        refine sum_le_lem_1398 _ _ r (fun x _ => ?_) fun x _ y _ hx hy => (complex_analytic_eq_lem_858 x hx).trans (complex_analytic_eq_lem_858 y hy).symm
        simp only [artinGaloisDef_1080]
        split_ifs
        exacts [(matrix_eq_lem_224 τ j).trans hnr, Nat.zero_le _]
    have key := hc1 E val_fld_2826 n r r q σ α τ j (IsArtinGaloisLtPred46 τ j (f τ j)) X hn hnr le_rfl h_lin_indep_hyp_70 h_le_hyp_7872 h_step_hyp_45132 hanti
      h_step_hyp_2640 h_le_hyp_11494 hα0 h_le_hyp_12688 h_eq_hyp_126 h_step_hyp_2786 h_step_hyp_7410 h_eq_hyp_2352 h_le_hyp_1200 hX
    rw [artin_galois_eq_lem_6324, hσ, artin_galois_lt_lem_426 E hr1 t X] at key
    have zmodDef_48 : ∑ i ∈ Finset.range r, α i * ((IsArtinGaloisLtPred46 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
        E.expDef_24 j * ((r : ℝ) * f τ j - (f τ j : ℝ) * ((f τ j : ℝ) - 1) / 2) := by
      by_cases h0 : f τ j = 0
      · rw [hα]
        simp [h0]
      · have hfr : f τ j ≤ r := (matrix_eq_lem_224 τ j).trans hnr
        rw [← Finset.sum_range_add_sum_Ico _ hfr]
        have h1 : ∑ i ∈ Finset.range (f τ j), α i * ((IsArtinGaloisLtPred46 τ j (f τ j) τ j i : ℝ≥0) : ℝ) =
            ∑ i ∈ Finset.range (f τ j), ((r : ℝ) - i) * E.expDef_24 j := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' := Finset.mem_range.mp hi
          rw [hα, artin_galois_lt_lem_664]
          simp [h0, hi', show i < r by omega]
        have h2 : ∑ i ∈ Finset.Ico (f τ j) r, α i * ((IsArtinGaloisLtPred46 τ j (f τ j) τ j i : ℝ≥0) : ℝ) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi' := (Finset.mem_Ico.mp hi).1
          rw [artin_galois_lt_lem_664]
          simp [show ¬ i < f τ j by omega]
        rw [h1, h2, add_zero, ← Finset.sum_mul, sum_mem_lem_14]
        ring
    rw [zmodDef_48] at key
    linarith
  have h_eq_hyp_4528 := Finset.sum_le_sum fun τ (_ : τ ∈ Finset.univ) =>
    Finset.sum_le_sum fun j (hj : j ∈ Finset.range E.CoreArithmeticNs2718) => h_step_hyp_22144 τ j hj
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, Finset.card_univ,
    nsmul_eq_mul] at h_eq_hyp_4528
  have hcard := card_le_lem_208 E
  have hw : 0 ≤ E.g.β * (E.Z ^ (k + 3))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_diff_hyp.le _))
  have hw1 : 0 ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := mul_nonneg hβ.le (inv_nonneg.mpr (pow_nonneg h_diff_hyp.le _))
  have e1 : (E.Z ^ (k + 3))⁻¹ * E.Z ^ 2 = (E.Z ^ (k + 1))⁻¹ := by
    field_simp
    ring
  have e2 : (E.Z ^ (k + 1))⁻¹ * E.Z = (E.Z ^ k)⁻¹ := by
    field_simp
    ring
  have h_step_hyp_2420 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.CoreArithmeticNs2718 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) ≤
      E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.CoreArithmeticNs2718 * (E.g.β * (E.Z ^ (k + 3))⁻¹)) =
          ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.CoreArithmeticNs2718) * (E.g.β * (E.Z ^ (k + 3))⁻¹) := by ring
      _ ≤ E.Z ^ 2 * (E.g.β * (E.Z ^ (k + 3))⁻¹) := mul_le_mul_of_nonneg_right hcard hw
      _ = E.g.β * ((E.Z ^ (k + 3))⁻¹ * E.Z ^ 2) := by ring
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := by rw [e1]
  have h_lt_hyp_302 : 2 * (E.g.β * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [← e2]
    nlinarith [mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ E.Z by linarith) hw1]
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end

