module

public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart16
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1232

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1808

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs32

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem convex_measure_le_lem_3788 (L : ℝ) : ∃ ω : ConvexMeasureNs10, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have h_le_hyp_1826 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have diff_on_diff_exists_lem_8 : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨ConvexMeasureNs10.mk {P} (fun Q => if Q = P then 1 else 0) Λ h_le_hyp_6862 ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact h_le_hyp_1826
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ h_le_hyp_6862, one_mul]
    exact diff_on_diff_exists_lem_8

private theorem log_exists_lem_18 (ω : ConvexMeasureNs10) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (h_le_hyp_11796 : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (h_abs_hyp_8 : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_lt_hyp_582 : 0 ≤ R₀ + 1 / S := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have h_le_hyp_5742 : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have h_le_hyp_10214 : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_lt_hyp_582
    have h_step_hyp_14410 : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_hyp_280
    obtain ⟨z', hz', hd', -⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS le_rfl hδ1 hRS (h_le_hyp_10214.trans h_le_hyp_11796) hBS
      (h_step_hyp_14410.trans h_abs_hyp_8) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ diff_on_diff_exists_lem_8; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (convex_measure_eq_lem_7224 _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem convex_measure_le_lem_3186 {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          convex_measure_eq_lem_7224 _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem convex_measure_eq_lem_1902 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    core_arithmetic_prop_lem_1546 s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem convex_measure_prop_of_card_lem_4 {sc : CoreArithmeticNs3364} (mvpoly_poly_supp_mem_lem_114 : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    PolynomialRingsNs52.WittSubspaceNs42 (ArtinDedekindLSeries.CoreArithmeticNs32.IsZmodPropPred18 ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨h_le_hyp_264, -, h_ideal_eq_hyp_18⟩ := mvpoly_poly_supp_mem_lem_114
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_step_hyp_17858
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_step_hyp_57466
  have val_fld_2864 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have core_arithmetic_exists_lem_758 : 0 ≤ k := Real.rpow_nonneg val_fld_2864.le _
  have h_mem_hyp_2734 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_le_hyp_13692 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
  have h_step_hyp_51584 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_le_hyp_264 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_le_hyp_264
  have schemes_curves_mem_lem_272 : 1 ≤ k := le_trans (by norm_num) h_step_hyp_51584
  have h_mem_hyp_2636 : k ≤ sc.T := by rw [h_mem_hyp_2734]; exact le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_step_hyp_47444 : sc.T ≤ G := sc.polynomial_rings_le_lem_1844
  have h_step_hyp_642 : k ≤ G := h_mem_hyp_2636.trans h_step_hyp_47444
  have val_fld_2938 : 1 ≤ G := schemes_curves_mem_lem_272.trans h_step_hyp_642
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_step_hyp_7040 : ∀ α, MatrixLinearNs1134 fun o => X o α := fun α => AnalyticZeroFree.convex_measure_prop_of_zmod_lem_206 (X := fun α o => X o α) hX α
  choose y hy h_step_hyp_37684 using fun α => (J α).approx _ (h_step_hyp_7040 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have h_eq_hyp_9468 : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.convex_measure_prop_lem_1232 (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (h_eq_hyp_9468 α) h_ne_zero_hyp_1506.le)
      (mul_le_mul_of_nonneg_right (h_eq_hyp_9468 α) h_ne_zero_hyp_1506.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [PlacedTensorLiouville.CoreArithmeticNs3666.tensor_liouville_eq_lem_858]
    exact mul_le_mul (h_eq_hyp_9468 α) (h_step_hyp_37684 α) dist_nonneg core_arithmetic_exists_lem_758
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have h_le_hyp_6414 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) h_step_hyp_51584 10
    rw [← pow_mul] at this; exact this
  have val_fld_4718 : G ≤ G ^ 2 := le_self_pow₀ val_fld_2938 two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ val_fld_2938 : (1 : ℝ) ≤ G ^ 2) (pow_nonneg core_arithmetic_exists_lem_758 10)
    rw [hS]; linarith
  have h_le_hyp_1344 : 100 ≤ S := le_trans (by norm_num) (h_le_hyp_6414.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have prop_fld_1244 : 0 ≤ 1 / S := by positivity
  have he0 := sc.polynomial_rings_lt_lem_40
  have h_le_hyp_7270 : sc.e * sc.T ≤ 1 := (le_div_iff₀ val_fld_2864).1 sc.tot_deg_le_lem_36
  have core_arithmetic_eq_lem_1694 : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
  have h_eq_hyp_5498 : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) h_step_hyp_51584 8
    rw [← pow_mul] at this; exact this
  have h_le_hyp_2760 : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right h_eq_hyp_5498 (pow_nonneg core_arithmetic_exists_lem_758 2)
    rw [e1]; linarith [pow_nonneg core_arithmetic_exists_lem_758 2]
  have h_le_hyp_1504 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have h_step_hyp_20874 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) h_step_hyp_51584 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h_step_hyp_20874 (pow_nonneg core_arithmetic_exists_lem_758 3)
    rw [e1]; linarith [pow_nonneg core_arithmetic_exists_lem_758 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_le_hyp_4418 : k ^ 5 ≤ sc.T := by rw [h_mem_hyp_2734]; exact pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
    have polynomial_rings_eq_lem_5740 : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_le_hyp_4418 he0.le
      rw [mul_comm sc.T] at this; linarith
    have h_step_hyp_26470 : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_5740 h_ne_zero_hyp_1506.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) h_step_hyp_26470 20
      _ ≤ sc.ω.Λ := sc.prop_fld_1558
  have h_le_hyp_10124 : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)) val_fld_4718 h_ne_zero_hyp_1506.le (pow_nonneg core_arithmetic_exists_lem_758 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le schemes_curves_mem_lem_272 val_fld_2938
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) core_arithmetic_exists_lem_758
      _ = 2 * k ^ 2 * G := by ring
  have h_step_hyp_23680 : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right h_le_hyp_2760 h_ne_zero_hyp_1506.le)
  have h_le_hyp_11796 : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    h_step_hyp_23680.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left val_fld_4718 (pow_nonneg core_arithmetic_exists_lem_758 10))
  have h_log_hyp_372 : Real.log S ≤ 12 * G := by
    have h_step_hyp_57512 : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ core_arithmetic_exists_lem_758 h_step_hyp_642 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 h_step_hyp_57512
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506]
  have h_log_le_hyp_998 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_exp_hyp_36 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ schemes_curves_mem_lem_272 two_ne_zero) h_ne_zero_hyp_1506.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ schemes_curves_mem_lem_272) val_fld_2938
    linarith
  have h_step_hyp_60686 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) h_log_hyp_372 h_log_le_hyp_998 (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ schemes_curves_mem_lem_272 two_ne_zero) val_fld_4718 h_ne_zero_hyp_1506.le (pow_nonneg core_arithmetic_exists_lem_758 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have h_abs_hyp_8 : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm h_step_hyp_60686 (by positivity) core_arithmetic_exists_lem_758
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_1504 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, h_diff_hyp_86⟩ := log_exists_lem_18 sc.ω h_le_hyp_1344 hΛ h_le_hyp_10124 h_le_hyp_10124 hRS hRS h_le_hyp_11796 h_abs_hyp_8 (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have h_step_hyp_42908 := convex_measure_le_lem_3186 (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz h_diff_hyp_86 h_step_hyp_42908
  have hY : (ArtinDedekindLSeries.CoreArithmeticNs32.IsZmodPropPred18 ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [h_le_hyp_13692]; exact h_step_hyp_23680
  · rw [h_le_hyp_13692]; exact h_abs_hyp_8
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add h_diff_hyp_86 h_step_hyp_42908).trans ?_)
    have h_le_hyp_13502 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := h_ideal_eq_hyp_18
      rw [Real.rpow_neg val_fld_2864.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have h_le_hyp_12366 : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h h_le_hyp_12366.le
        _ = 1 := inv_mul_cancel₀ h_le_hyp_12366.ne'
    have val_fld_5822 : 1 ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have h_le_hyp_14242 : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ val_fld_2864.le h_step_hyp_47444 2
      have h_step_hyp_44056 : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm h_le_hyp_14242 (by positivity) core_arithmetic_exists_lem_758
      have h_step_hyp_19120 : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ schemes_curves_mem_lem_272 (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (h_step_hyp_44056.trans h_step_hyp_19120) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have h_le_hyp_10140 : k ^ 2 ≤ sc.T := by rw [h_mem_hyp_2734]; exact pow_le_pow_right₀ schemes_curves_mem_lem_272 (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right h_le_hyp_10140 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ val_fld_5822 (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs1808

