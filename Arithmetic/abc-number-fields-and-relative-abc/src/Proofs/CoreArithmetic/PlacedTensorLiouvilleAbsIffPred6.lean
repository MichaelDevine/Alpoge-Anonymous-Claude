module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleInjNormStruct
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpStruct20

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlaneR2} {e : CoreArithmeticNs2748 → Λ}

open Classical in
noncomputable def IsAbsIffPred6 (e : CoreArithmeticNs2748 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ IsTensorLiouvilleNePred4 e z.1 z.2}

theorem core_arithmetic_iff_lem_392 {p q : Λ} : (p, q) ∈ IsAbsIffPred6 e ↔ p ≠ q ∧ IsTensorLiouvilleNePred4 e p q := by simp [IsAbsIffPred6]

theorem core_arithmetic_ne_zero_lem_218 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) : (IsAbsIffPred6 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), core_arithmetic_iff_lem_392.2 ⟨fun h => ?_, tensor_liouville_eq_lem_74 he _ _⟩⟩
  simpa using inj_eq_lem_348 ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem core_arithmetic_prop_lem_498 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ f : LogPlacedTensorCost Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ IsAbsIffPred6 e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + ρ i * s ≤ f.val (core_arithmetic_eq_lem_4396 b id))
    (h : ∀ f : LogPlacedTensorCost Λ, f.IsTensorLiouvilleEqPred18 → (∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + ρ i ≤ f.val (core_arithmetic_eq_lem_4396 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (core_arithmetic_eq_lem_4396 x id) + f.val (core_arithmetic_eq_lem_4396 b id)) :
    CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 Q)) (tensorKronecker x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 (hx.1.tensorKronecker hb.1) (core_arithmetic_ne_zero_lem_108 hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (log_card_sum_le_lem_28 f e Q).trans ?_
  obtain ⟨s, hs, hd, zmodDef_48⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 f
  have hd' : ∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.tensor_liouville_eq_zero_lem_36, dist_self, mul_zero]
    · exact hd (p, q) (core_arithmetic_iff_lem_392.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_le_lem_1510 he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 x id), f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 b id)]
  have h1 := h (f.tensorLiouvilleDef_6 s⁻¹ (inv_nonneg.2 hs.le)) (LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 hf _ _)
    (fun p q hpq => by rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [LogPlacedTensorCost.tensor_liouville_le_lem_36, LogPlacedTensorCost.tensor_liouville_le_lem_36, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (zmodDef_48 i hi)
      field_simp
  simp only [LogPlacedTensorCost.tensor_liouville_le_lem_36, LogPlacedTensorCost.tensor_liouville_le_lem_176, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem log_le_lem_1198 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem exp_le_lem_170 {ι : Type} [Fintype ι] (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logCardSumDef) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).logCardSumDef := fun i => (l i).core_arithmetic_le_lem_844.tensor_liouville_le_lem_6
  have hS : 0 ≤ ∑ i, (l i).logCardSumDef := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).logCardSumDef + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).logCardSumDef + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).logCardSumDef + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem CardNormNormStruct (F : Flat) (hF : F.IsTensorLiouvilleEqPred18) (hF' : F.WittSubspaceNs908) {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanCrossFourSites l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardSumDef ≤ N →
        (∀ G : Flat, G.IsTensorLiouvilleEqPred18 → G.WittSubspaceNs908 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 (Fin w))) (tensorKronecker (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (core_arithmetic_eq_lem_4396 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_le_hyp_10646, h_step_hyp_49788⟩ := exp_le_lem_170 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := NormNormStruct F l hl hκ' h_step_hyp_49788
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := InjNormStruct hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => core_arithmetic_lt_lem_66 (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : LogPlacedTensorCost Λ) i, f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) = f.val (core_arithmetic_eq_lem_4396 (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have h_ne_zero_hyp_1496 : ℓ i₀ ≠ 0 := core_arithmetic_ne_zero_lem_100 (smul_ne_zero (hq' i₀) h₀) _
  have h_step_hyp_7670 : ∀ f : LogPlacedTensorCost Λ, f.val (core_arithmetic_eq_lem_4396 (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.matrix_linear_prop_lem_2592 _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, h_mem_hyp_4010⟩ := log_exp_card_exists_lem_6 (A := fun i _ => ∀ v, (l i).X v) (E := IsAbsIffPred6 e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.tensorLiouvilleDef_10 pos) (core_arithmetic_ne_zero_lem_218 he)
    (fun z hz => dist_pos.2 (hpos.ne (core_arithmetic_iff_lem_392.1 hz).1)) (fun z _ => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792])
    (fun i => (hint i).push _) h_ne_zero_hyp_1496
  obtain ⟨ϱ, h_lt_hyp_82⟩ := exists_nat_gt (2 * c / κ)
  have h_lt_hyp_1714 : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) h_lt_hyp_82
  rw [div_lt_iff₀ hκ] at h_lt_hyp_82
  set M := ∑ i, (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id)
  have hM : ∀ i, (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id)) (fun i _ => LogPlacedTensorCost.tensor_liouville_le_lem_6 _ _) (mem_univ i)
  have prop_fld_1538 : 0 ≤ M := (LogPlacedTensorCost.tensor_liouville_le_lem_6 _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have matrix_linear_exists_lem_1318 : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 h_lt_hyp_1714, by linarith,
    fun x N v hx hx0 hy hN h_step_hyp_16150 core_arithmetic_eq_lem_15176 => ?_⟩
  have val_fld_4070 : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := log_le_lem_1198 (mul_pos matrix_linear_exists_lem_1318 val_fld_4070)
  have h_le_hyp_3298 : 0 ≤ 2 * κ' * N := by positivity
  have h_card_hyp_180 : v ≤ N := by
    have := F.tensor_liouville_le_lem_90 (x.core_arithmetic_le_lem_844.mono h_step_hyp_16150) 0 zero_le_one fun u => by simpa [F.prop_fld_1792] using hy u
    linarith [core_arithmetic_eq_lem_15176 F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, h_step_hyp_32366, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le val_fld_4070.le (by linarith), fun _ => max_le⟩
  have h_le_hyp_10740 : ϱ * u ≤ ϱ * N := by gcongr
  have h_le_hyp_7928 : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have h_log_le_hyp_1084 : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le prop_fld_1538]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (LogPlacedTensorCost.tensor_liouville_le_lem_6 _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, polynomial_rings_eq_lem_496, hY, hbz, h_step_hyp_11026, nat_deg_eq_of_mvpoly_poly_lem_12⟩ := h_mem_hyp_4010 a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine core_arithmetic_prop_lem_498 he _ ⟨(hx.push _).tensorPower _, core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_100 hx0 _) _⟩ ⟨hb, polynomial_rings_eq_lem_496⟩ ℓ a _ nat_deg_eq_of_mvpoly_poly_lem_12
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (core_arithmetic_eq_lem_4396 x.T (π ∘ x.y)) := f.tensor_liouville_le_lem_6 _
    have h_le_hyp_12600 : 0 ≤ ϱ * f.val (core_arithmetic_eq_lem_4396 x.T (π ∘ x.y)) := by positivity
    have diff_on_diff_exists_lem_8 := Real.log_natCast_nonneg w
    have h_eq_hyp_1134 := mul_le_mul_of_nonneg_right (sum_le_lem_1510 (s := 1) he f zero_le_one (by simpa using hd)) diff_on_diff_exists_lem_8
    have hgauge := hfb i₀ h_ne_zero_hyp_1496
    rw [h_step_hyp_7670, h_step_hyp_7670] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy h_step_hyp_16150 core_arithmetic_eq_lem_15176 f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h diff_on_diff_exists_lem_8]
    ·
      have h' : (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id) + δ / 4 ≤ f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, LogPlacedTensorCost.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) h_lt_hyp_1714.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv h_lt_hyp_1714.le
    have h3 := mul_le_mul_of_nonneg_left h_le_hyp_10646 (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (core_arithmetic_eq_lem_4396 b pos) ≤ 32 * Real.log w - ϱ * u + c := h_step_hyp_11026
    linarith

end Liouville

end PlacedTensorLiouville
