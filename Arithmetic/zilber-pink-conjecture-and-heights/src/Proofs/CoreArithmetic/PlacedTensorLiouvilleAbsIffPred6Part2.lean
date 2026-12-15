module

public import Proofs.TensorLiouville.PlacedTensorLiouvilleInjNormStructPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleExpStruct20Part2

@[expose] public section

open Finset Filter Topology

namespace PlacedTensorLiouville

open CoreArithmeticNs552

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlaneR2} {e : CoreArithmeticNs2748 → Λ}

open Classical in
noncomputable def IsAbsIffPred6 (e : CoreArithmeticNs2748 → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ IsTensorLiouvilleNePred4 e z.1 z.2}

theorem core_arithmetic_iff_lem_392 {p q : Λ} : (p, q) ∈ IsAbsIffPred6 e ↔ p ≠ q ∧ IsTensorLiouvilleNePred4 e p q := by
  simp [IsAbsIffPred6]

theorem core_arithmetic_ne_zero_lem_218 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) : (IsAbsIffPred6 e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), core_arithmetic_iff_lem_392.2 ⟨fun h => ?_, tensor_liouville_eq_lem_74 he true true⟩⟩
  have := inj_eq_lem_348 ((he (0, true)).symm.trans ((congrArg pos h).trans (he (1, true))))
  simp at this

theorem core_arithmetic_prop_lem_498 (he : ∀ l, pos (e l) = euclideanCrossFourSites l) (Q : Type) [Fintype Q] [DecidableEq
    Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p)
        → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p,
        Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ f : LogPlacedTensorCost Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ IsAbsIffPred6 e, f.d z.1 z.2 ≤ s * dist (pos z.1)
        (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + ρ i * s ≤ f.val (core_arithmetic_eq_lem_4396 b id))
    (h : ∀ f : LogPlacedTensorCost Λ, f.IsTensorLiouvilleEqPred18 → (∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (core_arithmetic_eq_lem_4396 (ℓ i) id) + ρ i ≤ f.val (core_arithmetic_eq_lem_4396 b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (core_arithmetic_eq_lem_4396 x id) +
          f.val (core_arithmetic_eq_lem_4396 b id)) :
    CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 Q)) (tensorKronecker x b) := by
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  refine CoreArithmeticNs2010.core_arithmetic_prop_lem_2846 (hx.1.tensorKronecker hb.1) (core_arithmetic_ne_zero_lem_108 hx.2 hb.2) fun f hf => ?_
  rw [f.push', Function.id_comp, f.mul x b id hx.2 hb.2]
  refine (log_card_sum_le_lem_28 f e Q).trans ?_
  obtain ⟨s, hs, hd, core_arithmetic_eq_lem_15176⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 f
  have hd' : ∀ p q, IsTensorLiouvilleNePred4 e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    rcases eq_or_ne p q with rfl | coeff_ne_zero_of_val_lem
    · simp [f.tensor_liouville_eq_zero_lem_36]
    · exact hd (p, q) (core_arithmetic_iff_lem_392.2 ⟨coeff_ne_zero_of_val_lem, hpq⟩)
  have hL : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rcases hs.eq_or_lt with rfl | hs0
  · nlinarith [sum_le_lem_1510 he f le_rfl hd', f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 x id), f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 b id)]
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have key := h _ (hf.tensorLiouvilleDef_6 _ hsi)
    (fun p q hpq => by rw [LogPlacedTensorCost.tensor_liouville_le_lem_176, inv_mul_le_iff₀ hs0]; exact hd' p q hpq)
    fun i hi => by
      simp only [LogPlacedTensorCost.tensor_liouville_le_lem_36]
      linarith [mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_15176 i hi) hsi, mul_inv_cancel_right₀ hs0.ne' (ρ i)]
  simp only [LogPlacedTensorCost.tensor_liouville_le_lem_176, LogPlacedTensorCost.tensor_liouville_le_lem_36, ← mul_sum] at key
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 hs0)
  linarith

end

theorem log_le_lem_1198 {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 :=
    by
  have h1 : 1 < Real.exp y := by simpa using Real.exp_lt_exp.2 hy
  have hc := Nat.le_ceil (Real.exp y)
  have hc' : (⌈Real.exp y⌉₊ : ℝ) < Real.exp y + 1 := Nat.ceil_lt_add_one (Real.exp_pos y).le
  have hw : 0 < (⌈Real.exp y⌉₊ : ℝ) := by linarith
  refine ⟨⌈Real.exp y⌉₊, ?_, (Real.le_log_iff_exp_le hw).2 hc, ?_⟩
  · have : (1 : ℝ) < ⌈Real.exp y⌉₊ := by linarith
    exact Nat.succ_le_of_lt (by exact_mod_cast this)
  · rw [Real.log_le_iff_le_exp hw, Real.exp_add]
    nlinarith [Real.add_one_le_exp 1]

theorem exp_le_lem_170 {ι : Type} [Fintype ι] (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 <
    κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logCardSumDef) ≤ δ := by
  have hn : ∀ i, 0 ≤ (l i).logCardSumDef := fun i => sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have hS : 0 < 4 * (∑ i, (l i).logCardSumDef + 1) := by linarith [sum_nonneg fun i (_ : i ∈ univ) => hn i]
  obtain ⟨m, hm0, hm1, matrix_linear_eq_zero_lem_508⟩ : ∃ m : ℝ, 0 < m ∧ m ≤ κ / 4 ∧ m * (4 * (∑ i, (l i).logCardSumDef + 1)) ≤ δ :=
    ⟨_, by positivity, min_le_left _ _, (le_div_iff₀ hS).1 (min_le_right _ _)⟩
  refine ⟨m, hm0, by linarith, fun i => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (single_le_sum (fun j _ => hn j) (mem_univ i)) hm0.le]

theorem CardNormNormStruct (F : Flat) (hF : F.IsTensorLiouvilleEqPred18) (hF' : F.WittSubspaceNs908) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (l : ι → CoreArithmeticNs444 EuclideanPlaneR2) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l
        i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlaneR2) (e : CoreArithmeticNs2748 → Λ) (π : EuclideanPlaneR2 → Λ) (ϱ :
        ℕ) (B : ℝ),
      (∀ l, pos (e l) = euclideanCrossFourSites l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : CoreArithmeticNs444 EuclideanPlaneR2) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logCardSumDef ≤ N
          →
        (∀ G : Flat, G.IsTensorLiouvilleEqPred18 → G.WittSubspaceNs908 → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          CoreArithmeticNs2010 TensorLiouvilleNs156.tensorLiouvilleDef_2 (push e (coreArithmeticDef_1280 (Fin w))) (tensorKronecker (tensorPower ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (core_arithmetic_eq_lem_4396 b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', h_le_hyp_10646, h_step_hyp_49788⟩ := exp_le_lem_170 l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := NormNormStruct F l hl hκ' h_step_hyp_49788
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := InjNormStruct hκ'
  haveI : Nonempty Λ := ⟨e (0, true)⟩
  obtain ⟨ℓ, h_step_hyp_31084, h_step_hyp_7750, h_step_hyp_8132⟩ : ∃ ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ, (∀ i, Integral (ℓ i)) ∧
      (∀ i, (l i).T ≠ 0 → ℓ i ≠ 0) ∧
      ∀ (G : LogPlacedTensorCost Λ) i, G.val (core_arithmetic_eq_lem_4396 (ℓ i) id) = G.val (core_arithmetic_eq_lem_4396 (l i).T (π ∘ (l i).y)) := by
    choose q hq h_step_hyp_43328 using fun i => core_arithmetic_lt_lem_66 (l i).T
    have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
    refine ⟨fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T), fun i => (h_step_hyp_43328 i).push _,
      fun i hi => core_arithmetic_ne_zero_lem_100 (smul_ne_zero (hq' i) hi) _, fun G i => ?_⟩
    rw [G.push', Function.id_comp, G.smul (hq' i)]
  have h_eq_hyp_758 : ∀ i, (F.tensorLiouvilleDef_10 pos).val (core_arithmetic_eq_lem_4396 (ℓ i) id) = F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y)) :=
    fun i => h_step_hyp_8132 _ i
  obtain ⟨c, hc, h_mem_hyp_4010⟩ := log_exp_card_exists_lem_6 (F.tensorLiouvilleDef_10 pos)
    (core_arithmetic_ne_zero_lem_218 he) (len := fun z => dist (pos z.1) (pos z.2))
    (fun z hz => dist_pos.2 (hpos.ne (core_arithmetic_iff_lem_392.1 hz).1))
    (fun z _ => by rw [LogPlacedTensorCost.tensor_liouville_eq_lem_166, F.prop_fld_1792])
    h_step_hyp_31084 (h_step_hyp_7750 i₀ h₀)
  obtain ⟨ϱ, h_lt_hyp_82⟩ := exists_nat_gt (2 * c / κ)
  have h_lt_hyp_1714 : (0 : ℝ) < ϱ := (div_nonneg (by linarith) hκ.le).trans_lt h_lt_hyp_82
  have h_lt_hyp_1668 : 2 * c < ϱ * κ := (div_lt_iff₀ hκ).1 h_lt_hyp_82
  obtain ⟨M, h_le_hyp_9956⟩ := Finite.exists_le fun i => F.val (core_arithmetic_eq_lem_4396 (l i).T (pos ∘ π ∘ (l i).y))
  have prop_fld_1538 : 0 ≤ M := (F.tensor_liouville_le_lem_6 _).trans (h_le_hyp_9956 i₀)
  set α : ℝ := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 ≤ α := by rw [hα]; positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have h_le_hyp_11808 : 0 ≤ (ϱ : ℝ) / γ := by positivity
  have matrix_linear_exists_lem_1318 : 0 < t := by rw [ht]; linarith [mul_nonneg hα0 prop_fld_1538]
  have h_le_hyp_15204 : 0 ≤ c * (32 * (t + 1) + α + 1) := mul_nonneg hc (by linarith)
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ,
    ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1), he,
    fun p hp => (hπ p hp).1.trans (by linarith), by exact_mod_cast h_lt_hyp_1714, by linarith, ?_⟩
  intro x N v hxI hx0 hxy hN h_step_hyp_16150 core_arithmetic_eq_lem_15176
  have val_fld_4070 : 0 ≤ N := by linarith
  have h_card_hyp_180 : v ≤ N := (core_arithmetic_eq_lem_15176 F hF hF' fun i => by linarith).trans <| by
    simpa using F.tensor_liouville_le_lem_90 (x.core_arithmetic_le_lem_844.mono h_step_hyp_16150) 0 zero_le_one fun u => by
      rw [F.prop_fld_1792, dist_zero_left]; exact hxy u
  obtain ⟨w, core_arithmetic_exists_lem_718, hwl, hwu⟩ := log_le_lem_1198 (mul_pos matrix_linear_exists_lem_1318 (by linarith : 0 < N))
  have h_eq_hyp_1834 : t * N = ϱ * N / γ + ϱ * N + α * M * N := by rw [ht]; ring
  have h_log_le_hyp_1084 : (ϱ : ℝ) * N ≤ γ * Real.log w := by
    have h1 : (ϱ : ℝ) * N / γ ≤ Real.log w := by
      linarith [mul_nonneg (mul_nonneg hα0 prop_fld_1538) val_fld_4070, mul_nonneg h_lt_hyp_1714.le val_fld_4070]
    linarith [(div_le_iff₀ hγ).1 h1]
  set u := max 0 (v - 2 * κ' * N) with hu
  have hu1 : v - 2 * κ' * N ≤ u := hu ▸ le_max_right _ _
  have h_le_hyp_10740 : (ϱ : ℝ) * u ≤ ϱ * N :=
    mul_le_mul_of_nonneg_left (hu ▸ max_le val_fld_4070 (by linarith [mul_nonneg hκ'.le val_fld_4070])) h_lt_hyp_1714.le
  obtain ⟨a, polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ : ∃ a : ℕ, 4 * ϱ * N ≤ a * δ ∧ (a : ℝ) ≤ α * N := by
    refine ⟨⌈4 * ϱ * N / δ⌉₊, (div_le_iff₀ hδ).1 (Nat.le_ceil _), ?_⟩
    have : α * N = 4 * ϱ * N / δ + N := by rw [hα]; ring
    linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 4 * ϱ * N / δ)]
  set Γ := 32 * Real.log w - ϱ * u with hΓ
  obtain ⟨Y, _, b, h_eq_hyp_5670, polynomial_rings_eq_lem_496, h_eq_hyp_922, hbz, hbF, hbs⟩ := h_mem_hyp_4010 a Γ fun i => by
    rw [h_eq_hyp_758]
    linarith [mul_le_mul matrix_linear_eq_lem_2406 (h_le_hyp_9956 i) (F.tensor_liouville_le_lem_6 _) (mul_nonneg hα0 val_fld_4070),
      div_nonneg (mul_nonneg h_lt_hyp_1714.le val_fld_4070) hγ.le,
      mul_nonneg (mul_nonneg hα0 prop_fld_1538) val_fld_4070, mul_nonneg h_lt_hyp_1714.le val_fld_4070]
  have hB : c * (Γ + a + 1) ≤ (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have := mul_le_mul_of_nonneg_left (show Γ + a + 1 ≤ (32 * (t + 1) + α + 1) * N by
      linarith [mul_nonneg h_lt_hyp_1714.le (hu ▸ le_max_left _ _ : (0 : ℝ) ≤ u)]) hc
    linarith [mul_nonneg (add_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) matrix_linear_exists_lem_1318.le) val_fld_4070]
  haveI : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
  refine ⟨w, Y, inferInstance, b, core_arithmetic_exists_lem_718, h_eq_hyp_5670, core_arithmetic_prop_lem_498 he (Fin w)
    ⟨(hxI.push _).tensorPower _, core_arithmetic_ne_zero_lem_650 (core_arithmetic_ne_zero_lem_100 hx0 _) _⟩ ⟨h_eq_hyp_5670, polynomial_rings_eq_lem_496⟩ ℓ a
    _ hbs fun f hf hd h_step_hyp_17894 => ?_, h_eq_hyp_922.trans hB, fun z => (hbz z).trans (Real.exp_le_exp.2 hB),
    by linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ ϱ * Fintype.card Λ) val_fld_4070,
      mul_nonneg h_le_hyp_15204 val_fld_4070], ?_⟩
  · rw [Fintype.card_fin, f.pow, f.push', Function.id_comp]
    have hax := sum_le_lem_1510 he f zero_le_one (by simpa using hd)
    have hb := h_step_hyp_17894 i₀ (h_step_hyp_7750 i₀ h₀)
    rw [h_eq_hyp_758, F.matrix_linear_prop_lem_2592 _ _ fun u v => by rw [Subsingleton.elim u v]] at hb
    have hx := mul_nonneg h_lt_hyp_1714.le (f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 x.T (π ∘ x.y)))
    have h_eq_hyp_3498 : Γ ≤ f.val (core_arithmetic_eq_lem_4396 b id) := by
      linarith [mul_nonneg (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (f.tensor_liouville_le_lem_6 (core_arithmetic_eq_lem_4396 (ℓ i₀) id))]
    rcases hcases Λ pos e π he hπ x N v hxy h_step_hyp_16150 core_arithmetic_eq_lem_15176 f hf hd with h1 | ⟨i, hi⟩ | h3
    · linarith [mul_le_mul_of_nonneg_right h1 (Real.log_natCast_nonneg w)]
    · have hTi : (l i).T ≠ 0 := fun h => by rw [h, f.zero, F.zero] at hi; linarith
      have hi' := h_step_hyp_17894 i (h_step_hyp_7750 i hTi)
      rw [h_step_hyp_8132, h_eq_hyp_758] at hi'
      linarith [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg a : (0 : ℝ) ≤ a),
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
    · linarith [mul_le_mul_of_nonneg_left (hu ▸ max_le (f.tensor_liouville_le_lem_6 _) h3 : u ≤ _) h_lt_hyp_1714.le,
        mul_le_mul_of_nonneg_right hax (Real.log_natCast_nonneg w)]
  · rw [LogPlacedTensorCost.tensor_liouville_eq_lem_760, Function.comp_id] at hbF
    linarith [mul_le_mul_of_nonneg_left hu1 h_lt_hyp_1714.le, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith : κ' ≤ κ / 4) h_lt_hyp_1714.le) val_fld_4070,
      le_mul_of_one_le_right (mul_nonneg h_lt_hyp_1714.le hκ.le) hN]

end Liouville

end PlacedTensorLiouville
