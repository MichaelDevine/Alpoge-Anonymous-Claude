module

public import Proofs.ConvexMeasure.FullLinearRecurrenceExists
import Proofs.ConvexMeasure.ConvexMeasureNs1550ZmodEq310
import Proofs.ConvexMeasure.AnalyticZeroFreeLogExists22
import Proofs.CoreArithmetic.AnalyticZeroFreeCardLe90
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Full

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem log_le_lem_138 (ω : ConvexMeasureNs10) {a b : w.A.M.F} {S R B o : ℝ} (hS : 100 ≤ S) (hR : R ≤ S)
    (hB : B ≤ S) (hΛ : S ^ 10 ≤ ω.Λ) (ha : w.ConvexMeasureNs14 a R B o) (hb : w.ConvexMeasureNs14 b R B o) :
    w.ConvexMeasureNs14 (a ⊞₂ b) (R + R + 1 / S) (B + B + 10 ^ 4 * (R + R + 1) * Real.log S) (2 * o + 1 / S) ∧
      ω.ConvexMeasureNs2124 (1 / S) fun P => dist (w.A.primeDef_126 P (a ⊞₂ b)) (w.A.primeDef_126 P a ⊞₂ w.A.primeDef_126 P b) ≤ 4 * o + 2 / S := by
  obtain ⟨u, hu, hua⟩ := ha
  obtain ⟨v, core_arithmetic_eq_lem_15176, hvb⟩ := hb
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  obtain ⟨z, hz, h_diff_hyp_86, h_norm_sum_le_hyp_2⟩ := log_exists_lem_22 w.witt_subspace_eq_of_mvpoly_poly_lem_350 ω hS le_rfl hδ1 hR hR hB hB hΛ hu core_arithmetic_eq_lem_15176
  have prod_prop_lem : dist (u ⊞₂ v) (a ⊞₂ b) ≤ o + o := (convex_measure_eq_lem_7224 u v a b).trans (add_le_add hua hvb)
  have hd : dist z (a ⊞₂ b) ≤ 2 * o + 1 / S := by
    have := dist_triangle z (u ⊞₂ v) (a ⊞₂ b)
    linarith
  refine ⟨⟨z, hz, hd⟩, ConvexMeasureNs10.ConvexMeasureNs2124.mono ω h_norm_sum_le_hyp_2 le_rfl fun P _ hP => ?_⟩
  have h1 : dist (w.A.primeDef_126 P (a ⊞₂ b)) (w.A.primeDef_126 P z) ≤ 2 * o + 1 / S := by
    rw [dist_comm]; exact (w.core_arithmetic_le_of_prime_lem_46 P z (a ⊞₂ b)).trans hd
  have h2 : dist (w.A.primeDef_126 P u ⊞₂ w.A.primeDef_126 P v) (w.A.primeDef_126 P a ⊞₂ w.A.primeDef_126 P b) ≤ o + o :=
    (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add ((w.core_arithmetic_le_of_prime_lem_46 P u a).trans hua) ((w.core_arithmetic_le_of_prime_lem_46 P v b).trans hvb))
  have h3 := dist_triangle4 (w.A.primeDef_126 P (a ⊞₂ b)) (w.A.primeDef_126 P z) (w.A.primeDef_126 P u ⊞₂ w.A.primeDef_126 P v)
    (w.A.primeDef_126 P a ⊞₂ w.A.primeDef_126 P b)
  have e2 : 2 / S = 2 * (1 / S) := by ring
  linarith [hP.1]

private theorem convex_measure_lt_lem_266 {G Λ ε B : ℝ} (hG : 100 ≤ G) (hΛ : G ^ 1000 ≤ Λ) (hε : ε ≤ 1 / 10)
    (hB : B ≤ 3 * G ^ 30) :
    1 / 4 + ε + ε + ε + 1 / G ^ 30 + 1 / G ^ 30 +
      (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) < 1 := by
  have h_ne_zero_hyp_1506 : 0 < G := by linarith
  have val_fld_2938 : 1 ≤ G := by linarith
  have val_fld_4718 : (10000 : ℝ) ≤ G ^ 2 := by nlinarith
  have h_eq_hyp_1574 : (4000 : ℝ) ≤ G ^ 19 :=
    le_trans (by linarith) (val_fld_4718.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)))
  have h_step_hyp_13094 : 4000 * G ^ 11 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 11 * G ^ 19 := by ring
    rw [this]
    nlinarith [pow_pos h_ne_zero_hyp_1506 11]
  have e1 : 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) = 4000 * G ^ 11 := by
    rw [one_div, div_inv_eq_mul]
    ring
  have hnum : B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G)) ≤ 7 * G ^ 30 := by
    rw [e1]
    linarith
  have h_le_hyp_254 : 5600 * G ^ 37 ≤ G ^ 1000 := by
    have h2 : (5600 : ℝ) ≤ G ^ 963 :=
      le_trans (by linarith) (val_fld_4718.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)))
    have : G ^ 1000 = G ^ 37 * G ^ 963 := by ring
    rw [this]
    nlinarith [pow_pos h_ne_zero_hyp_1506 37]
  have h_le_hyp_6862 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have hden : 0 < 1 / (8 * G ^ 7) * Λ := by positivity
  have h_eq_hyp_7502 : (B + B + 2000 * G ^ 5 * (2 * G ^ 5 / (1 / G))) / (1 / (8 * G ^ 7) * Λ) ≤ 1 / 100 := by
    rw [div_le_iff₀ hden]
    have h1 : 1 / 100 * (1 / (8 * G ^ 7) * Λ) = Λ / (800 * G ^ 7) := by ring
    rw [h1, le_div_iff₀ (by positivity)]
    have h2 : 7 * G ^ 30 * (800 * G ^ 7) = 5600 * G ^ 37 := by ring
    linarith [mul_le_mul_of_nonneg_right hnum (by positivity : (0 : ℝ) ≤ 800 * G ^ 7)]
  have h_step_hyp_31806 : 1 / G ^ 30 ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [val_fld_4718.trans (pow_le_pow_right₀ val_fld_2938 (by norm_num) : G ^ 2 ≤ G ^ 30)]
  linarith

private theorem convex_measure_le_lem_304 {T G o : ℝ} (hT : (10 : ℝ) ^ 12 ≤ T) (h_step_hyp_47444 : T ≤ G) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    12 * o + 17 / G ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have val_fld_2864 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hs : (100 : ℝ) ≤ T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hT (show (0 : ℝ) ≤ 1 / 6 by norm_num)
    have e : ((10 : ℝ) ^ 12) ^ (1 / 6 : ℝ) = 100 := by
      rw [show ((10 : ℝ) ^ 12) = (100 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  set t := T ^ (-(1 / 3 : ℝ)) with ht
  have matrix_linear_exists_lem_1318 : 0 < t := Real.rpow_pos_of_pos val_fld_2864 _
  have h12 : T ^ (-(1 / 2 : ℝ)) = t * (T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [ht, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864]; norm_num
  have h1 : (T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hG : 1 / G ≤ t * (1 / 100) := by
    have hTi : T⁻¹ = t * (T ^ (2 / 3 : ℝ))⁻¹ := by
      rw [ht, ← Real.rpow_neg val_fld_2864.le, ← Real.rpow_add val_fld_2864, ← Real.rpow_neg_one]; norm_num
    have h23 : (100 : ℝ) ≤ T ^ (2 / 3 : ℝ) := by
      have : T ^ (2 / 3 : ℝ) = (T ^ (1 / 6 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
      rw [this]; nlinarith [pow_le_pow_left₀ (by norm_num) hs 4]
    have : 1 / G ≤ T⁻¹ := by
      rw [one_div]; exact inv_anti₀ val_fld_2864 h_step_hyp_47444
    rw [hTi] at this
    have h2 : (T ^ (2 / 3 : ℝ))⁻¹ ≤ 1 / 100 := by
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    nlinarith
  have ho' : o ≤ t * (1 / 100) := ho.trans (by rw [h12]; exact mul_le_mul_of_nonneg_left h1 matrix_linear_exists_lem_1318.le)
  rw [pow_one]
  have : 17 / G = 17 * (1 / G) := by ring
  rw [this]; nlinarith

theorem convex_measure_prop_of_prime_zmod_lem_58 {τ₁ τ₂ e : ℝ} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))}
    {yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h : IsLinearRecurrenceExistsPred2 sc τ₁ y yp e) (hτ : τ₂ ≤ τ₁) : IsLinearRecurrenceExistsPred2 sc τ₂ y yp e := by
  intro X hX
  exact ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (h X hX) le_rfl fun P _ hP E hE h_exp_le_hyp_114 => hP E hE fun α => (h_exp_le_hyp_114 α).trans hτ

theorem convex_measure_prop_of_log_card_lem_36 (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) {τ' : ℝ} (hτ : 0 < τ') (h_mem_hyp_4058 : τ' ≤ sc.τ)
    (h_cont_hyp_160 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (h_le_hyp_7830 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hΛ : sc.G ^ 1000 ≤ sc.ω.Λ)
    {ξ : ConvexMeasureNs1988 w (∀ α, ZMod (Q α))} {y : ConvexMeasureNs1988 w (∀ α, ZMod (q α))} {δ ε : ℝ} (hε : ε ≤ 1 / 10)
    {o : ℝ} (h_step_hyp_55278 : 0 ≤ o) (ho : o ≤ 1) (h_step_hyp_28618 : PolynomialRingsNs52.WittSubspaceNs42 ξ (sc.G ^ 4) (sc.G ^ 30) o)
    (hyR : PolynomialRingsNs52.WittSubspaceNs42 y (sc.G ^ 4) (sc.G ^ 30) o)
    {h_eq_hyp_5468 yp : ∀ P : Nat.Primes, (towerBound → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (h_mem_hyp_3544 : ∀ P, Eqv (h_eq_hyp_5468 P)) (h_submodule_mem_hyp_62 : ∀ P, Eqv (yp P)) (hξ : IsLinearRecurrenceExistsPred2 sc τ' ξ h_eq_hyp_5468 ε) (hy : IsLinearRecurrenceExistsPred2 sc τ' y yp ε)
    (hD : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P => IsConvexMeasureLePred118 δ (h_eq_hyp_5468 P) (yp P)) :
    Le IsZmodZmodEqPred20 ξ y (δ + 4 * ε + 20 * o + ConvexMeasureNs1482.tendstoDef sc 1) := by
  have hG : 100 ≤ sc.G := sc.artin_galois_le_lem_1846.trans sc.polynomial_rings_le_lem_1844
  have h_ne_zero_hyp_1506 : 0 < sc.G := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_hyp_14216 : (10 : ℝ) ^ 12 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846])
  have hS : (100 : ℝ) ≤ sc.G ^ 30 := hG.trans (le_self_pow₀ val_fld_2938 (by norm_num))
  have h_le_hyp_13130 : (sc.G ^ 30) ^ 10 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ val_fld_2938 (by norm_num)) hΛ
  have h_step_hyp_53540 : sc.G ^ 4 ≤ sc.G ^ 30 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have hτ1 : τ' ≤ 1 := by
    refine h_mem_hyp_4058.trans (le_trans sc.prop_fld_2020 (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le (by linarith [sc.artin_galois_le_lem_1846])) ?_))
    rw [div_le_one (by linarith [sc.artin_galois_le_lem_1846])]; linarith [sc.artin_galois_le_lem_1846]
  have hB₂ : sc.G ^ 30 + sc.G ^ 30 + 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
      3 * sc.G ^ 30 := by
    have diff_on_diff_exists_lem_8 : Real.log (sc.G ^ 30) ≤ 30 * sc.G := by
      rw [Real.log_pow]
      push_cast
      have := Real.log_le_sub_one_of_pos h_ne_zero_hyp_1506
      linarith
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (sc.G ^ 30) := Real.log_nonneg (one_le_pow₀ val_fld_2938)
    have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
    have hA : 10 ^ 4 * (sc.G ^ 4 + sc.G ^ 4 + 1) * Real.log (sc.G ^ 30) ≤
        10 ^ 4 * (3 * sc.G ^ 4) * (30 * sc.G) :=
      mul_le_mul (by linarith) diff_on_diff_exists_lem_8 h_ne_zero_hyp_608 (by positivity)
    have h3 : (100 : ℝ) ^ 3 ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) hG 3
    have h_le_hyp_6742 : (9 * 10 ^ 5 : ℝ) ≤ sc.G ^ 25 :=
      le_trans (by linarith [h3]) (pow_le_pow_right₀ val_fld_2938 (by norm_num : 3 ≤ 25))
    have h_le_hyp_10858 : 9 * 10 ^ 5 * sc.G ^ 5 ≤ sc.G ^ 30 := by
      have : sc.G ^ 30 = sc.G ^ 5 * sc.G ^ 25 := by ring
      rw [this]
      nlinarith [pow_pos h_ne_zero_hyp_1506 5]
    nlinarith
  refine ⟨fun d => ?_, fun A X h_log_hyp_334 => ?_⟩
  · have : (fun a : ∀ α, ZMod (Q α) => IsZmodZmodEqPred20 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) := by
      funext a; rfl
    rw [this]
    exact (Equiv.addRight _).bijective
  ·
    let sh : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (IsZmodZmodEqPred20 p.1 p.2, p.2)
        invFun := fun p => (p.1 - fun α => ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [IsZmodZmodEqPred20]) rfl }
    have h_step_hyp_430 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => IsZmodZmodEqPred20 (A o) (X o)) X) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_log_hyp_334 sh
    have hA : MatrixLinearNs1134 A := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_log_hyp_334
    have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_log_hyp_334
    have hAs : MatrixLinearNs1134 fun o => IsZmodZmodEqPred20 (A o) (X o) := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_430
    obtain ⟨hx, h_step_hyp_62116⟩ := log_le_lem_138 sc.ω hS h_step_hyp_53540 le_rfl h_le_hyp_13130 (h_step_hyp_28618 A hA) (hyR X hX)
    obtain ⟨hx', h_eq_hyp_1194⟩ := log_le_lem_138 sc.ω hS h_step_hyp_53540 le_rfl h_le_hyp_13130 (h_step_hyp_28618 _ hAs) (hyR X hX)
    have h1 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω hD (hξ A hA)
    have h2 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h1 (hξ _ hAs)
    have h3 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h2 (hy X hX)
    have h4 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h3 h_step_hyp_62116
    have core_arithmetic_eq_lem_7230 := ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω h4 h_eq_hyp_1194
    have h_step_hyp_26672 : sc.ω.ConvexMeasureNs2124 (1 / 4 + ε + ε + ε + 1 / sc.G ^ 30 + 1 / sc.G ^ 30) fun P =>
        dist (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X)) (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X)) ≤
          δ + 4 * ε + 8 * o + 4 / sc.G ^ 30 := by
      refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω core_arithmetic_eq_lem_7230 le_rfl fun P hP h => ?_
      obtain ⟨⟨⟨⟨⟨h_step_hyp_41426, hsA⟩, h_step_hyp_47816⟩, h_le_hyp_5052⟩, hr0⟩, hr1⟩ := h
      have h_step_hyp_49020 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.computable_exists_lem_38 P hP).2 _
      have hm : ∀ α, 10 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ τ' * q α := fun α => by
        push_cast; linarith [hq α]
      obtain ⟨E, E', h_step_hyp_336, h_step_hyp_8266, h_step_hyp_42726, h_log_sum_mem_hyp_16⟩ := ConvexMeasureNs1550.zmod_ne_lem_88 h_log_hyp_334 hτ1 hm hQ
      have h_step_hyp_57612 : MatrixLinearNs1134 E := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_step_hyp_336
      have h_step_hyp_49948 : MatrixLinearNs1134 E' := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 h_step_hyp_336
      let pl : (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) ≃
          (σ → ZMod ((P : ℕ) ^ sc.n)) × (σ → ZMod ((P : ℕ) ^ sc.n)) :=
        { toFun := fun p => (p.1 + p.2, p.2)
          invFun := fun p => (p.1 - p.2, p.2)
          left_inv := fun p => Prod.ext (by simp) rfl
          right_inv := fun p => Prod.ext (by simp) rfl }
      have h_surj_hyp_42 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => E o + E' o) E') := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_336 pl
      have h_mvpoly_poly_hyp_42 : MatrixLinearNs1134 fun o => E o + E' o := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 h_surj_hyp_42
      have d1 := hsA E h_step_hyp_57612 h_step_hyp_8266
      have d2 := h_le_hyp_5052 E' h_step_hyp_49948 h_step_hyp_42726
      have d3 := h_step_hyp_47816 (fun o => E o + E' o) h_mvpoly_poly_hyp_42 h_log_sum_mem_hyp_16
      have core_arithmetic_le_lem_3474 := h_step_hyp_41426 E E' h_step_hyp_336
      have artin_galois_eq_lem_276 : dist (w.A.primeDef_126 P (ξ.Y A) ⊞₂ w.A.primeDef_126 P (y.Y X))
          ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P E ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).convex_measure_eq_lem_510]; exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add d1 d2)
      have cont_sum_eq_lem_2 : dist (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) ⊞₂ w.A.primeDef_126 P (y.Y X))
          ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ ε + ε := by
        rw [(w.core P).convex_measure_eq_lem_510]; exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add d3 d2)
      have supp_coeff_eq_lem_16 : dist ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P E ⊞₂ yp P E'))
          ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P (fun o => E o + E' o) ⊞₂ yp P E')) ≤ δ := by
        rw [(w.core P).convex_measure_eq_lem_1636.dist_eq, dist_comm]; exact core_arithmetic_le_lem_3474
      have t1 := dist_triangle4 (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X)) (w.A.primeDef_126 P (ξ.Y A) ⊞₂ w.A.primeDef_126 P (y.Y X))
        ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P E ⊞₂ yp P E')) ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P (fun o => E o + E' o) ⊞₂ yp P E'))
      have h_eq_hyp_2740 := (dist_comm _ _).le.trans cont_sum_eq_lem_2
      have h_le_hyp_11036 := (dist_comm _ _).le.trans hr1
      have t2 := dist_triangle ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o))) ⊞₂ w.A.primeDef_126 P (y.Y X))
        (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X))
      have matrix_linear_le_lem_2088 := dist_triangle (w.A.primeDef_126 P (ξ.Y A ⊞₂ y.Y X))
        ((w.core P).convexMeasureDef_4 (h_eq_hyp_5468 P (fun o => E o + E' o) ⊞₂ yp P E'))
        (w.A.primeDef_126 P (ξ.Y (fun o => IsZmodZmodEqPred20 (A o) (X o)) ⊞₂ y.Y X))
      have e2 : 2 / sc.G ^ 30 = 2 * (1 / sc.G ^ 30) := by ring
      have matrix_linear_eq_lem_662 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
      linarith
    have val_fld_2704 : sc.G ^ 4 + sc.G ^ 4 + 1 / sc.G ^ 30 + 2 * (1 / sc.G) ≤ sc.G ^ 5 := by
      have h1 : 1 / sc.G ^ 30 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ val_fld_2938
      have h2 : 1 / sc.G ≤ 1 := by rw [div_le_one h_ne_zero_hyp_1506]; linarith
      have h3 : sc.G ^ 5 = sc.G ^ 4 * sc.G := by ring
      have h4 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ val_fld_2938
      rw [h3]
      nlinarith
    have key := w.sqrt_le_of_card_lem (δ := 1 / sc.G) (S := sc.G ^ 5) (K := 1 / (8 * sc.G ^ 7)) hx hx'
      (by positivity) val_fld_2704 val_fld_2704 (by positivity) sc.ω h_step_hyp_26672 (convex_measure_lt_lem_266 hG hΛ hε hB₂)
    have hsq : Real.sqrt (8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7))) = 1 / sc.G := by
      rw [show 8 * sc.G ^ 5 * (1 / (8 * sc.G ^ 7)) = (1 / sc.G) ^ 2 by field_simp <;> ring]
      exact Real.sqrt_sq (by positivity)
    have h_sum_hyp_8 := convex_measure_le_lem_304 h_step_hyp_14216 sc.polynomial_rings_le_lem_1844 (o := 0) (Real.rpow_nonneg (by linarith) _)
    have : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
    rw [hsq] at key
    rw [this]
    have h_step_hyp_45194 : 1 / sc.G ^ 30 ≤ 1 / sc.G := one_div_le_one_div_of_le h_ne_zero_hyp_1506 (le_self_pow₀ val_fld_2938 (by norm_num))
    have matrix_linear_eq_lem_662 : 4 / sc.G ^ 30 = 4 * (1 / sc.G ^ 30) := by ring
    have h_le_hyp_10626 : 17 / sc.G = 17 * (1 / sc.G) := by ring
    linarith

end ArtinDedekindLSeries.Full
