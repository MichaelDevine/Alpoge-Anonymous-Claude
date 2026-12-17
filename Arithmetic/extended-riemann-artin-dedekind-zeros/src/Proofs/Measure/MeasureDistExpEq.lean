module
public import Proofs.Measure.MeasureDistLogLe6
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureLogNnreal10
public import Proofs.Measure.MeasureIntegrableIntegralLe56
public import Proofs.Measure.MeasureIntegrableIntegralLe35
public import Proofs.Measure.MeasurePolyMatrixEq14
public import Proofs.Measure.MeasurePolyDet3
public import Proofs.Measure.MeasureIntegralPolyEq3
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasureIntegralFilterMem
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Finset.LogFinsetCardNonempty


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147.MeasureDistNs14

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

theorem nnreal_eq_lem_15 {A : aux_sym_279} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

theorem dist_le_lem_372 {A : aux_sym_279} {x u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : aux_sym_740 u (R / t)) (hud : dist u x ≤ o) :
    dist (aux_sym_10033.aux_decl_664 R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := aux_eq_lem_4943 A
  have aux_sym_3783 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R (t • x)) ≤ 1 := by
    have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos ((t • x).aux_decl_133 (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have c1 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [nnreal_eq_lem_15 ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have c2 : dist ((t • x).aux_decl_133 (R : ℝ≥0)) (t • x) ≤ 2 * (t * o) := by
    have h3 := dist_triangle ((t • x).aux_decl_133 (R : ℝ≥0)) (t • u) (t • x)
    linarith [dist_comm (t • u) (t • x)]
  have h3 := dist_triangle (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0)) (t • x)
  linarith [dist_comm (aux_sym_10033.aux_decl_664 R (t • x)) ((t • x).aux_decl_133 (R : ℝ≥0))]

theorem le_of_log_lem_32 {c : ℕ} (hc : 1 ≤ c) {sc : AuxStruct286} {g : aux_sym_6503} (hR : AuxNs1240 c sc g) {Θ : ℝ}
    (h_step_45884 : Real.log (g.β * sc.T) ≤ Θ) (h_step_55190 : sc.n * Real.log sc.Y ≤ Θ) : 2 ≤ Θ ∧ (sc.n : ℝ) ≤ Θ := by
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have hβ : sc.T ≤ g.β := by
    have h1 : sc.T ^ c ≤ g.β := hR.2.2.2.1
    have h2 : sc.T ≤ sc.T ^ c := by
      calc sc.T = sc.T ^ 1 := (pow_one _).symm
        _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    linarith
  have h_step_17974 : 100 * 100 ≤ g.β * sc.T := by nlinarith
  refine ⟨?_, ?_⟩
  · have h1 : (2 : ℝ) ≤ Real.log (g.β * sc.T) := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have he : Real.exp 2 ≤ 10000 := by
        have h0 := Real.exp_one_lt_d9
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        rw [h2]
        nlinarith [Real.exp_pos 1]
      linarith
    linarith
  · have h1 : (1 : ℝ) ≤ Real.log sc.Y := sc.log_le_lem_561
    have h2 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    nlinarith

theorem aux_le_lem_1711 (c : ℕ) (hc : 20 ≤ c) : 10 * c + 116 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have h : 2 ^ (j + 1 - 1) = 2 * 2 ^ (j - 1) := by
      rw [show j + 1 - 1 = (j - 1) + 1 by omega, pow_succ]
      ring
    rw [h]
    omega

theorem aux_le_lem_7495 {c : ℕ} (hc : 20 ≤ c) {Θ : ℝ} (hΘ : 2 ≤ Θ) :
    (10 * (c : ℝ) + 116) * Θ ≤ Θ ^ c := by
  have h1 : (10 * (c : ℝ) + 116) ≤ 2 ^ (c - 1) := by exact_mod_cast aux_le_lem_1711 c hc
  have h2 : (2 : ℝ) ^ (c - 1) ≤ Θ ^ (c - 1) := pow_le_pow_left₀ (by norm_num) hΘ _
  have h3 : Θ ^ c = Θ ^ (c - 1) * Θ := by
    rw [← pow_succ]
    congr 1
    omega
  rw [h3]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by linarith)

theorem aux_le_lem_3979 {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hc
  push_neg at hc
  nlinarith

set_option maxHeartbeats 800000 in
theorem aux_le_lem_1131 {k σ s T sq dg P n hi M Θ aux_sym_2847 L2 a : ℝ} (hk : 3 ≤ k) (hσ1 : 1 ≤ σ) (hs0 : 0 ≤ s)
    (h_step_31842 : s ≤ σ) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M) (hP0 : 0 ≤ P) (hn : n ≤ Θ) (aux_sym_1930 : 0 ≤ n)
    (hΘ : 2 ≤ Θ) (hcR : 0 ≤ aux_sym_2847) (h_step_14704 : 0 ≤ L2) (aux_sym_9303 : L2 ≤ 1) (hsq : sq ≤ M * n)
    (aux_sym_4448 : -(M * n * hi) ≤ dg) (hhi : 0 ≤ hi) (h4 : 4 * hi ≤ k * σ) (ha : 0 ≤ a)
    (h_step_52409 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      aux_sym_2847 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    a ≤ (aux_sym_2847 + 5) * M * Θ := by
  have h_step_41279 : 0 ≤ σ := by linarith
  have hK0 : 0 < k * σ := mul_pos (by linarith) (by linarith)
  have hK2 : 0 ≤ (k * σ) ^ 2 := sq_nonneg _
  have aux_sym_7333 : 0 ≤ M := by linarith
  have h_step_28705 : M * n ≤ M * Θ := mul_le_mul_of_nonneg_left hn aux_sym_7333
  have h_step_28544 : 0 ≤ M * n := mul_nonneg aux_sym_7333 aux_sym_1930
  have t1 : k ^ 2 * σ ^ 2 * sq ≤ (k * σ) ^ 2 * (M * Θ) := by
    have h := mul_le_mul_of_nonneg_left (hsq.trans h_step_28705) hK2
    calc k ^ 2 * σ ^ 2 * sq = (k * σ) ^ 2 * sq := by ring
      _ ≤ _ := h
  have t2 : -(2 * k * σ * dg) ≤ (k * σ) ^ 2 * (M * Θ) / 2 := by
    have h1 := mul_le_mul_of_nonneg_left aux_sym_4448 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h2 : M * n * hi ≤ M * n * (k * σ / 4) := mul_le_mul_of_nonneg_left (by linarith) h_step_28544
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 2 * (k * σ))
    have h5 := mul_le_mul_of_nonneg_left h_step_28705 hK2
    linarith
  have aux_sym_9222 : 2 * P * n * hi ^ 2 * L2 ≤ (k * σ) ^ 2 * (M * Θ) / 8 := by
    have h_step_23650 : hi ≤ k * σ / 4 := by linarith
    have hh : hi ^ 2 ≤ (k * σ) ^ 2 / 16 := by linarith [mul_le_mul h_step_23650 h_step_23650 hhi (by linarith)]
    have h_step_43576 : P * n ≤ M * Θ := mul_le_mul hP hn aux_sym_1930 (by linarith)
    have h_step_53306 : P * n * L2 ≤ M * Θ := by
      linarith [mul_le_of_le_one_right (mul_nonneg hP0 aux_sym_1930) aux_sym_9303]
    have h_step_51406 : 0 ≤ P * n * L2 := mul_nonneg (mul_nonneg hP0 aux_sym_1930) h_step_14704
    have h := mul_le_mul (by linarith : 2 * (P * n * L2) ≤ 2 * (M * Θ)) hh (sq_nonneg hi) (by linarith [mul_nonneg aux_sym_7333 (by linarith : (0 : ℝ) ≤ Θ)])
    linarith
  have hX : k ^ 2 * σ * s ≤ (k * σ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left h_step_31842 (mul_nonneg (sq_nonneg k) h_step_41279)]
  have h_step_36023 : 0 ≤ aux_sym_2847 * (M ^ 2 * Θ + 1) := mul_nonneg hcR (by linarith [mul_nonneg (sq_nonneg M) (by linarith : (0 : ℝ) ≤ Θ)])
  have aux_sym_8421 := mul_le_mul_of_nonneg_left hX h_step_36023
  have aux_sym_9739 : k ^ 2 * σ * (σ / T) ≤ (k * σ) ^ 2 := by
    have h1 : σ / T ≤ σ := div_le_self h_step_41279 hT
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sq_nonneg k) h_step_41279)
    linarith
  have hV : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) aux_sym_7333]
  have h_step_1318 : M ^ 2 * Θ ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (1 : ℝ) ≤ Θ)) (sq_nonneg M)]
  have hV2 : 2 * (M * Θ) ≤ (M * Θ) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hV (by linarith : (0 : ℝ) ≤ M * Θ)]
  have hc : M * Θ * (13 / 8) + aux_sym_2847 * (M ^ 2 * Θ + 1) + 1 ≤ ((aux_sym_2847 + 5) * M * Θ) ^ 2 := by
    have e : ((aux_sym_2847 + 5) * M * Θ) ^ 2 = (aux_sym_2847 ^ 2 + 10 * aux_sym_2847 + 25) * (M * Θ) ^ 2 := by ring
    rw [e]
    have hV4 : 4 ≤ (M * Θ) ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h_step_1318 hcR, mul_nonneg (sq_nonneg aux_sym_2847) (sq_nonneg (M * Θ)),
      mul_le_mul_of_nonneg_left hV4 hcR]
  have h5 := mul_le_mul_of_nonneg_left hc hK2
  have hsum : (k * σ * a) ^ 2 ≤ (k * σ * ((aux_sym_2847 + 5) * M * Θ)) ^ 2 := by
    linarith [h_step_52409, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739, h5]
  have aux_sym_989 : 0 ≤ k * σ * ((aux_sym_2847 + 5) * M * Θ) := by
    have : 0 ≤ (aux_sym_2847 + 5) * M * Θ := mul_nonneg (mul_nonneg (by linarith) aux_sym_7333) (by linarith)
    exact mul_nonneg hK0.le this
  have aux_sym_10106 := aux_le_lem_3979 aux_sym_989 hsum
  exact le_of_mul_le_mul_left aux_sym_10106 hK0

set_option maxHeartbeats 800000 in
theorem aux_le_lem_6568 {k σ s T sq dg P n hi M Θ aux_sym_2847 h_step_9304 L2 a b F : ℝ}
    (hk : 0 ≤ k) (h_step_34880 : σ = s * s) (hs : 1 ≤ s) (hT : 1 ≤ T) (hM : 1 ≤ M) (hP : P ≤ M)
    (hP0 : 0 ≤ P) (hn : n ≤ Θ) (aux_sym_1930 : 0 ≤ n) (hΘ : 2 ≤ Θ) (hcR : 0 ≤ aux_sym_2847) (h_step_14704 : 0 ≤ L2) (aux_sym_9303 : L2 ≤ 1)
    (hb : b = (aux_sym_2847 + 5) * M * Θ) (hQ : (10 * aux_sym_2847 + 116) * Θ ≤ h_step_9304) (hF0 : 0 ≤ F)
    (hF : F ≤ k * σ * a + k * (4 + 5 * (σ / T))) (hab : a ≤ b)
    (h_step_52409 : (k * σ * a) ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg + 2 * P * n * hi ^ 2 * L2 +
      aux_sym_2847 * (M ^ 2 * Θ + 1) * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) :
    F ^ 2 ≤ k ^ 2 * σ ^ 2 * sq - 2 * k * σ * dg +
      h_step_9304 * M * (hi ^ 2 + M * (k ^ 2 * σ * s) + k ^ 2 * σ * (σ / T)) := by
  have hs0 : 0 ≤ s := by linarith
  have hσ1 : 1 ≤ σ := by rw [h_step_34880]; exact one_le_mul_of_one_le_of_one_le hs hs
  have h_step_41279 : 0 ≤ σ := by linarith
  have aux_sym_4786 : 0 < T := by linarith
  have aux_sym_7333 : 0 ≤ M := by linarith
  have hu0 : 0 ≤ σ / T := div_nonneg h_step_41279 aux_sym_4786.le
  have h_step_48483 : σ / T ≤ σ := div_le_self h_step_41279 hT
  have aux_sym_989 : 0 ≤ b := by
    rw [hb]
    exact mul_nonneg (mul_nonneg (by linarith) aux_sym_7333) (by linarith)
  have aux_sym_969 : 0 ≤ k ^ 2 := sq_nonneg k
  have h_step_51905 : 0 ≤ k ^ 2 * σ := mul_nonneg aux_sym_969 h_step_41279
  have h_step_54353 : 0 ≤ k ^ 2 * σ * s := mul_nonneg h_step_51905 hs0
  have h_step_33655 : 0 ≤ k ^ 2 * σ * (σ / T) := mul_nonneg h_step_51905 hu0
  have e1 : k ^ 2 * σ ≤ k ^ 2 * σ * s := le_mul_of_one_le_right h_step_51905 hs
  have h_step_37343 : 1 ≤ σ * s := one_le_mul_of_one_le_of_one_le hσ1 hs
  have e2 : k ^ 2 ≤ k ^ 2 * σ * s := by linarith [mul_le_mul_of_nonneg_left h_step_37343 aux_sym_969]
  have aux_sym_7858 : k ^ 2 * (σ / T) ≤ k ^ 2 * σ * (σ / T) :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right aux_sym_969 hσ1) hu0
  have aux_sym_755 : k ^ 2 * (σ / T) ^ 2 ≤ k ^ 2 * σ * (σ / T) := by
    have h : (σ / T) ^ 2 ≤ σ * (σ / T) := by linarith [mul_le_mul_of_nonneg_right h_step_48483 hu0]
    linarith [mul_le_mul_of_nonneg_left h aux_sym_969]
  have h1 : F ^ 2 ≤ (k * σ * a + k * (4 + 5 * (σ / T))) ^ 2 := pow_le_pow_left₀ hF0 hF 2
  have h2 : (k * σ * a) * (k * (4 + 5 * (σ / T))) ≤ (k * σ * b) * (k * (4 + 5 * (σ / T))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hab (mul_nonneg hk h_step_41279))
      (mul_nonneg hk (by linarith))
  have h3 := mul_le_mul_of_nonneg_left e1 aux_sym_989
  have h_step_45788 : 2 ≤ M * Θ := by linarith [mul_le_mul hM hΘ (by norm_num) aux_sym_7333]
  have hM2 : 1 ≤ M ^ 2 := by linarith [mul_le_mul hM hM zero_le_one aux_sym_7333]
  have h_step_13857 : 1 ≤ M ^ 2 * Θ := by linarith [mul_le_mul hM2 (by linarith : (1 : ℝ) ≤ Θ) zero_le_one (sq_nonneg M)]
  have h_step_24407 : M * Θ ≤ M ^ 2 * Θ := by
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left aux_sym_7333 hM) (by linarith : (0 : ℝ) ≤ Θ)]
  have c1 : 2 * P * n * L2 ≤ h_step_9304 * M := by
    have h_step_43576 : P * n ≤ M * Θ := mul_le_mul hP hn aux_sym_1930 (by linarith)
    have h := mul_le_mul_of_nonneg_right hQ aux_sym_7333
    linarith [mul_le_of_le_one_right (mul_nonneg hP0 aux_sym_1930) aux_sym_9303, mul_nonneg hcR (mul_nonneg aux_sym_7333 (by linarith : (0 : ℝ) ≤ Θ))]
  have c2 : aux_sym_2847 * (M ^ 2 * Θ + 1) + 8 * b + 16 ≤ h_step_9304 * M ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hQ (sq_nonneg M)
    rw [hb]
    linarith [mul_le_mul_of_nonneg_left h_step_13857 hcR, mul_le_mul_of_nonneg_left h_step_24407 hcR]
  have aux_sym_10146 : 10 * b + 66 ≤ h_step_9304 * M := by
    have h := mul_le_mul_of_nonneg_right hQ aux_sym_7333
    rw [hb]
    linarith [mul_nonneg hcR (mul_nonneg aux_sym_7333 (by linarith : (0 : ℝ) ≤ Θ))]
  have f1 := mul_le_mul_of_nonneg_right c1 (sq_nonneg hi)
  have f2 := mul_le_mul_of_nonneg_right c2 h_step_54353
  have aux_sym_2616 := mul_le_mul_of_nonneg_right aux_sym_10146 h_step_33655
  linarith [h1, h2, h3, h_step_52409, e2, aux_sym_7858, aux_sym_755, f1, f2, aux_sym_2616]

end aux_sym_10207.AuxNs124.AuxNs3147.MeasureDistNs14
