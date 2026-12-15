module
public import Proofs.ConvexMeasure.Chain2ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart12

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.Chain2
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ} (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)

theorem convex_measure_prop_lem_1676 {s : Sc} {𝒮 : ConvexMeasureNs1988 A n C₀ s} {j : ℕ} {B : convexMeasureDef_764 s n C₀ j} {G : A.M.F} {ε ε' D : ℝ}
    (h : ConvexMeasureNs2 d 𝒮 B G ε D) (hε : ε ≤ ε') : ConvexMeasureNs2 d 𝒮 B G ε' D :=
  ⟨h.rat, h.lift.mono hε hε, h.off⟩

theorem core_arithmetic_prop_lem_3122 {s : Sc} (hs : ConvexMeasureConeNs24 s) {𝒮 : ConvexMeasureNs1988 A n C₀ s} {j : ℕ} {B : convexMeasureDef_764 s n C₀ j}
    {y : A.M.F} {R R' D D' ε ε' : ℝ} (h : MatrixLinearStateNs d 𝒮 B y R D ε) (hR : R ≤ R') (hD : D ≤ D')
    (hε : ε ≤ ε') :
    MatrixLinearStateNs d 𝒮 B y R' D' ε' := by
  have hl : ε * s.lam ≤ ε' * s.lam := mul_le_mul_of_nonneg_right hε hs.tendsto_eventually_lem_46.le
  exact ⟨h.rat.mono hR hD, h.prop_fld_452, h.shadow.mono hε fun _ ⟨yo, sh, range, sum_ne_zero_of_abs_lem⟩ =>
    ⟨yo, sh.mono hl, range.mono hR, sum_ne_zero_of_abs_lem.trans hl⟩⟩

theorem convex_measure_prop_of_prime_zmod_lem_42 {s : Sc} {p : Nat.Primes} (S : ConvexMeasureIncNs (p := p) (A.res p) n s.lam s.IsConvexMeasureLePred) {q q' : ℕ}
    [NeZero q] [NeZero q'] (hq : 2 ≤ q) (hq' : 2 ≤ q') (B : Box q q') {j : ℕ} (hj : j ≤ n)
    {y G : (A.res p).M.F}
    {yo : (towerBound → ZMod q) → S.W.M.F} (eqv : Eqv yo) {δ ε e : ℝ} (sum_ne_zero_of_abs_lem : dist y (S.convexMeasureDef_4 (yo B.X)) ≤ δ)
    (lift : ∀ E, ConvexMeasureNs1482 s E (core_arithmetic_iff_lem_206 B.Y) → dist G (S.convexMeasureDef_4 (S.T.G j E)) ≤ ε)
    (move : dist (B.g p • (y ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • G)) (y ⊞₂ convexMeasureDef_912 s.IsConvexMeasureLePred s.lam • G) ≤ e) :
    ConvexMeasureNs2114 S.T s j (e + 2 * δ + 2 * (convexMeasureDef_912 s.IsConvexMeasureLePred s.lam * ε)) q' yo := by
  intro X Y E hXY hE
  have h_eq_hyp_9048 := B.deriv_norm_eventually_lem hq hq'
  obtain ⟨k, hk⟩ := conj' h_eq_hyp_9048.1 hXY.1 fun c => (h_eq_hyp_9048.2 c).trans (hXY.2 c).symm
  obtain rfl : convex_measure_eq_lem_1760 k B.X = X := funext fun ω => congrArg Prod.fst (congrFun hk ω)
  obtain rfl : convex_measure_eq_lem_1760 k B.Y = Y := funext fun ω => congrArg Prod.snd (congrFun hk ω)
  obtain ⟨E₁, rfl⟩ : ∃ E₁, convex_measure_eq_lem_1760 k E₁ = E := ⟨_, convex_measure_eq_lem_930 k E⟩
  obtain ⟨E₂, rfl⟩ : ∃ E₂, convex_measure_eq_lem_1760 (B.g p) E₂ = E₁ := ⟨_, convex_measure_eq_lem_930 _ E₁⟩
  have uXY := convex_measure_iff_lem_102.1 h_eq_hyp_9048
  have h_step_hyp_4578 : ConvexMeasureNs1482 s (convex_measure_eq_lem_1760 (B.g p) E₂) (core_arithmetic_iff_lem_206 B.Y) := by
    have h := hE.convex_measure_eq_lem_1760 (abs_zmod_le_lem_4 (uXY.2.1.convex_measure_eq_lem_1760 k).1) k⁻¹
    rwa [show convex_measure_eq_lem_1760 k⁻¹ (core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 k B.Y)) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 k⁻¹ (convex_measure_eq_lem_1760 k B.Y)) from rfl, core_arithmetic_eq_lem_12090,
      core_arithmetic_eq_lem_12090] at h
  have h_step_hyp_5650 : ConvexMeasureNs1482 s E₂ (core_arithmetic_iff_lem_206 B.Y) := by
    have h := h_step_hyp_4578.convex_measure_eq_lem_1760 (abs_zmod_le_lem_4 uXY.2.1.1) (B.g p)⁻¹
    have hY : convex_measure_eq_lem_1760 (B.g p)⁻¹ B.Y = B.Y :=
      (congrArg (convex_measure_eq_lem_1760 (B.g p)⁻¹) (B.mvpolyPolyDef_312 p)).symm.trans (core_arithmetic_eq_lem_12090 _ _)
    rwa [show convex_measure_eq_lem_1760 (B.g p)⁻¹ (core_arithmetic_iff_lem_206 B.Y) = core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 (B.g p)⁻¹ B.Y) from rfl, hY, core_arithmetic_eq_lem_12090] at h
  have h_eq_hyp_912 := (S.T.convex_measure_le_lem_3974 j hj).eqv
  set c := convexMeasureDef_912 s.IsConvexMeasureLePred s.lam
  set g := B.g p
  set a := S.convexMeasureDef_4 (yo B.X)
  set b := S.convexMeasureDef_4 (S.T.G j E₂)
  have hb : S.convexMeasureDef_4 (S.T.G j (convex_measure_eq_lem_1760 g E₂)) = g • b := by rw [← h_eq_hyp_912 g E₂ h_step_hyp_5650.1, S.convex_measure_eq_lem_6066]
  have hshift : mvpolyPolyDef_12 (convex_measure_eq_lem_1760 k B.X) (fun ω => (p : ℤ) * core_arithmetic_iff_lem_206 (convex_measure_eq_lem_1760 k B.Y) ω) = convex_measure_eq_lem_1760 k (convex_measure_eq_lem_1760 g B.X) := by
    rw [B.mvpolyPolyDef_502]; rfl
  calc _ = dist (g • (a ⊞₂ c • b)) (a ⊞₂ c • (g • b)) := by
        rw [hshift, ← eqv k _ (uXY.1.convex_measure_eq_lem_1760 g), ← eqv g _ uXY.1, ← eqv k _ uXY.1, ← h_eq_hyp_912 k _ h_step_hyp_4578.1,
          ← smul_comm k c, ← convex_measure_eq_lem_3814, ← convex_measure_eq_lem_3814, _root_.dist_smul, ← S.prime_iff_lem_38, S.convex_measure_eq_lem_510, S.convex_measure_eq_lem_510,
          S.convex_measure_eq_zero_lem_566, S.convex_measure_eq_lem_6066, hb, ← smul_comm g c, ← convex_measure_eq_lem_3814]
    _ ≤ _ := by
      set z := y ⊞₂ c • G
      have side : ∀ w, dist G w ≤ ε → dist z (a ⊞₂ c • w) ≤ δ + c * ε := fun w hw => by
        refine (convex_measure_eq_lem_7224 y (c • G) a (c • w)).trans ?_
        rw [CoreArithmeticNs3666.convex_measure_eq_zero_lem]
        exact add_le_add sum_ne_zero_of_abs_lem (mul_le_mul_of_nonneg_left hw c.2)
      have one := side b (lift E₂ h_step_hyp_5650)
      have two := side (g • b) (hb ▸ lift _ h_step_hyp_4578)
      rw [dist_comm, ← _root_.dist_smul g] at one
      linarith [dist_triangle4 (g • (a ⊞₂ c • b)) (g • z) z (a ⊞₂ c • (g • b))]

include h₀
theorem convex_measure_exists_lem_240 : ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n →
    ∀ (B : convexMeasureDef_764 s n C₀ j) (G y : A.M.F) (R D D' ε ε' ς e : ℝ), ConvexMeasureNs2 d 𝒮 B G ε' D' →
    MatrixLinearStateNs d 𝒮 B y R D ε → ConvexMeasureNs1152 B y G ς e →
    ConvexMeasureNs2124 (ε + ε' + ς) fun p => ∃ yo, PolynomialRingsNs1658 (𝒮 p).T j (ε * s.lam) yo ∧
      ConvexMeasureNs2114 (𝒮 p).T s j (e + 2 * ε * s.lam + 4 * ε' * s.lam) (s.matrix_linear_le_lem_4 n C₀ (ex n j)) yo ∧
      dist (A.primeDef_126 p.1 y) ((𝒮 p).convexMeasureDef_4 (yo B.X)) ≤ ε * s.lam := by
  filter_upwards [convex_measure_lt_lem_328, zmod_prop_lem_40 n h₀] with s hs artin_galois_ne_lem_14 𝒮 j hj B G y R D D' ε ε' ς e convex_measure_exists_lem_262 st mv
  refine (st.shadow.core_arithmetic_eq_lem_264 convex_measure_exists_lem_262.lift).core_arithmetic_eq_lem_264 mv |>.mono le_rfl
    fun p ⟨⟨⟨yo, sh, _, sum_ne_zero_of_abs_lem⟩, lift⟩, move⟩ => ?_
  obtain ⟨E₀, h_step_hyp_40588⟩ := artin_galois_ne_lem_14 (ex n j) B.val_fld_2586 (convex_measure_le_lem_2222 n j) p
  have := (lift E₀ h_step_hyp_40588).trans' dist_nonneg
  refine ⟨yo, sh, (convex_measure_prop_of_prime_zmod_lem_42 (𝒮 p) (s.convex_measure_le_lem_1610 _ _ _) (s.convex_measure_le_lem_1610 _ _ _) B hj.le sh.eqv sum_ne_zero_of_abs_lem lift
    move).mono (by nlinarith [hs.convex_measure_le_lem_2288]), sum_ne_zero_of_abs_lem⟩

include hA
theorem iterate (b : ℕ) (hb : 0 < b) : ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8,
    ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j : ℕ), j < n → ∀ (B : convexMeasureDef_764 s n C₀ j) (G : A.M.F),
    ConvexMeasureNs2 d 𝒮 B G (s.coreArithmeticDef_1504 a) (s.lam ^ c) → ∃ y, MatrixLinearStateNs d 𝒮 B y (s.lam ^ 3) (s.lam ^ C') (s.coreArithmeticDef_1504 b) ∧
      ConvexMeasureNs1152 B y G (s.coreArithmeticDef_1504 b) (3 * (s.coreArithmeticDef_1504 b * s.lam) + 1) := by
  obtain ⟨a₁, core_arithmetic_exists_lem_630⟩ := convex_measure_eventually_lem_118 hA h₀ (3 * b + 4)
  obtain ⟨a₂, matrix_linear_le_lem_796⟩ := mvpoly_poly_eq_lem hA h₀ (3 * b + 4)
  refine ⟨max a₁ a₂, fun c => ?_⟩
  obtain ⟨C₁, hC₁⟩ := core_arithmetic_exists_lem_630 c
  obtain ⟨C₂, hC₂⟩ := matrix_linear_le_lem_796 c
  refine ⟨C₁ + C₂ + 2, ?_⟩
  filter_upwards [hC₁, hC₂, convex_measure_lt_lem_328, convex_measure_le_lem_3816 12 (2 * b + 3), convex_measure_le_lem_3066 1 (C₁ + C₂ + 2)]
    with s hst hon hs hl matrix_eq_zero_lem_168 𝒮 j hj B G hG
  have h_ne_zero_hyp_608 := hs.tendsto_eventually_lem_46
  have ht := hs.convex_measure_le_lem_750
  have e₁ := hs.convex_measure_lt_lem_126 (3 * b + 4)
  have e₂ := hs.convex_measure_lt_lem_126 (2 * b)
  obtain ⟨P, hP, hPl, h_step_hyp_29500, hPe⟩ : ∃ P : ℝ, 1 ≤ P ∧ 12 * P * s.t ≤ s.lam ∧
      s.t ^ 2 = P * s.coreArithmeticDef_1504 (2 * b) ∧ 4 * P * s.coreArithmeticDef_1504 (3 * b + 4) ≤ s.coreArithmeticDef_1504 b := by
    have h := hs.convex_measure_le_lem_1402 (2 * b + 2) (b + 2)
    rw [show b + 2 + (2 * b + 2) = 3 * b + 4 by ring] at h
    have h' : s.t ^ (2 * b) * s.coreArithmeticDef_1504 (2 * b) = 1 := by simpa [Sc.coreArithmeticDef_1504] using hs.convex_measure_le_lem_1402 (2 * b) 0
    have h₃ : s.t ^ (2 * b + 3) = s.t ^ (2 * b + 2) * s.t := by ring
    refine ⟨s.t ^ (2 * b + 2), one_le_pow₀ (by linarith [hs.t]), by linarith,
      by linear_combination (-s.t ^ 2) * h', by
        nlinarith [hs.convex_measure_le_lem_2836 (show b < b + 2 by omega), hs.convex_measure_lt_lem_126 (b + 2)]⟩
  obtain ⟨M, h_step_hyp_7346, h_step_hyp_33158⟩ : ∃ M : ℕ, 2 * P < M ∧ (M : ℝ) ≤ 3 * P := ⟨⌊2 * P⌋₊ + 1, by
    push_cast; exact Nat.lt_floor_add_one _, by
      have := Nat.floor_le (by positivity : 0 ≤ 2 * P); push_cast; linarith⟩
  have polynomial_rings_prop_of_finrank_lem : ∀ i ≤ M, s.lam ^ 2 + i * (4 * s.lam * s.t) ≤ s.lam ^ 3 ∧
      s.lam ^ C₂ + i * s.lam ^ C₁ ≤ s.lam ^ (C₁ + C₂ + 2) ∧
      ((i : ℝ) + 1) * s.coreArithmeticDef_1504 (3 * b + 4) ≤ s.coreArithmeticDef_1504 b := by
    intro i hi
    have hi : (i : ℝ) ≤ 3 * P := (Nat.cast_le.2 hi).trans h_step_hyp_33158
    have artin_galois_eq_lem_4524 : (i : ℝ) ≤ s.lam := by nlinarith [hs.t]
    have hD : (i : ℝ) * s.lam ^ C₁ ≤ s.lam ^ (C₁ + 1) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_right artin_galois_eq_lem_4524 (by positivity)
    have := hs.convex_measure_le_lem_3190 (a := C₂) (b := C₁ + 1) (m := C₁ + C₂ + 2) (by omega) (by omega)
    refine ⟨?_, by linarith, by nlinarith⟩
    nlinarith [mul_le_mul_of_nonneg_right hi (by positivity : (0 : ℝ) ≤ 4 * s.lam * s.t),
      mul_le_mul_of_nonneg_right (show 2 ≤ s.lam by linarith [hs.matrix_linear_mem_of_mvpoly_poly_lem_134]) (sq_nonneg s.lam)]
  obtain ⟨i, hi, y, hy, good⟩ := convex_measure_exists_lem_452 (M := M) (N₀ := (s.t * s.lam) ^ 2)
    (St := fun i y => MatrixLinearStateNs d 𝒮 B y (s.lam ^ 2 + i * (4 * s.lam * s.t))
      (s.lam ^ C₂ + i * s.lam ^ C₁) ((i + 1) * s.coreArithmeticDef_1504 (3 * b + 4))) (N := fun y : A.M.F => norm_integral_eq_of_measurable_lem y ^ 2)
    (CoreArithmeticNs3170 := fun y => ConvexMeasureNs1152 B y G (s.coreArithmeticDef_1504 b) (3 * (s.coreArithmeticDef_1504 b * s.lam) + 1))
    (κ := s.coreArithmeticDef_1504 (2 * b) * s.lam ^ 2 / 2)
    (by positivity) (fun y => sq_nonneg _) (by nlinarith [mul_pos e₂ (pow_pos h_ne_zero_hyp_608 2)])
    (by
      obtain ⟨y, hy, hn⟩ := hon 𝒮 j hj B G (convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (le_max_right a₁ a₂)))
      exact ⟨y, core_arithmetic_prop_lem_3122 hs hy (by simp) (by simp) (by simp),
        pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) hn 2⟩)
    (by
      intro i hi y hy hN
      obtain ⟨hR, hD, hE⟩ := polynomial_rings_prop_of_finrank_lem i hi.le
      obtain ⟨y', Ψ, -, hy', hn', h_cont_hyp_126⟩ := hst 𝒮 j hj B G y _ _ _
        (convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (le_max_left _ _))) hy hR (by linarith)
        (by linarith [hs.convex_measure_le_lem_4186 hb]) (by nlinarith [convex_measure_eq_zero_lem_728 y, mul_pos ht h_ne_zero_hyp_608])
      by_cases small : Ψ ≤ (s.coreArithmeticDef_1504 b * s.lam) ^ 2
      · refine .inl (h_cont_hyp_126.mono (hs.convex_measure_le_lem_3740 (by omega)) fun p hp => hp.trans ?_)
        linarith [(Real.sqrt_le_sqrt small).trans_eq (Real.sqrt_sq (mul_pos (hs.convex_measure_lt_lem_126 b) h_ne_zero_hyp_608).le)]
      refine .inr ⟨y', core_arithmetic_prop_lem_3122 hs hy' (by push_cast; linarith) (by push_cast; linarith)
        (by push_cast; linarith), ?_⟩
      have := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_2836 (show 2 * b < 3 * b + 4 by omega))
        (sq_nonneg s.lam)
      have artin_galois_le_lem_2990 : (s.coreArithmeticDef_1504 b * s.lam) ^ 2 = s.coreArithmeticDef_1504 (2 * b) * s.lam ^ 2 := by unfold Sc.coreArithmeticDef_1504; ring
      nlinarith)
  obtain ⟨hR, hD, hE⟩ := polynomial_rings_prop_of_finrank_lem i hi.le
  exact ⟨y, core_arithmetic_prop_lem_3122 hs hy hR hD hE, good⟩

theorem IsCoreArithmeticEqPred2 {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, ConvexMeasureNs1472 d n C₀ j a c → CoreArithmeticNs6 d n C₀ j a' C' := by
  obtain ⟨a₀, core_arithmetic_le_of_exp_norm_lem⟩ := iterate hA h₀ (a' + 1) (Nat.succ_pos a')
  refine ⟨max a₀ (a' + 1), fun c => ?_⟩
  refine (core_arithmetic_le_of_exp_norm_lem c).imp fun C' hC' hS => ?_
  filter_upwards [convex_measure_exists_lem_262 h₀ hS, hC', convex_measure_exists_lem_240 (d := d) h₀, convex_measure_lt_lem_328, convex_measure_le_lem_3816 10 a']
    with s h_step_hyp_36890 core_arithmetic_le_of_exp_norm_lem hper hs hl 𝒮
  obtain ⟨B, G, hG⟩ := h_step_hyp_36890 𝒮
  obtain ⟨y, hy, h_cont_hyp_126⟩ := core_arithmetic_le_of_exp_norm_lem 𝒮 j hj B G (convex_measure_prop_lem_1676 hG (hs.convex_measure_le_lem_3740 (le_max_left _ _)))
  have h_ne_zero_hyp_608 := hs.tendsto_eventually_lem_46
  have h_le_hyp_11280 : 100 * (s.coreArithmeticDef_1504 (a' + 1) * s.lam) ≤ s.coreArithmeticDef_1504 a' * s.lam := by
    have := mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_452 a') h_ne_zero_hyp_608.le
    linarith
  have h_step_hyp_48100 : 10 ≤ s.coreArithmeticDef_1504 a' * s.lam := by
    have h1 : s.coreArithmeticDef_1504 a' * s.t ^ a' = 1 := by simpa [mul_comm, Sc.coreArithmeticDef_1504] using hs.convex_measure_le_lem_1402 a' 0
    nlinarith [hs.convex_measure_lt_lem_126 a']
  have hxl : s.coreArithmeticDef_1504 (a' + 1) * s.lam ≤ s.coreArithmeticDef_1504 a' * s.lam := by nlinarith [hs.convex_measure_lt_lem_126 (a' + 1)]
  refine ⟨B.val_fld_4726, y, hy.rat, (hper 𝒮 j hj B G y _ _ _ _ _ _ _ hG hy h_cont_hyp_126).mono ?_
    fun p ⟨yo, sh, convex_measure_exists_lem_240, sum_ne_zero_of_abs_lem⟩ => ⟨yo, sh.mono hxl, convex_measure_exists_lem_240.mono ?_, sum_ne_zero_of_abs_lem.trans hxl⟩⟩
  · linarith [hs.convex_measure_le_lem_452 a', hs.convex_measure_le_lem_3740 (le_max_right a₀ (a' + 1)), hs.convex_measure_lt_lem_126 (a' + 1)]
  · nlinarith [mul_le_mul_of_nonneg_right (hs.convex_measure_le_lem_3740 (le_max_right a₀ (a' + 1))) h_ne_zero_hyp_608.le]

end PlacedTensorLiouville.MatrixLinearNs370.Chain2
