module

public import Proofs.ConvexMeasure.ConvexMeasureNs64ConvexMeasureLePart14
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs1472Part6

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {C : ℝ} {n C₀ : ℕ}

theorem convex_measure_le_lem {l : ℝ} (hl : 2 ≤ l) (a b : ℕ) : l ^ a + l ^ b ≤ l ^ (a + b + 1) := by
  have ha : l ^ a ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have hb : l ^ b ≤ l ^ (a + b) := pow_le_pow_right₀ (by linarith) (by omega)
  have h0 : 0 ≤ l ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith

theorem prime_abs_sum_le_lem {k : ℕ} {f : Fin k → ℝ} {c : ℝ} (h : ∀ v, f v ≤ c) : ∑ v, f v ≤ k * c :=
  calc ∑ v, f v ≤ ∑ _v : Fin k, c := Finset.sum_le_sum fun v _ => h v
    _ = k * c := by simp

theorem abs_le_of_prime_lem_4 (P : Nat.Primes) (y : A.M.F) (a : (A.res P).M.F) :
    dist (A.primeDef_126 P y.matrix_linear_eq_lem_3254) a ≤ |y.integrable_integral_eq_of_tendsto_lem| + dist (A.primeDef_126 P y) a := by
  have hc : dist (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y) ≤ |y.integrable_integral_eq_of_tendsto_lem| := by
    calc _ ≤ dist y.matrix_linear_eq_lem_3254 y := convex_measure_le_lem_2554 P _ _
      _ = |y.integrable_integral_eq_of_tendsto_lem| := abs_le_lem_2408 (convex_measure_eq_lem_2252 A) y
  linarith [dist_triangle (A.primeDef_126 P y.matrix_linear_eq_lem_3254) (A.primeDef_126 P y) a]

theorem abs_le_of_prime_lem_8 {P : Nat.Primes} {lam η : ℝ} (S : ConvexMeasureIncNs (p := P) (A.res P) n lam η)
    (y : A.M.F) (x : S.W.M.F) : |norm_integral_eq_of_measurable_lem y - norm_integral_eq_of_measurable_lem x| ≤ dist (A.primeDef_126 P y) (S.convexMeasureDef_4 x) := by
  rw [← (convex_measure_eq_lem_1674 P y).2, ← (S.convex_measure_eq_zero_lem_978 x).2]
  exact abs_le_lem_786 _ _

theorem convex_measure_prop_of_abs_lem_32 (hA : IsLogLePred30 d C) {k R Q : ℕ} {z : Fin k → A.M.F} (hf hz) (hQ : 1 ≤ Q)
    (hm : ∀ v, |(z v).integrable_integral_eq_of_tendsto_lem| ≤ 2) :
    let h := (convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))
    |h.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k ∧ IsRat d h.matrix_linear_eq_lem_3254 (k * R + 2 * k) (d.D h) := by
  intro h
  have off := convex_measure_prop_lem_1652 (convexMeasureDef_222 z R hf hz) (fun _ => rfl) hQ
  have hh : h = (convexMeasureDef_222 z R hf hz).matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef (Q, 1)) := (ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ off).symm
  have h_eq_hyp_8354 : |h.integrable_integral_eq_of_tendsto_lem| ≤ 2 * k := by
    rw [hh, ConvexMeasureNs2026.Data2.sum_eq_lem_2154 _ off.1]
    calc |∑ v, (z v).integrable_integral_eq_of_tendsto_lem| ≤ ∑ v, |(z v).integrable_integral_eq_of_tendsto_lem| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ k * 2 := prime_abs_sum_le_lem hm
      _ = 2 * k := mul_comm _ _
  have hR : ConvexMeasureExactNs h (k * R) := by
    have := (convex_measure_iff_lem_166.2 (ConvexMeasureNs2026.Data2.convex_measure_eq_lem_882 (convexMeasureDef_222 z R hf hz).toData2 off.1)).2
    rw [← hh] at this
    have e : (((convexMeasureDef_222 z R hf hz).toData2.PolynomialRingsNs1248 : ℕ) : ℝ) = k * R := by
      simp [ConvexMeasureNs2026.Data2.PolynomialRingsNs1248, convexMeasureDef_222, injDef_72]
    rwa [e] at this
  refine ⟨h_eq_hyp_8354, IsRat.mono (IsRat.matrix_linear_eq_lem_3254 hA (MatrixLinearNs110.witt_subspace_eq_lem_3204 _ hf _) hR) ?_ le_rfl⟩
  linarith

theorem convex_measure_le_lem_4168 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in val_eq_lem_8, √(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.IsConvexMeasureLePred s.lam * (√(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t)) ∧ s.IsConvexMeasureLePred ≤ 1 / √s.t := by
  filter_upwards [convex_measure_le_lem_2142, convex_measure_le_lem_2518, convex_measure_le_lem_3912, convex_measure_le_lem_3816 (768 * (n : ℝ)) (κ + 2)] with s hw hp hW hl
  have matrix_linear_exists_lem_1318 : 0 < s.t := by linarith [hp.1]
  have hsn : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
  have hsn' : √(n : ℝ) ≤ n := by nlinarith [Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hst : 1 ≤ √s.t := Real.one_le_sqrt.mpr (by linarith [hp.1])
  have hst' : √s.t ≤ s.t := by nlinarith [Real.mul_self_sqrt matrix_linear_exists_lem_1318.le]
  have hti : s.t⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp.1
  refine ⟨by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [hw.2], ?_, ?_⟩
  · have hD : 16 * √(n : ℝ) * √s.t ≤ 16 * n * s.t := by gcongr
    calc 12 * s.t ^ κ ≤ s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) := by
          rw [show s.lam / 2 * (s.t⁻¹ / 2 / (16 * n * s.t)) = s.lam / (64 * n * s.t ^ 2) by
            field_simp; ring, le_div_iff₀ (by positivity)]
          linarith [show 12 * s.t ^ κ * (64 * n * s.t ^ 2) = 768 * n * s.t ^ (κ + 2) by ring]
      _ ≤ lo s.IsConvexMeasureLePred s.lam * (√(absDef_16 s.IsConvexMeasureLePred) / (16 * √(n : ℝ) * √s.t)) := by
          gcongr
          all_goals first | exact hW.convex_measure_le_lem_1784 | exact hw.1 | linarith [hW.convex_measure_le_lem_1784]
  · calc s.IsConvexMeasureLePred = s.t⁻¹ ^ 2 := rfl
      _ ≤ s.t⁻¹ := by nlinarith [inv_nonneg.2 matrix_linear_exists_lem_1318.le]
      _ ≤ 1 / √s.t := by rw [← one_div]; exact one_div_le_one_div_of_le (by positivity) hst'

structure ConvexMeasureNs30 (d : ConvexMeasureNs62 A) {s : Sc} (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : towerBound → ℤ
  Y : towerBound → ℤ
  val_fld_108 : Loc X
  val_fld_3066 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  val_fld_1484 : IsRat d y₁ (s.t + 1) D₁
  val_fld_2850 : IsRat d y₂ (s.t + 1) D₂
  core_arithmetic_eq_lem_3856 : ConvexMeasureNs256 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.PolynomialRingsNs2238 j α) X
  lift₂ : ConvexMeasureNs256 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → convexMeasureDef_312
  E₁ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : PolynomialRingsNs922 C₀ s.J, towerBound → ZMod ((p.1 : ℕ) ^ n)
  deriv_norm_eventually_lem : ∀ p, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E₁ p) (E₂ p))
  hat : ∀ p v, ConvexMeasureNs1482 s (mvpolyPolyDef_42 (E₁ p) (E₂ p) (coreArithmeticDef_22 k v)) (convex_measure_eq_lem_1760 (g v) X) ∧ ConvexMeasureNs1482 s (E₂ p) (convex_measure_eq_lem_1760 (g v) Y)

abbrev ConvexMeasureNs30.x {s : Sc} {𝒮 : ConvexMeasureNs1988 A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂)
    (p : PolynomialRingsNs922 C₀ s.J) (v : Fin k) : (𝒮 p).W.M.F :=
  convexMeasureDef_462 (𝒮 p).T j α (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) (coreArithmeticDef_22 k v)) (U.E₂ p)

private theorem convex_measure_prop_lem_1066 (g : convexMeasureDef_312) {z : A.M.F} {R : ℕ} (h : ConvexMeasureNs2026.ConvexMeasureNs836 z R) :
    ConvexMeasureNs2026.ConvexMeasureNs836 (g • z) R := by
  refine ⟨fun a => congrArg ((A.act.hom g).app Unit) (h.1 a), ?_, ?_⟩
  · change (A.act.hom g).app Unit (z.step _) = ⊤
    rw [h.2.1]
    exact map_top _
  · change (A.act.hom g).app Unit (z.step _) = ⊥
    rw [h.2.2]
    exact map_bot _

private theorem convex_measure_eventually_lem_78 : ∀ᶠ s : Sc in val_eq_lem_8, 1 ≤ lo s.IsConvexMeasureLePred s.lam ∧ lo s.IsConvexMeasureLePred s.lam ≤ s.lam := by
  filter_upwards [convex_measure_le_lem_3912, convex_measure_le_lem_2518] with s hw hp
  exact ⟨by linarith [hw.convex_measure_le_lem_1784, hp.1, hp.2.1], hw.lo_le⟩

variable (hA : IsLogLePred30 d C) (h₀ : 10 ≤ C₀)
include hA h₀

theorem abs_sum_eventually_lem : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j k : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 →
    D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.ConvexMeasureReductionNs2 (z v)) ∧
      (∀ v, ConvexMeasureNs2026.ConvexMeasureNs836 (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).integrable_integral_eq_of_tendsto_lem| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + s.convexMeasureDef_126 1) fun p => ∀ v,
        dist (A.primeDef_126 p.1 (z v)) ((𝒮 p).convexMeasureDef_4 (U.x p v)) ≤ lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hC'⟩ := ideal_mem_lem_230 hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hC', convex_measure_eventually_lem_78] with s hs h_step_hyp_56588
  have hlo : 0 ≤ lo s.IsConvexMeasureLePred s.lam := by linarith [h_step_hyp_56588.1]
  intro 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα h_le_hyp_11480 h_le_hyp_440
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ := hs U.y₁ U.y₂ D₁ D₂ U.val_fld_1484 U.val_fld_2850 h_le_hyp_11480 h_le_hyp_440
  refine ⟨fun v => U.g v • z, R, fun v => hf.matrix_linear_eq_lem_120 _, fun v => convex_measure_prop_lem_1066 _ hz, hR,
    fun v => by rw [(convex_measure_eq_lem_924 _ _).2]; exact hm, prime_abs_sum_le_lem fun v => (d.convex_measure_eq_lem_2552 _ hf).trans_le hD, ?_⟩
  refine ((U.core_arithmetic_eq_lem_3856.core_arithmetic_eq_lem_264 U.lift₂).core_arithmetic_eq_lem_264 good).mono le_rfl ?_
  rintro p ⟨⟨h₁, h₂⟩, h₃⟩ v
  beta_reduce
  rw [convex_measure_eq_lem_3732]
  refine matrix_linear_le_of_zmod_lem (𝒮 p) hj hα U.val_fld_108 U.val_fld_3066 (fun E E' hE h_exp_le_hyp_114 => ?_) (U.g v) (U.hat p v).1
    (U.hat p v).2
  rw [convexMeasureDef_462, ConvexMeasureIncNs.convex_measure_eq_zero_lem_566, ConvexMeasureIncNs.convex_measure_eq_lem_510]
  refine (h₃ _ _).trans ?_
  gcongr
  exacts [h₁ E hE, h₂ E' h_exp_le_hyp_114]

theorem log_eventually_lem_42 (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (norm_integral_eq_of_measurable_lem h * (∑ v, a v - norm_integral_eq_of_measurable_lem h))) ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p =>
        (∀ v, k * |a v - norm_integral_eq_of_measurable_lem (U.x p v)| ≤ k * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) (U.x p) Q)) ≤
          k * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨C₂, hC₂⟩ := abs_sum_eventually_lem hA h₀
  obtain ⟨C₃, h_lt_hyp_1176⟩ := log_sum_eventually_lem_4 hA 2
  refine ⟨C₂ + C₃ + 1, ?_⟩
  filter_upwards [hC₂, h_lt_hyp_1176, log_sum_le_lem_74 hA h₀ C₁, convex_measure_eventually_lem_78, convex_measure_le_lem_2518, convex_measure_le_lem_3066 1 2, convex_measure_le_lem_3066 1 (C₂ + 2)]
    with s hL hH hF hlo hp hJ2 hJC
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk artin_galois_exists_lem_838 hQ h_log_hyp_64 hα h_le_hyp_11480 h_le_hyp_440
  obtain ⟨polynomial_rings_eq_lem_2624, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := hp
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : 2 ≤ s.lam := by linarith
  have matrix_eq_zero_lem_168 : 2 ≤ s.J := by linarith
  have val_fld_5744 : s.J ^ 2 / 2 ≤ s.J ^ 3 := by
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ s.J by linarith) (show 2 ≤ 3 by norm_num)]
  obtain ⟨z, R, hf, hz, hR, hm, hD, good⟩ :=
    hL 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (h_le_hyp_11480.trans val_fld_5744) (h_le_hyp_440.trans val_fld_5744)
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_le_hyp_7438 : (k : ℝ) ≤ s.lam ^ 2 := artin_galois_exists_lem_838.trans (by nlinarith)
  obtain ⟨h_eq_hyp_8354, log_height_finrank_le_lem_62⟩ := convex_measure_prop_of_abs_lem_32 hA hf hz hQ hm
  have h_lt_hyp_1960 : d.D ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))) ≤ ∑ v, d.D (z v) + Real.log Q *
      (norm_integral_eq_of_measurable_lem ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254 * (∑ v, norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254 -
        norm_integral_eq_of_measurable_lem ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254)) + s.lam ^ C₃ :=
    hH _ R Q hQ (fun _ => rfl) (fun _ => rfl) rfl h_le_hyp_7438 hR
  have h_sum_hyp_326 : ∑ v, d.D (z v) ≤ s.J ^ 4 := by
    have hY : 0 ≤ s.J ^ 2 + s.lam ^ C₂ := by positivity
    have hX : lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C₂) ≤ s.lam * (s.J ^ 2 + s.lam ^ C₂) := by
      calc _ ≤ lo s.IsConvexMeasureLePred s.lam * (s.J ^ 2 + s.lam ^ C₂) := by gcongr; linarith [hlo.1]; linarith
        _ ≤ _ := by gcongr; exact hlo.2
    have mvpoly_poly_eq_lem_1986 : s.J ≤ s.J ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    have polynomial_rings_eq_lem_4406 : 2 * s.J ^ 3 ≤ s.J ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ s.J by linarith) 3]
    have polynomial_rings_eq_lem_3516 : s.lam ^ 2 * s.J ^ 2 ≤ s.J * s.J ^ 2 := by gcongr; linarith
    calc ∑ v, d.D (z v) ≤ k * (lo s.IsConvexMeasureLePred s.lam * (D₁ + D₂ + s.lam ^ C₂)) := hD
      _ ≤ k * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ ≤ s.lam * (s.lam * (s.J ^ 2 + s.lam ^ C₂)) := by gcongr
      _ = s.lam ^ 2 * s.J ^ 2 + s.lam ^ (C₂ + 2) := by ring
      _ ≤ s.J ^ 4 := by nlinarith
  refine ⟨((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1))).matrix_linear_eq_lem_3254, fun v => norm_integral_eq_of_measurable_lem (z v).matrix_linear_eq_lem_3254, log_height_finrank_le_lem_62.mono ?_ ?_, ?_⟩
  · have witt_subspace_eq_lem_336 : (k : ℝ) * R ≤ s.lam * s.lam ^ 2 := by gcongr
    have core_arithmetic_exists_lem_182 : 2 * s.lam ≤ s.lam ^ 3 := by rw [pow_succ]; nlinarith
    have matrix_linear_ne_zero_lem_334 : 2 * s.lam ^ 3 ≤ s.lam ^ 4 := by
      rw [pow_succ]; nlinarith [pow_nonneg (show (0 :     ℝ) ≤ s.lam by linarith) 3]
    have core_arithmetic_exists_lem_1208 : s.lam * s.lam ^ 2 = s.lam ^ 3 := by ring
    linarith
  · have key : k * lo s.IsConvexMeasureLePred s.lam * s.lam ^ C₂ + s.lam ^ C₃ ≤
        k * lo s.IsConvexMeasureLePred s.lam * s.lam ^ (C₂ + C₃ + 1) := by
      have h1 := convex_measure_le_lem polynomial_rings_mem_of_mvpoly_poly_lem_170 C₂ C₃
      have h2 : 1 ≤ k * lo s.IsConvexMeasureLePred s.lam := by nlinarith [hlo.1]
      have h3 : 0 ≤ s.lam ^ C₃ := by positivity
      nlinarith
    nlinarith [h_lt_hyp_1960, hD, key]
  · refine (good.core_arithmetic_eq_lem_264 (hF 𝒮 z R Q hf hz hQ artin_galois_exists_lem_838 hR h_log_hyp_64 h_sum_hyp_326)).mono (by linarith) ?_
    rintro p ⟨hg, hr⟩
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := by linarith
    refine ⟨fun v => ?_, ?_⟩
    · have e1 := (abs_le_of_prime_lem_8 (𝒮 p) (z v).matrix_linear_eq_lem_3254 (U.x p v)).trans (abs_le_of_prime_lem_4 p.1 _ _)
      exact mul_le_mul_of_nonneg_left (by linarith [hg v, hm v]) core_arithmetic_exists_lem_758
    · have e1 := abs_le_of_prime_lem_4 p.1 ((convexMeasureDef_222 z R hf hz).convex_measure_eq_lem_120 (primeDef (Q, 1)))
        ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) (U.x p) Q))
      have e2 := hr (U.x p)
      have matrix_linear_eq_lem_9940 := prime_abs_sum_le_lem hg
      have matrix_linear_eq_lem_662 : (k : ℝ) * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 6) =
        k * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 3) + 3 * k := by ring
      linarith

theorem log_eventually_lem_32 (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in val_eq_lem_8, ∀ (𝒮 : ConvexMeasureNs1988 A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : ConvexMeasureNs30 d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(absDef_16 s.IsConvexMeasureLePred) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.MatrixLinearNs108 * Real.log Q + s.lam ^ C') ∧
      ConvexMeasureNs2124 (ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1) fun p => dist (A.primeDef_126 p.1 w) ((𝒮 p).convexMeasureDef_4
        ((𝒮 p).T.PolynomialRingsNs2238 j (α - 1 / k) (mvpolyPolyDef_42 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.PolynomialRingsNs2238 j (1 / k) (U.E₂ p))) ≤
        ε₁ + ε₂ + 12 * s.convexMeasureDef_126 1 + 2 * s.IsConvexMeasureLePred * √(absDef_16 s.IsConvexMeasureLePred) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C₂, hC₂⟩ := log_eventually_lem_42 hA h₀ C₁
  refine ⟨C₂, ?_⟩
  filter_upwards [hC₂, convex_measure_le_lem_3912, convex_measure_le_lem_2518, convex_measure_le_lem_3816 2 κ, convex_measure_eventually_lem_46 8, convex_measure_le_lem_4168 hn κ, convex_measure_lt_lem_312 h₀]
    with s hC hw hp hκ h_le_hyp_11854 hb h_le_hyp_10786
  intro 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk core_arithmetic_eq_lem_1694 hQ h_log_hyp_64 hα hα' hε h_le_hyp_11480 h_le_hyp_440
  obtain ⟨polynomial_rings_eq_lem_2624, core_arithmetic_prop_lem_1342, h_le_hyp_4776⟩ := hp
  obtain ⟨hb1, hb2, h_mem_hyp_4052⟩ := hb
  have h_step_hyp_51584 : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have artin_galois_exists_lem_838 : (k : ℝ) ≤ s.lam := by linarith
  have hlo := hw.convex_measure_le_lem_1784
  have h_le_hyp_15048 : 0 < lo s.IsConvexMeasureLePred s.lam := by linarith
  obtain ⟨h, a, log_height_finrank_le_lem_62, h_step_hyp_56812⟩ :=
    hC 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) artin_galois_exists_lem_838 hQ h_log_hyp_64 ⟨by linarith, hα'⟩ h_le_hyp_11480 h_le_hyp_440
  set u := √(absDef_16 s.IsConvexMeasureLePred) / (16 * √(n : ℝ) * √s.t) with hu
  have prop_fld_734 : ε₁ + ε₂ ≤ 1 / 16 := by rcases le_or_gt (ε₁ + ε₂) 0 with h0 | h0 <;> nlinarith
  have hβ : (k : ℝ) * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂) + 6) ≤
      lo s.IsConvexMeasureLePred s.lam * √(absDef_16 s.IsConvexMeasureLePred) / (8 * √(n : ℝ) * √s.t) := by
    have e1 : (k : ℝ) * (lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂)) ≤ lo s.IsConvexMeasureLePred s.lam * u := by
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hε h_le_hyp_15048.le
    have e2 : lo s.IsConvexMeasureLePred s.lam * √(absDef_16 s.IsConvexMeasureLePred) / (8 * √(n : ℝ) * √s.t) = 2 * (lo s.IsConvexMeasureLePred s.lam * u) := by
      rw [hu]; field_simp; ring
    rw [e2]; nlinarith
  have hkp : ∀ p : PolynomialRingsNs922 C₀ s.J, k ≤ ((p.1 : ℕ)) := fun p => by
    exact_mod_cast (show (k : ℝ) ≤ ((p.1 : ℕ) : ℝ) by
      linarith [le_self_pow₀ (show 1 ≤ s.J by linarith) (show C₀ ≠ 0 by omega), p.2.1])
  have hti : s.convexMeasureDef_126 1 = s.lam⁻¹ := by simp [Sc.convexMeasureDef_126]
  have h_step_hyp_34028 : ε₁ + ε₂ + 3 * s.convexMeasureDef_126 1 < 1 := by
    rw [hti]
    have : s.lam⁻¹ ≤ 1 / 8 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_11854
    linarith
  obtain ⟨p₀, ha₀, hd₀⟩ := h_step_hyp_56812.core_arithmetic_eventually_of_abs_lem h_step_hyp_34028 h_le_hyp_10786
  have hH : norm_integral_eq_of_measurable_lem h * (∑ v, a v - norm_integral_eq_of_measurable_lem h) ≤ (1 + 3 / √s.t) * (k * lo s.IsConvexMeasureLePred s.lam ^ 2 * absDef_16 s.IsConvexMeasureLePred) :=
    sum_le_of_abs_lem_10 (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p₀) (hα := hα)
      (hα' := hα') (hE := U.deriv_norm_eventually_lem p₀) (Q := (Q : ℤ)) (𝒮 p₀).T (by linarith) h_mem_hyp_4052 hβ ha₀
      ((abs_le_of_prime_lem_8 (𝒮 p₀) h _).trans hd₀)
  set c : ℝ≥0 := ((k : ℝ≥0) * zmodDef_76 s.IsConvexMeasureLePred s.lam)⁻¹ with hc
  have h_step_hyp_41694 : (c : ℝ) = ((k : ℝ) * lo s.IsConvexMeasureLePred s.lam)⁻¹ := by
    simp [hc, zmodDef_76, Real.coe_toNNReal _ h_le_hyp_15048.le]
  have h_ne_zero_hyp_1362 : 0 < (k : ℝ) * lo s.IsConvexMeasureLePred s.lam := by positivity
  refine ⟨c • h, (log_height_finrank_le_lem_62.smul hA c).mono ?_ ?_, h_step_hyp_56812.mono le_rfl fun p hp => ?_⟩
  · rw [h_step_hyp_41694]
    have : ((k : ℝ) * lo s.IsConvexMeasureLePred s.lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
    have : 0 ≤ s.lam ^ 4 := by positivity
    nlinarith
  · rw [h_step_hyp_41694, mul_add, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1362.ne', one_mul]
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast hQ)
    have : ((k : ℝ) * lo s.IsConvexMeasureLePred s.lam)⁻¹ * (Real.log Q * (norm_integral_eq_of_measurable_lem h * (∑ v, a v - norm_integral_eq_of_measurable_lem h))) ≤
        s.MatrixLinearNs108 * Real.log Q := by
      rw [mul_left_comm, mul_comm s.MatrixLinearNs108]
      refine mul_le_mul_of_nonneg_left ?_ diff_on_diff_exists_lem_8
      rw [inv_mul_le_iff₀ h_ne_zero_hyp_1362, Sc.MatrixLinearNs108]
      calc _ ≤ (1 + 3 / √s.t) * (k * lo s.IsConvexMeasureLePred s.lam ^ 2 * absDef_16 s.IsConvexMeasureLePred) := hH
        _ = _ := by ring
    linarith
  · rw [MatrixLinearNs110.convex_measure_eq_lem_6320]
    have hd : dist (A.primeDef_126 p.1 h) ((𝒮 p).convexMeasureDef_4 (IsConvexMeasureExistsPred82 p.1 (coreArithmeticDef_22 k) (U.x p) Q)) ≤
        k * lo s.IsConvexMeasureLePred s.lam * (ε₁ + ε₂ + 6 / lo s.IsConvexMeasureLePred s.lam) := by
      refine hp.2.trans (le_of_eq ?_)
      field_simp
    have := matrix_linear_le_lem_1970 (𝒮 p) (hw := hw) (hl := by linarith) (hj := hj) (hk := hk) (hkp := hkp p)
      (hα := hα) (hα' := hα') (hE := U.deriv_norm_eventually_lem p) (Q := (Q : ℤ)) hd
    refine this.trans ?_
    have : 6 / lo s.IsConvexMeasureLePred s.lam ≤ 12 * s.convexMeasureDef_126 1 := by
      rw [hti, div_le_iff₀ h_le_hyp_15048]
      have : 0 < s.lam := by linarith
      field_simp
      linarith
    linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs64
