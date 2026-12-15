module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.CoreArithmeticNs932Zmod18
public import Proofs.ConvexMeasure.ConvexMeasureNs838ConvexMeasureExists
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville.MatrixLinearNs370

def _root_.AnalyticZeroFree.CoreArithmeticNs3364.coreArithmeticDef_2724 (sc : CoreArithmeticNs3364) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60
  artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846
  polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844
  polynomial_rings_lt_lem_40 := sc.polynomial_rings_lt_lem_40
  tot_deg_le_lem_36 := sc.tot_deg_le_lem_36
  core_arithmetic_lt_lem_244 := by have := sc.core_arithmetic_lt_lem_244; positivity
  prop_fld_2020 := by have := sc.core_arithmetic_lt_lem_244; have := sc.prop_fld_2020; linarith
  prop_fld_1558 := sc.prop_fld_1558

def _root_.AnalyticZeroFree.CoreArithmeticNs3364.IsExpLePred26 (sc : CoreArithmeticNs3364) : CoreArithmeticNs3364 := sc.coreArithmeticDef_2724.coreArithmeticDef_2724

theorem CoreArithmeticNs1066.exp_eventually_lem_18 {c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : CoreArithmeticNs1066 c B x sc h) (g : CoreArithmeticNs2422)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (h_le_hyp_7728 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : ConvexMeasureNs326 c (sc.artinGaloisDef_744 m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.tot_deg_le_lem_36, hs.prop_fld_1580⟩, hK, h_le_hyp_7728, hs.prop_fld_1688, hs.convex_measure_le_lem_1784, hs.prop_fld_1558, hs.prop_fld_1294, hs.thin, hs.artin_galois_le_lem_1012⟩

theorem _root_.AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.core_arithmetic_eq_lem_21372 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.ConvexMeasureNs1206 sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : ConvexMeasureNs1910 m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.ConvexMeasureNs1206 (sc.artinGaloisDef_744 m h1 hm.le).IsExpLePred26 q a, J'.Y = J.Y := by
  have hτ := sc.core_arithmetic_lt_lem_244
  have h_mem_hyp_2608 : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have prod_prop_lem : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have h_le_hyp_6946 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg h_mem_hyp_2608 m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 h_mem_hyp_2608) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.log_le_fld_12⟩, rfl⟩
  · have h := J.names X hX
    refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_26672⟩ := ArtinDedekindLSeries.CoreArithmeticNs932.zmod_eq_of_prime_lem_70 hX P hm.le hE
    have h_step_hyp_49020 : (P : ℝ) ≤ sc.Y := (sc.computable_exists_lem_38 P hP).2
    have h_mem_hyp_3346 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_hyp_49020 _
    have h_sum_hyp_8 : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have h_step_hyp_398 : ConvexMeasureNs634 sc.τ E' (core_arithmetic_iff_lem_206 X) := h_exp_le_hyp_114.mono h_sum_hyp_8
    have hd := hQ E' h_step_hyp_398
    have hcone : w.cone_2 P sc.n a E' = w.cone_2 P m a E := by
      unfold CombinatoricsGraphNs232.cone_2
      split_ifs with h7
      · rw [(Cone.convex_measure_eq_lem_5850 (w.sys P h7) ha hm.le h_step_hyp_398.deriv_norm_eventually_lem).2]
        rw [show (zmodZmodDef (P : ℕ) m ∘ E') = E from funext h_step_hyp_26672]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.IsCoreArithmeticLtPred22 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.ConvexMeasureNs1206 (sc.artinGaloisDef_744 m h1 hm) q a) (ha : ConvexMeasureNs1910 m a)
    (prod_prop_lem : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.ConvexMeasureNs1206 sc.coreArithmeticDef_2724 q a, J'.Y = J.Y := by
  have hτ := sc.core_arithmetic_lt_lem_244
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 ha hm, J.le_one, J.supp, prod_prop_lem, J.log_le_fld_12⟩, rfl⟩
  have h := J.names X hX
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have h_step_hyp_40588 : ConvexMeasureNs634 sc.τ (fun ω => zmodZmodDef (P : ℕ) m (E ω)) (core_arithmetic_iff_lem_206 X) := by
    refine ⟨ConvexMeasureNs1282.convex_measure_le_lem_882 hm hE.deriv_norm_eventually_lem, le_trans (ConvexMeasureNs72.convex_measure_iff_lem_124 ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω coeff_ne_zero_of_val_lem heq
    apply coeff_ne_zero_of_val_lem
    simp only [matrixLinearDef_666] at heq ⊢
    rw [heq]
    exact zmod_eq_of_prime_lem_82 hm _
  have hd := hQ _ h_step_hyp_40588
  have hcone : w.cone_2 P sc.n a E = w.cone_2 P m a (fun ω => zmodZmodDef (P : ℕ) m (E ω)) := by
    unfold CombinatoricsGraphNs232.cone_2
    split_ifs with h7
    · rw [(Cone.convex_measure_eq_lem_5850 (w.sys P h7) ha hm hE.deriv_norm_eventually_lem).2]
      rfl
    · rfl
  show dist (w.A.primeDef_126 P (J.Y X)) (w.cone_2 P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem ConvexMeasureNs30.log_card_sum_le_lem {c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h h' : ℝ} (hs : ConvexMeasureNs30 (c + 1) B x sc h) (hx : 1 ≤ x)
    (h_step_hyp_26740 : h / 3 ≤ h') (h_log_height_hyp : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    CoreArithmeticNs1066 c B x (sc.artinGaloisDef_744 m h1 hm).IsExpLePred26 h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ val_fld_5822 (Nat.le_succ c)
  have h_lt_hyp_1728 : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.prop_fld_1688
  have h_step_hyp_4462 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ val_fld_5822
  have h_le_hyp_2020 : 0 < h := by linarith
  have h_lt_hyp_2010 : 0 < h' := by linarith
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) val_fld_5822
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h_log_height_hyp (by linarith)) c).trans
      (pow_le_pow_right₀ h_mem_hyp_2814 (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.artin_galois_le_lem_1846
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.tot_deg_le_lem_36.trans (inv_anti₀ h_lt_hyp_1728 h_mem_hyp_1064)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_step_hyp_26740
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr h_le_hyp_2020
    have core_arithmetic_eq_lem_23628 := hs.prop_fld_1028
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.convex_measure_le_lem_1784
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.prop_fld_1558
  · exact hs.prop_fld_1294
  · show sc.ω.CoreArithmeticNs198 ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ h_lt_hyp_1728 h_mem_hyp_1064]
  · exact hs.artin_galois_le_lem_1012
  · exact hs.log_le_fld_68
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.prop_fld_2206
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.polynomial_rings_le_lem_1844]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.prop_fld_1084


theorem ConvexMeasureNs30.core_arithmetic_le_lem_4920 {c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h h' : ℝ} (hs : ConvexMeasureNs30 (c + 1) B x sc h)
    (h_step_hyp_26740 : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_hyp_4462 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ val_fld_5822
  have h_le_hyp_2020 : 0 < h := by linarith [hs.prop_fld_1688]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) h_step_hyp_26740
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr h_le_hyp_2020
  have core_arithmetic_eq_lem_23628 := hs.prop_fld_1028
  have h_dvd_hyp_98 : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.AnalyticZeroFree.CoreArithmeticNs3364.coreArithmeticDef_412 (sc : CoreArithmeticNs3364) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60
  artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846
  polynomial_rings_le_lem_1844 := sc.polynomial_rings_le_lem_1844
  polynomial_rings_lt_lem_40 := h0
  tot_deg_le_lem_36 := h1
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := h2
  prop_fld_1558 := h3

theorem ConvexMeasureNs30.coreArithmeticDef_412 {c : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hs : ConvexMeasureNs30 c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : ConvexMeasureNs30 c B x (sc.coreArithmeticDef_412 e' h0 h1 h2 h3) h :=
  ⟨hs.artin_galois_le_lem_1846, hs.n_eq, he, hs.prop_fld_1580, hs.prop_fld_1028, hs.prop_fld_1688, hs.convex_measure_le_lem_1784, hs.prop_fld_1558, hs.prop_fld_1294, hs.thin, hs.artin_galois_le_lem_1012,
    hs.log_le_fld_68, hs.prop_fld_2206, hs.prop_fld_1084⟩

end ArtinDedekindLSeries
