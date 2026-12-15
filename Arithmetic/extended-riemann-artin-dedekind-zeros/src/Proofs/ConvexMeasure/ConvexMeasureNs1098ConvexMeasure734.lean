module
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeCombinatoricsGraphEq

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1098

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

private def convexMeasureDef_734 (sc : CoreArithmeticNs3364) (hG : 4 * sc.T ≤ sc.G) (he : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹)
    (hτ : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4) : CoreArithmeticNs3364 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ 6)⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  computable_exists_lem_38 := sc.computable_exists_lem_38
  core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838
  log_le_fld_60 := sc.log_le_fld_60.trans (by linarith [sc.artin_galois_le_lem_1846])
  artin_galois_le_lem_1846 := by linarith [sc.artin_galois_le_lem_1846]
  polynomial_rings_le_lem_1844 := hG
  polynomial_rings_lt_lem_40 := by have := sc.artin_galois_le_lem_1846; positivity
  tot_deg_le_lem_36 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.artin_galois_le_lem_1846]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by norm_num))
  core_arithmetic_lt_lem_244 := sc.core_arithmetic_lt_lem_244
  prop_fld_2020 := hτ
  prop_fld_1558 := by
    have h_ne_zero_hyp_1506 : 0 ≤ sc.G := by linarith [sc.artin_galois_le_lem_1846, sc.polynomial_rings_le_lem_1844]
    refine le_trans (pow_le_pow_left₀ (by have := sc.artin_galois_le_lem_1846; positivity) ?_ 20) sc.prop_fld_1558
    exact div_le_div_of_nonneg_left h_ne_zero_hyp_1506 sc.polynomial_rings_lt_lem_40 he

private theorem core_arithmetic_le_lem_2884 {c j : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {T'' : ℝ} (hW : ArtinGaloisNs1314 c sc g sc.T)
    (h_step_hyp_26376 : sc.T ≤ T'') (deriv_coeff_nat_deg_le_lem_6 : T'' ^ j ≤ sc.T ^ c) (hb : (g.β * T'') ^ j ≤ (g.β * sc.T) ^ c) :
    ArtinGaloisNs1314 j sc g T'' := by
  obtain ⟨h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98⟩ := hW
  have val_fld_2864 : 0 < T'' := by linarith [sc.artin_galois_le_lem_1846]
  refine ⟨h1.trans h_step_hyp_26376, h2.trans h_step_hyp_26376, deriv_coeff_nat_deg_le_lem_6.trans h3, hb.trans h4, hb.trans h5, core_arithmetic_eq_lem_23628, fun P hP => ?_, h_dvd_hyp_98⟩
  obtain ⟨hl, hr⟩ := h7 P hP
  refine ⟨hl, hr.trans ?_⟩
  have : (sc.T ^ c)⁻¹ ≤ (T'' ^ j)⁻¹ := inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6
  gcongr

private theorem convex_measure_le_lem_4370 {x : ℝ} (hx : 5 ≤ x) : x ^ 2 + 1 ≤ x ^ 4 ∧ 4 * x ^ 3 + 1 ≤ x ^ 4 := by
  have h2 : 25 ≤ x ^ 2 := by nlinarith
  have h3 : 125 ≤ x ^ 3 := by nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hx (by positivity : (0 : ℝ) ≤ x ^ 3)]

set_option maxHeartbeats 800000 in
theorem CoreArithmeticStruct82 (hS : IsExpGaloisExistsPred) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      MatrixLinearNs708 c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      MatrixLinearNs708 k (polyDef_24 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], Real.log Q₀ ≤ (polyDef_24 sc k hG he).T / 2 →
      ∀ (J : w.ConvexMeasureNs1206 sc Q a) (J₀ : w.ConvexMeasureNs1206 (polyDef_24 sc k hG he) Q₀ a),
      ∃ (S : CoreArithmeticNs3364) (Q₂ : ℕ) (_ : NeZero Q₂), S.T = 4 * sc.T ∧ S.e ≤ (sc.T ^ 6)⁻¹ ∧
        S.τ ≤ (sc.T ^ 12)⁻¹ ∧ 4 * (Q : ℝ) ≤ S.τ * Q₂ ∧ 4 * (Q₀ : ℝ) ≤ S.τ * Q₂ ∧
        (Q₂ : ℝ) ≤ Real.exp S.T ∧ Nonempty (w.ConvexMeasureNs1206 S Q₂ a) ∧ (∃ J' : w.ConvexMeasureNs1206 S Q a, J'.Y = J.Y) ∧
        ∃ J₀' : w.ConvexMeasureNs1206 S Q₀ a, J₀'.Y = J₀.Y := by
  obtain ⟨cH, hH⟩ := log_card_le_of_galois_lem hS
  obtain ⟨C, hC⟩ : ∃ C : ℕ, C = 13 * cH + 60 := ⟨_, rfl⟩
  refine ⟨C, ?_⟩
  intro k hk w sc g q₀ l L m a q _ h_closed_hyp_32 hG he _ Q _ h_log_hyp_64 Q₀ _ h_log_le_hyp_1158 J J₀
  obtain ⟨⟨⟨artin_galois_eq_lem_7246, h_mem_hyp_2884⟩, hW⟩, h_cont_hyp_150, -, -, -, -, hm, hst, hle, hon, -, -, -⟩ := h_closed_hyp_32
  have hT := sc.artin_galois_le_lem_1846
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  have val_fld_2864 : 0 < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ val_fld_5822
  have hA : 4 * sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_hyp_53676 : ∀ j : ℕ, (4 * sc.T) ^ j ≤ sc.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hA j
  have h_mem_hyp_1064 : ∀ j : ℕ, j ≤ C → sc.T ^ j ≤ sc.T ^ C := fun j hj => pow_le_pow_right₀ val_fld_5822 hj
  have h_le_hyp_12984 : ∀ j : ℕ, j ≤ C → (g.β * sc.T) ^ j ≤ (g.β * sc.T) ^ C := fun j hj => pow_le_pow_right₀ h_mem_hyp_3552 hj
  have h_mvpoly_poly_mem_hyp_4 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ (13 * cH) := by
    rw [pow_mul]
    apply pow_le_pow_left₀ (by positivity)
    calc g.β * (4 * sc.T) ^ 6 ≤ g.β * sc.T ^ 12 := mul_le_mul_of_nonneg_left (h_step_hyp_53676 6) (by linarith)
      _ ≤ g.β ^ 13 * sc.T ^ 13 :=
          mul_le_mul (le_self_pow₀ hβ (by norm_num)) (pow_le_pow_right₀ val_fld_5822 (by norm_num)) (by positivity)
            (by positivity)
      _ = (g.β * sc.T) ^ 13 := (mul_pow _ _ _).symm
  have h_mem_hyp_2310 : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ (g.β * sc.T) ^ C := h_mvpoly_poly_mem_hyp_4.trans (h_le_hyp_12984 _ (by omega))
  have deriv_coeff_nat_deg_le_lem_6 : ((4 * sc.T) ^ 6) ^ cH ≤ sc.T ^ C := by
    rw [← pow_mul]; exact (h_step_hyp_53676 _).trans (h_mem_hyp_1064 _ (by omega))
  have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; linarith)
  have h_step_hyp_34098 : sc.τ ≤ (sc.T ^ C)⁻¹ := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h1.trans he1) (by norm_num)
    exact sc.prop_fld_2020.trans (h2.trans (h1.trans artin_galois_eq_lem_7246))
  have h_le_hyp_8408 : ((4 * sc.T) ^ (k + 1))⁻¹ ≤ ((4 * sc.T) ^ 6)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) (by omega))
  have artin_galois_eq_lem_10008 : sc.e ≤ ((4 * sc.T) ^ 6)⁻¹ := by linarith [sc.polynomial_rings_lt_lem_40]
  have h_mem_hyp_1942 : sc.τ ≤ (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 := by
    have h_eq_hyp_1758 : (((4 * sc.T) ^ 6)⁻¹ / (4 * sc.T)) ^ 4 = ((4 * sc.T) ^ 28)⁻¹ := by
      field_simp
    rw [h_eq_hyp_1758]
    exact h_step_hyp_34098.trans (inv_anti₀ (by positivity) ((h_step_hyp_53676 28).trans (h_mem_hyp_1064 _ (by omega))))
  have val_fld_2790 : 4 * sc.T ≤ sc.G := by linarith
  have hmax : max (4 * sc.T) (sc.G ^ ((1 : ℝ) / 10)) ≤ sc.G := by
    have val_fld_2938 : 1 ≤ sc.G := by linarith
    refine max_le val_fld_2790 ?_
    calc sc.G ^ ((1 : ℝ) / 10) ≤ sc.G ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_2938 (by norm_num)
      _ = sc.G := Real.rpow_one _
  have hx2 : Real.exp (2 * sc.T) = Real.exp sc.T ^ 2 := by
    have := Real.exp_nat_mul sc.T 2; push_cast at this; exact this
  have h_le_hyp_7894 : Real.exp (4 * sc.T) = Real.exp sc.T ^ 4 := by
    have := Real.exp_nat_mul sc.T 4; push_cast at this; exact this
  have hQ : (Q : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
    rw [← hx2, ← Real.exp_log h_ne_zero_hyp_604]
    exact Real.exp_le_exp.2 (by linarith)
  have h_step_hyp_43780 : (Q₀ : ℝ) ≤ Real.exp sc.T ^ 2 := by
    have h_ne_zero_hyp_604 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
    rw [← hx2, ← Real.exp_log h_ne_zero_hyp_604]
    exact Real.exp_le_exp.2 (h_log_le_hyp_1158.trans (by show 4 * sc.T / 2 ≤ 2 * sc.T; linarith))
  have h_le_hyp_3136 : 1 ≤ sc.lo := (one_le_pow₀ h_mem_hyp_3552).trans hW.2.2.2.1
  have h_le_hyp_11368 : 1 ≤ sc.Y := h_le_hyp_3136.trans sc.combinatorics_graph_le_lem_1604
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.core_arithmetic_le_lem_838
  have h_log_le_hyp_808 : 0 ≤ Real.log sc.Y := Real.log_nonneg h_le_hyp_11368
  have h_log_hyp_74 : Real.log sc.Y ≤ sc.T := le_trans (le_mul_of_one_le_left h_log_le_hyp_808 hn1) sc.log_le_fld_60
  have h_step_hyp_6890 : sc.Y ≤ Real.exp sc.T := by
    rw [← Real.exp_log (by linarith : (0 : ℝ) < sc.Y)]; exact Real.exp_le_exp.2 h_log_hyp_74
  have h_step_hyp_32994 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    rw [← Real.exp_log (pow_pos (by linarith) _ : (0 : ℝ) < sc.Y ^ sc.n)]
    exact Real.exp_le_exp.2 (by rw [Real.log_pow]; exact sc.log_le_fld_60)
  have h_step_hyp_41848 : g.β ≤ Real.exp sc.T := by
    have : g.β ≤ (g.β * sc.T) ^ C :=
      (le_mul_of_one_le_right (by linarith) val_fld_5822).trans (le_self_pow₀ h_mem_hyp_3552 (by omega))
    exact this.trans (hW.2.2.2.1.trans (sc.combinatorics_graph_le_lem_1604.trans h_step_hyp_6890))
  have hbx : (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T :=
    h_mem_hyp_2310.trans (hW.2.2.2.1.trans (sc.combinatorics_graph_le_lem_1604.trans h_step_hyp_6890))
  have h_step_hyp_2630 : (Real.exp sc.T)⁻¹ ≤ sc.τ := (inv_anti₀ (by linarith) h_step_hyp_41848).trans h_mem_hyp_2884
  have h_eq_hyp_2324 : 5 ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
  have hxpos : 0 < Real.exp sc.T := Real.exp_pos _
  obtain ⟨h4, h_eq_hyp_9418⟩ := convex_measure_le_lem_4370 h_eq_hyp_2324
  obtain ⟨Q₂, hQ₂⟩ : ∃ Q₂ : ℕ, Q₂ = ⌊Real.exp sc.T ^ 4⌋₊ := ⟨_, rfl⟩
  have h_lt_hyp_2098 : Real.exp sc.T ^ 4 - 1 ≤ Q₂ := by
    rw [hQ₂]; linarith [Nat.lt_floor_add_one (Real.exp sc.T ^ 4)]
  have h_le_hyp_14644 : (Q₂ : ℝ) ≤ Real.exp (4 * sc.T) := by
    rw [hQ₂, h_le_hyp_7894]; exact Nat.floor_le (by positivity)
  have h_step_hyp_11076 : 0 < Q₂ := by
    have : (0 : ℝ) < Q₂ := by have := pow_pos hxpos 2; linarith
    exact_mod_cast this
  have h_step_hyp_7396 : NeZero Q₂ := ⟨h_step_hyp_11076.ne'⟩
  have h_eq_hyp_322 : 4 * Real.exp sc.T ^ 2 ≤ sc.τ * Q₂ := by
    have h2 : 4 * Real.exp sc.T ^ 2 ≤ (Real.exp sc.T)⁻¹ * Q₂ := by
      rw [le_inv_mul_iff₀ hxpos]
      have : Real.exp sc.T * (4 * Real.exp sc.T ^ 2) = 4 * Real.exp sc.T ^ 3 := by ring
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_right h_step_hyp_2630 (Nat.cast_nonneg _))
  have h_le_hyp_1480 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Q₂ := by
    have h1 : sc.Y ^ sc.n * (g.β * (4 * sc.T) ^ 6) ^ cH ≤ Real.exp sc.T * Real.exp sc.T :=
      mul_le_mul h_step_hyp_32994 hbx (by positivity) (by positivity)
    have : Real.exp sc.T * Real.exp sc.T = Real.exp sc.T ^ 2 := by ring
    linarith
  let S := convexMeasureDef_734 sc val_fld_2790 artin_galois_eq_lem_10008 h_mem_hyp_1942
  have h_step_hyp_26376 : 4 * sc.T ≤ (4 * sc.T) ^ 6 := le_self_pow₀ (by linarith) (by norm_num)
  have h_step_hyp_42556 : ArtinGaloisNs1314 cH sc g ((4 * sc.T) ^ 6) := core_arithmetic_le_lem_2884 hW (by linarith) deriv_coeff_nat_deg_le_lem_6 h_mem_hyp_2310
  have h_step_hyp_20798 : ArtinGaloisNs1314 cH S g ((4 * sc.T) ^ 6) := h_step_hyp_42556
  have h_sum_hyp_174 : ConvexMeasureNs1910 sc.n a := ⟨hst.1, hst.2.1, hst.2.2.1, fun j hj => hst.2.2.2 j (hm.trans hj)⟩
  have h_le_hyp_5118 : Nonempty (w.ConvexMeasureNs1206 S Q₂ a) :=
    hH w S g ((4 * sc.T) ^ 6) h_step_hyp_26376 le_rfl h_step_hyp_20798 (h_mem_hyp_2310.trans h_cont_hyp_150) (h_step_hyp_34098.trans (inv_anti₀ (by positivity) deriv_coeff_nat_deg_le_lem_6)) h_mem_hyp_2884
      a Q₂ h_sum_hyp_174 hon hle h_le_hyp_1480 h_le_hyp_14644
  obtain ⟨J', hJ'⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w J (sc' := S) rfl rfl rfl rfl (show sc.T ≤ 4 * sc.T by linarith)
    artin_galois_eq_lem_10008 le_rfl le_rfl J.hat
  obtain ⟨J₀', h_matrix_det_ne_zero_hyp_8⟩ := CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w J₀ (sc' := S) rfl rfl rfl rfl (le_refl (4 * sc.T)) h_le_hyp_8408 hmax le_rfl
    J₀.hat
  refine ⟨S, Q₂, inferInstance, rfl, ?_, ?_, ?_, ?_, h_le_hyp_14644, h_le_hyp_5118, ⟨J', hJ'⟩, J₀', h_matrix_det_ne_zero_hyp_8⟩
  · show ((4 * sc.T) ^ 6)⁻¹ ≤ (sc.T ^ 6)⁻¹
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ val_fld_2864.le (by linarith) 6)
  · show sc.τ ≤ (sc.T ^ 12)⁻¹
    exact h_step_hyp_34098.trans (inv_anti₀ (by positivity) (h_mem_hyp_1064 _ (by omega)))
  · show 4 * (Q : ℝ) ≤ sc.τ * Q₂
    linarith
  · show 4 * (Q₀ : ℝ) ≤ sc.τ * Q₂
    linarith

end ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1098
