import Proofs.CoreArithmetic.CoreArithmeticNs128CoreArithmeticLog
import Proofs.PolynomialRings.CoreArithmeticNs3364PolynomialRings366
import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmetic2590

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.CoreArithmeticNs128
open PlacedTensorLiouville PlacedTensorLiouville.Heights MvPolynomial E E.CoreArithmeticNs3364 E.CoreArithmeticNs4020
open PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770 (absDef_456)

theorem core_arithmetic_lt_of_matrix_lem {Q J : ℝ} {K : ℕ} (hQ : 2 ≤ Q) (hK : 0 < K) (h_step_hyp_35326 : K ≤ Q ^ 6) (matrix_eq_zero_lem_168 : Q ^ (200 * K) ≤ J) :
    ∃ t : ℝ, Q ^ 200 ≤ t ∧ t ^ K ≤ J ∧ Real.log J ≤ t := by
  have CoreArithmeticNs3418 : 0 < Q := by linarith
  have ConvexMeasureNs1902 : 0 < J := (pow_pos CoreArithmeticNs3418 _).trans_le matrix_eq_zero_lem_168
  have K0 : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hL : 200 * (K : ℝ) * Real.log Q ≤ Real.log J := by
    have := Real.log_le_log (pow_pos CoreArithmeticNs3418 _) matrix_eq_zero_lem_168
    rw [Real.log_pow] at this
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, Real.log J = K * (x + x) := ⟨Real.log J / K / 2, by field_simp; ring⟩
  have hQx : Q ^ 100 ≤ Real.exp x := by
    rw [← Real.exp_log (pow_pos CoreArithmeticNs3418 100), Real.exp_le_exp, Real.log_pow]
    push_cast
    refine le_of_mul_le_mul_left ?_ K0
    linarith
  refine ⟨Real.exp (x + x), ?_, ?_, ?_⟩
  · rw [Real.exp_add, show 200 = 100 + 100 from rfl, pow_add]
    exact mul_le_mul hQx hQx (pow_pos CoreArithmeticNs3418 _).le (Real.exp_pos _).le
  · rw [← Real.exp_nat_mul, ← hx, Real.exp_log ConvexMeasureNs1902]
  · have h₁ : 2 * (K : ℝ) ≤ Real.exp x :=
      calc 2 * (K : ℝ) ≤ Q * Q ^ 6 := mul_le_mul hQ h_step_hyp_35326 K0.le CoreArithmeticNs3418.le
        _ = Q ^ 7 := by ring
        _ ≤ Q ^ 100 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ _ := hQx
    have h₂ : x ≤ Real.exp x := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
    rw [hx, Real.exp_add]
    calc (K : ℝ) * (x + x) = 2 * K * x := by ring
      _ ≤ 2 * K * Real.exp x := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le

theorem polynomial_rings_le_lem_114 {n Q : ℕ} (hQ : 100 ≤ Q) (hn : n ≤ Q) : coreArithmeticDef_2832 n ≤ Q ^ 6 := by
  have q : 100 * Q ≤ Q * Q := Nat.mul_le_mul_right Q hQ
  have hb : coreArithmeticDef_2600 n ≤ 220 * (Q * Q) := by
    have h₁ : (108 * n + 72) * (n + 1) ≤ 109 * Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
    have h₂ : coreArithmeticDef_1512 2000 n ≤ 20 * Q := by unfold coreArithmeticDef_1512; omega
    have h₃ : 109 * Q * (2 * Q) = 218 * (Q * Q) := by ring
    unfold coreArithmeticDef_2600
    omega
  have hc : coreArithmeticDef_388 n ≤ 230 * Q := by unfold coreArithmeticDef_388; omega
  have h₁ : coreArithmeticDef_2600 n * coreArithmeticDef_388 n ≤ 50600 * (Q * Q * Q) := (Nat.mul_le_mul hb hc).trans_eq (by ring)
  have h₂ : Q * Q ≤ Q * Q * Q := Nat.le_mul_of_pos_right _ (by omega)
  have h₃ : 100 * 100 * 100 * (Q * Q * Q) ≤ Q ^ 6 :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hQ hQ) hQ)).trans_eq (by ring)
  unfold coreArithmeticDef_2832
  omega

theorem polynomial_rings_le_lem_236 {n a : ℕ} (h : n ≤ a) : coreArithmeticDef_2832 n ≤ coreArithmeticDef_2832 a := by
  unfold coreArithmeticDef_2832 coreArithmeticDef_388 coreArithmeticDef_2600 coreArithmeticDef_1512
  gcongr

theorem polynomial_rings_prop_lem_548 (hL : IsLogCardExistsPred6) {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m a : ℕ} {J : ℝ}
    (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) (hn : T.n ≤ a) (matrix_eq_zero_lem_168 : (coreArithmeticDef_1198 a m : ℝ) ≤ J) :
    CoreArithmeticNs2322.IsPrimeExistsPred106 T s m (coreArithmeticDef_1198 a m) J := by
  obtain ⟨mvpolyPolyDef_182⟩ := G.core_arithmetic_eq_lem_4178
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  obtain ⟨-, n0, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  have mono := polynomial_rings_le_lem_236 hn
  have linear_recurrence_eq_lem_486 : 0 < coreArithmeticDef_2832 T.n := by unfold coreArithmeticDef_2832; omega
  have low : (100 * m ^ 3) ^ (200 * coreArithmeticDef_2832 T.n) ≤ coreArithmeticDef_1198 a m := Nat.pow_le_pow_right (by omega) (by omega)
  have convexMeasureDef_696 : 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ (100 * m ^ 3) ^ 200 := by
    generalize 100 * m ^ 3 = Q at hQ h_eq_hyp_8096
    have h₁ : coreArithmeticDef_1512 2000 T.n + 1 ≤ Q * Q := le_trans (by unfold coreArithmeticDef_1512; omega) (Nat.mul_le_mul_right Q hQ)
    calc 10 ^ 6 * (coreArithmeticDef_1512 2000 T.n + 1) ^ 3 ≤ Q ^ 3 * (Q * Q) ^ 3 :=
          Nat.mul_le_mul (le_trans (by norm_num) (Nat.pow_le_pow_left hQ 3)) (Nat.pow_le_pow_left h₁ 3)
      _ = Q ^ 9 := by ring
      _ ≤ Q ^ 200 := Nat.pow_le_pow_right (by omega) (by norm_num)
  obtain ⟨t, h_step_hyp_45786, hK, diff_on_diff_exists_lem_8⟩ := core_arithmetic_lt_of_matrix_lem (Q := ((100 * m ^ 3 : ℕ) : ℝ)) (J := J)
    (by exact_mod_cast le_trans (by norm_num) hQ) linear_recurrence_eq_lem_486
    ((Nat.cast_le.2 (polynomial_rings_le_lem_114 hQ h_eq_hyp_8096)).trans_eq (Nat.cast_pow _ _))
    ((Nat.cast_pow _ _).symm.trans_le ((Nat.cast_le.2 low).trans matrix_eq_zero_lem_168))
  have hT : 10 ^ 6 * ((coreArithmeticDef_1512 2000 T.n : ℝ) + 1) ^ 3 ≤ t := by
    refine le_trans ?_ h_step_hyp_45786
    rw [← Nat.cast_pow (100 * m ^ 3)]
    refine le_trans (le_of_eq ?_) (Nat.cast_le.2 convexMeasureDef_696)
    push_cast
    norm_num
  obtain ⟨s₁, s₂⟩ := core_arithmetic_prop_lem_2590.val_fld_1744 core_arithmetic_prop_lem_3032 T.n _ _ _ _ J t (core_arithmetic_prop_of_log_lem_36 hT hK diff_on_diff_exists_lem_8) hQ h_eq_hyp_8096 h_step_hyp_45786
  obtain ⟨S, num, matrix_linear_mem_of_mvpoly_poly_lem_134, sizes⟩ := hL d (ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d) T.n J t _ n0 hT hK diff_on_diff_exists_lem_8 s₁ s₂
  exact core_arithmetic_prop_lem_1310 core_arithmetic_prop_lem_3032 core_arithmetic_prop_lem_2590 ⟨num, matrix_linear_mem_of_mvpoly_poly_lem_134, hQ, n0, h_eq_hyp_8096, h_step_hyp_45786, sizes⟩ hyp
    (Nat.pow_le_pow_right (by omega) (by omega))

open CoreArithmeticNs2322 in
theorem polynomial_rings_prop_lem_1928 {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m Q : ℕ} {J : ℝ} (hH : MatrixLinearNs104 T s m) (h_lt_hyp_1466 : 0 ≤ J)
    (hF : IsPrimeExistsPred106 T s m Q J) : IsPrimeZmodExistsPred6 T s m Q J := by
  have h_eq_hyp_1614 := CombinatoricsGraphNs812.core_arithmetic_eq_lem_21142 CombinatoricsGraphNs812.abs_eq_lem_1156
  have h_eq_hyp_4186 := core_arithmetic_le_lem_4060 h_eq_hyp_1614 combinatorics_graph_eq_lem_4068 combinatorics_graph_le_lem_70 combinatorics_graph_le_lem_138 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682
  have hPl := core_arithmetic_eq_lem_10970 h_eq_hyp_1614 h_eq_hyp_4186 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 combinatorics_graph_eq_lem_5312 CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have hR : IsCoreArithmeticLePred192 := core_arithmetic_eq_lem_8570 hPl CombinatoricsGraphNs812.abs_eq_lem_1156 combinatorics_graph_le_lem_138 combinatorics_graph_le_lem_70 combinatorics_graph_eq_lem_4776 CombinatoricsGraphNs812.abs_eq_lem_506 CombinatoricsGraphNs812.core_arithmetic_mem_lem_698 combinatorics_graph_eq_lem_5312
    CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 CombinatoricsGraphNs812.core_arithmetic_eq_lem_14046
  have h_eq_hyp_1778 : IsPrimeAbsZmodEqZeroPred2 := CombinatoricsGraphNs812.core_arithmetic_eq_lem_18320 zmod_eq_zero_lem_90 core_arithmetic_prop_lem_3032.IsCombinatoricsGraphIffPred16 core_arithmetic_eq_lem_11592
  have hT := hH.wf
  intro M hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, h_step_hyp_36240⟩ := hF M hM h_matrix_hyp_10
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨L, hL⟩ := h_step_hyp_36240 y e hV
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, h_step_hyp_26672⟩ := hL
  refine ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, fun y' hy' => ?_⟩
  have h0 := core_arithmetic_eq_zero_lem_798 T _ J q y e p y' hT hV hy'
  have hrd := h_eq_hyp_1778 T s m _ _ _ L hH (by positivity) le_rfl p W ζ σ E y' h0 (h_step_hyp_26672 y' hy')
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_eq_lem_2314 T _ J q y e hT h_lt_hyp_600 hV
  have hk : 1 ≤ T.k := hT.card.2.2
  intro r hr
  have h_eq_hyp_6812 := hR T s m _ _ _ L hH (by positivity) (by have : 0 ≤ m ^ 3 := Nat.zero_le _; omega) r hr
  obtain ⟨-, -, -, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hT T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, norm_le_lem_480⟩ := hrd r hr
  have ht := core_arithmetic_eq_lem_23752 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (ConvexMeasureNs2062.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity) (fun f hf => (hc f hf).1)
    hr1 norm_le_lem_480 h_eq_hyp_6812
  have he := core_arithmetic_le_lem_5138 T.k m _ r.γ s.N hk hH.k hH.core_arithmetic_mem_lem_184 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  exact ht.trans (add_le_add le_rfl he)

open CoreArithmeticNs2322 in
theorem witt_subspace_le_lem_1042 : IsCoreArithmeticEqPred2650 := by
  intro hL T a hT hτ hι hn
  have hk : 1 ≤ T.k := hT.card.2.2
  have h_le_hyp_14932 : T.k + 1 ≤ 20 * T.k ^ 4 := (core_arithmetic_lt_lem_844 T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, h_norm_lt_hyp_12, hsN, h_sqrt_le_hyp_74, hs⟩ := prime_zmod_le_of_card_lem_2 T.dep T.n a (20 * T.k ^ 4) hT.ne hT.dep hι hn (by omega)
  obtain ⟨-, artin_galois_eq_lem_8704, h_measurable_hyp_14, hmN⟩ := core_arithmetic_lt_lem_844 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN h_sqrt_le_hyp_74
  intro J matrix_eq_zero_lem_168 M hM h_matrix_hyp_10
  have hJ1 : ((coreArithmeticDef_1198 a (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) : ℕ) : ℝ) ≤ J := matrix_eq_zero_lem_168
  have h_lt_hyp_1466 : 0 ≤ J := le_trans (Nat.cast_nonneg _) hJ1
  have h_step_hyp_27176 : Arithmetic2.artinGaloisDef M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    h_matrix_hyp_10.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast artin_galois_eq_lem_8704) h_lt_hyp_1466)
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, hy⟩ := polynomial_rings_prop_lem_1928 ⟨hT, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩ h_lt_hyp_1466
    (polynomial_rings_prop_lem_548 hL ⟨hT, hτ, artin_galois_eq_lem_8704, h_measurable_hyp_14, h_norm_lt_hyp_12, hsN, hmN⟩ hn hJ1) M hM h_step_hyp_27176
  have h_lt_hyp_600 : 0 < J := core_arithmetic_eq_zero_lem_482 q J hq h_lt_hyp_1466 norm_le_lem_540
  refine ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, fun y e hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, E, h_step_hyp_3920, h_step_hyp_10822, hU, h_eq_hyp_9184, h_le_hyp_3124, hR⟩ := hy y e hV
  obtain ⟨h_le_hyp_13218, prop_fld_854, hkp, h_diff_on_diff_hyp_34⟩ :=
    core_arithmetic_lt_lem_570 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl h_sqrt_le_hyp_74 hsN h_eq_hyp_9184 h_le_hyp_3124
  refine ⟨p, hp, s.N * σ, h_step_hyp_3920, hkp, h_le_hyp_13218, prop_fld_854, fun y' hy' => ?_⟩
  obtain ⟨h_ne_zero_hyp_608, h_step_hyp_43110⟩ := hs p W ζ σ E y' h_step_hyp_10822 hU h_diff_on_diff_hyp_34 h_le_hyp_3124
  have h_step_hyp_53930 := hR y' hy'
  have core_arithmetic_prop_of_abs_lem_6 := core_arithmetic_eq_lem_2314 T _ J q y e hT h_lt_hyp_600 hV
  intro r hr
  obtain ⟨hS, hK, h_step_hyp_15320, h_le_hyp_8336, h_le_hyp_5806, hlen, matrix_linear_eq_lem_8968⟩ := CombinatoricsGraphNs812.core_arithmetic_le_lem_5682 T hT (20 * T.k ^ 4) (by omega) r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h_eq_hyp_8490 := core_arithmetic_prop_of_abs_lem_6 r hr f hf
    have h2' := matrix_linear_eq_lem_8968 f hf
    refine ⟨mul_nonneg h_eq_hyp_8490.1 h2'.1, ?_⟩
    have := mul_le_mul h_eq_hyp_8490.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨val_fld_5594, hC⟩ := abs_le_lem_1204 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have h_sum_hyp_8 := core_arithmetic_le_lem_3812 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl h_ne_zero_hyp_608 val_fld_5594 hC h_le_hyp_8336 h_le_hyp_5806
  have h_lt_hyp_936 : 0 < G.zmodDef_352 s ζ E σ := by
    by_contra h
    push_neg at h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * G.zmodDef_352 s ζ E σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have h_step_hyp_46938 : absDef_456 r.S = 1 := rfl
  have ht := CombinatoricsGraphNs812.core_arithmetic_eq_lem_19132 r.pl (fun f => Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J * f.g)
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' f.P))
    (fun f => ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S f.P)
    (fun f => Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (ConvexMeasureNs2062.rel (G.zmodDef_250 s ζ E σ y' r.S) (G.zmodDef_250 s ζ E σ y' (r.K T.o)))
    (Arithmetic2.IsConvexMeasureLePred102 p T.dep (s.N * σ) y' r.S (r.K T.o)) (G.zmodDef_352 s ζ E σ) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) h_lt_hyp_936 (by positivity) (fun f hf => (hc f hf).1)
    (h_step_hyp_43110 _ _ hS hK (by rw [h_step_hyp_46938]; omega))
    (fun f hf => ⟨h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.1 (by have := (matrix_linear_eq_lem_8968 f hf).2.2.2.1; rw [h_step_hyp_46938]; omega),
      h_step_hyp_43110 _ _ hS (matrix_linear_eq_lem_8968 f hf).2.2.2.2 (by rw [h_step_hyp_46938]; show 1 + 1 ≤ _; omega)⟩)
    (h_step_hyp_53930 r hr)
  exact ht.trans (add_le_add le_rfl h_sum_hyp_8)

end Arithmetic2.CoreArithmeticNs128
