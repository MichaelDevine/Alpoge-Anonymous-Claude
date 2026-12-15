module
public import Proofs.CoreArithmetic.BaseArtinGalois1120
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureLePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogExpSqrt
public import Proofs.CoreArithmetic.CoreArithmeticNs3244ExpCardLe
public import Proofs.CoreArithmetic.CoreArithmeticNs872LogLe394
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648
public import Proofs.CoreArithmetic.CoreArithmeticNs3484CoreArithmetic1028
public import Proofs.CoreArithmetic.CoreArithmeticNs3484LogLeExp
public import Proofs.CoreArithmetic.CoreArithmeticNs3484LogLe4
public import Proofs.CoreArithmetic.CoreArithmeticNs3484TensorLiouvilleExists
public import Proofs.CombinatoricsGraph.CoreArithmeticNs3244CardIff8

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.ConvexMeasureNs1532

open Classical

theorem core_arithmetic_eq_lem_24452 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ArtinDedekindLSeries.ConvexMeasureNs1532.IsLogExpSqrtExistsPred := by
  obtain ⟨h_step_hyp_46326, hB⟩ := ArtinDedekindLSeries.Base.artinGaloisDef_1120 hH hT
  obtain ⟨h_step_hyp_38348, h_step_hyp_27974, K, hK1, hW⟩ := exp_card_le_lem_16 hH
  refine ⟨max h_step_hyp_46326 h_step_hyp_38348, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨coreArithmeticDef_1054, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_lt_hyp_684 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨h_lt_hyp_726, h_lt_hyp_398, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) h_lt_hyp_684 (by norm_num) le_rfl
  obtain ⟨C, C', h_step_hyp_5396, hC', hB⟩ := hB (C₂ + 4)
  have val_fld_5594 : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A val_fld_2606
  obtain ⟨Ab, h_log_hyp_526⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have h_le_hyp_11304 : 28 ≤ Ab := by rw [h_log_hyp_526]; linarith [abs_nonneg A, abs_nonneg C₁]
  have h_le_hyp_6856 : C₀ ≤ Ab := by rw [h_log_hyp_526, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, h_step_hyp_32836, hB⟩ := hB ϑ Ab val_fld_2606
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have h_eq_hyp_1636 : 1 ≤ P := by omega
  obtain ⟨h_step_hyp_50504, h_step_hyp_54078⟩ : ∃ h_step_hyp_50504 : ℕ, h_step_hyp_50504 = max h_step_hyp_27974 1 := ⟨_, rfl⟩
  have h_le_hyp_3256 : 1 ≤ h_step_hyp_50504 := by rw [h_step_hyp_54078]; exact le_max_right _ _
  have h_le_hyp_4408 : h_step_hyp_27974 ≤ h_step_hyp_50504 := by rw [h_step_hyp_54078]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = h_lt_hyp_726 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (h_step_hyp_50504 * b₀) (2 * Ab)), lt_max_of_lt_left h_step_hyp_32836, ?_⟩
  intro a
  obtain ⟨h_step_hyp_5318, artinGaloisDef_92, hB⟩ := hB a
  obtain ⟨b, supp_coeff_le_of_mvpoly_poly_lem_80⟩ : ∃ b : ℝ, b = b₀ + |a| + |h_step_hyp_5318| + 2 * h_lt_hyp_726 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, h_mem_hyp_1054⟩ : ∃ cS : ℕ, cS = coreArithmeticDef_1054 + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * h_lt_hyp_726 + |h_step_hyp_5318| + 2 * |C₁| + 20, max artinGaloisDef_92 (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨h_step_hyp_35410, hB⟩ := hB B
  obtain ⟨h_step_hyp_21266, -, hS⟩ := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.log_le_lem_394 h_step_hyp_50504 cS ϑ (10 ^ 6 * (C + P + 2)) B val_fld_2606 h_le_hyp_3256 (by omega)
  obtain ⟨h_step_hyp_60264, hN⟩ := CoreArithmeticNs3484.core_arithmetic_le_lem_2736 val_fld_2606 (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max h_step_hyp_35410 (max h_step_hyp_21266 h_step_hyp_60264), ?_⟩
  intro x hx η h_le_hyp_5626 h_step_hyp_47806 n hn1 hn2
  have h_step_hyp_16150 : h_step_hyp_60264 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨h_step_hyp_58126, h_step_hyp_23250⟩ := hN x h_step_hyp_16150
  have h_le_hyp_7894 : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_step_hyp_58126
  have h_le_hyp_12436 : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) h_step_hyp_58126
  have h_eq_hyp_6460 : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) h_step_hyp_58126
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) h_step_hyp_58126
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have h_le_hyp_15186 : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := h_step_hyp_23250.trans hn1
  have h_le_hyp_11738 : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_hyp_15186
  have h_ne_zero_hyp_1976 : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) h_le_hyp_15186
  have prop_fld_1452 : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_hyp_15186
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have h_le_hyp_6596 : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have h_le_hyp_3954 : 1 ≤ n := by omega
  have h_le_hyp_4322 : (1 : ℝ) ≤ n := by exact_mod_cast h_le_hyp_3954
  have h_le_hyp_4022 : 0 ≤ Real.log (n : ℝ) := by linarith
  have h_step_hyp_33804 : η ≤ x ^ (-(2 * Ab)) :=
    h_step_hyp_47806.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have h_step_hyp_23556 : η ≤ x ^ (-hb) := h_step_hyp_47806.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have h_mem_hyp_4296 : η ≤ x ^ (-((h_step_hyp_50504 : ℝ) * b₀)) :=
    h_step_hyp_47806.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have h_lt_hyp_1032 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) h_le_hyp_5626
  have h_le_hyp_13594 : η ≤ x⁻¹ := by
    refine h_step_hyp_33804.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_hyp_14512 : η ≤ 1 / 10 ^ 4 := h_le_hyp_13594.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_7894)
  have h_le_hyp_6070 : η ≤ 1 := by linarith
  obtain ⟨CoreArithmeticNs1070, eq, eq₁, h_le_hyp_12162, h_step_hyp_58070, heq, h_le_hyp_3394, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η h_le_hyp_5626 h_step_hyp_23556 n hn1 hn2
  obtain ⟨h_le_hyp_2576, h_step_hyp_44066⟩ := CoreArithmeticNs3484.log_le_lem_628 (n := n) h_le_hyp_3954 h_lt_hyp_398.le
  obtain ⟨h_step_hyp_34306, h2b⟩ := CoreArithmeticNs3484.core_arithmetic_le_lem_6216 h_le_hyp_6596 h_eq_hyp_1636
  obtain ⟨core_arithmetic_exists_lem_758, hX⟩ := CoreArithmeticNs3484.log_exp_le_lem_180 (n := n) h_le_hyp_3954 h_lt_hyp_398.le h_lt_hyp_1032 h_le_hyp_6070
  have h_abs_le_hyp_78 : h_lt_hyp_726 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have polynomial_rings_eq_lem_496 : 0 ≤ b := by rw [supp_coeff_le_of_mvpoly_poly_lem_80, hb₀]; positivity
  have core_arithmetic_prop_lem_3428 : 2 * h_lt_hyp_726 + |h_step_hyp_5318| + 14 ≤ b := by rw [supp_coeff_le_of_mvpoly_poly_lem_80, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have h_step_hyp_23798 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have h_le_hyp_10216 : b₀ ≤ b := by rw [supp_coeff_le_of_mvpoly_poly_lem_80]; linarith [abs_nonneg a, abs_nonneg h_step_hyp_5318]
  have hab : a ≤ b := by rw [supp_coeff_le_of_mvpoly_poly_lem_80, hb₀]; linarith [abs_nonneg C₁, abs_nonneg h_step_hyp_5318, le_abs_self a]
  have h_le_hyp_4486 : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    h_le_hyp_11738.trans ((le_self_pow₀ h_le_hyp_4322 (by omega)).trans h_step_hyp_34306)
  have log_height_finrank_log_le_lem_8 := CoreArithmeticNs3484.log_exp_le_of_abs_lem hx3 h_le_hyp_3954 hnx h_lt_hyp_398.le val_fld_5594 h_eq_hyp_6460 hP2 h2b h_abs_le_hyp_78
  have hnm := CoreArithmeticNs3484.tensor_liouville_exists_lem_112 (κ := ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊) (N := CoreArithmeticNs1070) (by linarith) h_le_hyp_3954 hnx h_lt_hyp_398.le h_step_hyp_44066
    h_step_hyp_58070 hC' h_le_hyp_12436 core_arithmetic_prop_lem_3428
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ h_le_hyp_4022)]
  have h_witt_le_hyp : Nonempty (CoreArithmeticStruct448 (1 / 20) n (Nat.clog 2 (n ^ P))) := combinatorics_graph_eq_lem_782 h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × CoreArithmeticStruct498 (Fin ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ × Fin CoreArithmeticNs1070) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, h_le_hyp_4486⟩, ((⟨0, h_le_hyp_2576⟩, ⟨0, h_le_hyp_12162⟩), Classical.choice h_witt_le_hyp))⟩,
    fun α => coreArithmeticDef_1922 η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => combinatorics_graph_le_lem_1668 _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact combinatorics_graph_prop_lem_1532 h_lt_hyp_1032 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := combinatorics_graph_prop_lem_598 (Φ := Fin ⌈((n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ × Fin CoreArithmeticNs1070) (h₀ := Nat.clog 2 (n ^ P)) h_lt_hyp_1032 h_le_hyp_14512 h_le_hyp_3954
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact CoreArithmeticNs3484.card_le_of_matrix_lem_2 (by linarith) h_le_hyp_3954 hnx h_lt_hyp_398.le polynomial_rings_eq_lem_496 h_step_hyp_44066 h_step_hyp_58070 hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ h_le_hyp_4022]
  · exact (CoreArithmeticNs3484.polynomial_rings_le_lem hK1 hC' h_le_hyp_3954 (by linarith)).2
  intro w sc h hs mvpoly_poly_supp_mem_lem_114
  subst mvpoly_poly_supp_mem_lem_114
  have hsB : LogStruct46 ce artinGaloisDef_92 B x sc h := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 (le_max_left _ _) hs
  have hsS : LogStruct46 ce (cS * ⌈b⌉₊) B x sc h := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 h_step_hyp_23798 h_le_hyp_10216 hab
    h_le_hyp_5626 h_mem_hyp_4296 hnm.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := (one_le_pow₀ val_fld_5822).trans hsS.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  have h_mem_hyp_2814 : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) h_step_hyp_26740
      linarith [Real.exp_one_lt_d9, sc.artin_galois_le_lem_1846]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have h_le_hyp_1888 := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs872.MatrixLinearNs1402.mono hx1 (show coreArithmeticDef_1054 ≤ cS by omega) h_le_hyp_4408 le_rfl hSt
  have matrix_linear_exists_lem_1318 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := CoreArithmeticNs3484.sqrt_le_lem_96 hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have absDef_164 := CoreArithmeticNs3484.log_le_of_exp_lem_40 (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ h_lt_hyp_398.le prop_fld_1452 h_le_hyp_3394 (Real.exp_pos _) hX hG
  have h_step_hyp_47996 := CoreArithmeticNs3484.abs_le_lem_698 hx1 h_le_hyp_3954 hnx hK1 h_ne_zero_hyp_1976 hP1 hP2 h_step_hyp_34306 h2b hC₀.ge h_le_hyp_6856 h_lt_hyp_1032 h_step_hyp_33804
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := CoreArithmeticNs3484.sqrt_abs_le_lem_2 hx1 (by linarith) hKx hnx h2b hP2 h_log_hyp_526.ge h_lt_hyp_1032 h_step_hyp_33804
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ × Fin CoreArithmeticNs1070) := ⟨(⟨0, h_le_hyp_2576⟩, ⟨0, h_le_hyp_12162⟩)⟩
  refine ⟨CoreArithmeticNs3484.log_le_lem_4 val_fld_5822 h_step_hyp_26740 (show cg + 1 ≤ cS by omega) hSt.log_le_fld_56 h_le_hyp_6596, ?_⟩
  refine CoreArithmeticNs3484.core_arithmetic_prop_lem_1028 infPlaceFinPlaceDiscrDef (CoreArithmeticNs3484.polynomial_rings_le_lem hK1 hC' h_le_hyp_3954 (by linarith)).1 le_rfl hcop.2.1
    (h_step_hyp_47996.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_4322 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (polynomial_rings_le_of_mvpoly_poly_lem_152.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (h_step_hyp_47426 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (MatrixLinearNs2122 := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (h_step_hyp_550 := C' * sc.n * Real.log sc.n)
      hx1 h_le_hyp_1888 ⟨by linarith, by norm_num, by norm_num, h_lt_hyp_1032, by linarith, h_le_hyp_3954, core_arithmetic_exists_lem_758⟩ core_arithmetic_exists_lem_758 (hX.trans log_height_finrank_log_le_lem_8.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?deriv_coeff_nat_deg_le_lem_2 ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?zmodDef_278 hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_4322 (by linarith)) (heq2.trans log_height_finrank_log_le_lem_8.1) heq (absDef_164.2.2.2.trans heq)
      (by rw [exp_le_lem_336]; exact absDef_164.1) absDef_164.2.1 absDef_164.2.2.1
      (CoreArithmeticNs3484.core_arithmetic_le_of_card_lem_6 hx3 hnx h_le_hyp_3954 val_fld_5594 heq2 h_step_hyp_26740 val_fld_5822 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h log_height_finrank_log_le_lem_8.2.1
      (CoreArithmeticNs3484.norm_integral_le_of_diff_on_diff_lem_6 hx3 hnx h_le_hyp_3954 h2b h_mem_hyp_2814 (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (h_step_hyp_47996.trans (Real.rpow_le_one_of_one_le_of_nonpos h_le_hyp_4322 (neg_nonpos.mpr (abs_nonneg _))))
      (polynomial_rings_le_of_mvpoly_poly_lem_152.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le infPlaceFinPlaceDiscrDef) (Nat.cast_nonneg _)) (sq_nonneg _)) h_le_hyp_4022
  case deriv_coeff_nat_deg_le_lem_2 =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-h_lt_hyp_726))⁻¹ ^ 2⌉₊ × Fin CoreArithmeticNs1070) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 infPlaceFinPlaceDiscrDef
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) h_le_hyp_4022
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) h_le_hyp_4022
  case zmodDef_278 =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) h_le_hyp_4022)]
    exact le_of_eq (by ring)

end ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs3244
