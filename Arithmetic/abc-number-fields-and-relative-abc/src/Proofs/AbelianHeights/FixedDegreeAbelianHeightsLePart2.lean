import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrixPart2

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

variable {F : Type} [Field F] [NumberField F] {s r : ℕ}

private theorem abelian_heights_le_lem_1176 {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) :
    a ≤ (⌈a / l⌉₊ : ℝ) * l ∧ (⌈a / l⌉₊ : ℝ) * l ≤ a + l := by
  have h1 := Nat.le_ceil (a / l)
  have h2 := Nat.ceil_lt_add_one (div_nonneg ha hl.le)
  constructor
  · calc a = a / l * l := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hl.le
  · calc (⌈a / l⌉₊ : ℝ) * l ≤ (a / l + 1) * l := mul_le_mul_of_nonneg_right h2.le hl.le
      _ = a + l := by field_simp

private theorem log_le_lem_1562 (d : WittSubspaceFactorsNs F s r) (hx : 0 ≤ d.J / (10 * d.K * d.T)) :
    d.J / (10 * d.K * d.T) ≤ d.logDef_26 ∧ d.logDef_26 ≤ d.J / (10 * d.K * d.T) + 1 := by
  set x := d.J / (10 * d.K * d.T) with h_step_hyp_6264
  have hc : Real.exp x ≤ (⌈Real.exp x⌉₊ : ℝ) := Nat.le_ceil _
  have hc' : (⌈Real.exp x⌉₊ : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have he1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have matrix_linear_eq_lem_6442 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have mvpoly_poly_ideal_exists_lem_42 : Real.exp x + 1 ≤ Real.exp (x + 1) := by
    rw [Real.exp_add]; nlinarith
  have hpos : 0 < (⌈Real.exp x⌉₊ : ℝ) := lt_of_lt_of_le (Real.exp_pos x) hc
  unfold WittSubspaceFactorsNs.logDef_26 WittSubspaceFactorsNs.tensorLiouvilleDef_6
  rw [← h_step_hyp_6264]
  constructor
  · calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos x) hc
  · calc Real.log (⌈Real.exp x⌉₊ : ℝ) ≤ Real.log (Real.exp (x + 1)) :=
          Real.log_le_log hpos (hc'.le.trans mvpoly_poly_ideal_exists_lem_42)
      _ = x + 1 := Real.log_exp _

private def IsSumLePred10 (d : WittSubspaceFactorsNs F s r) (n : ℕ) : ℝ := if h : n < s then d.L ⟨n, h⟩ else 0

private theorem sum_lt_lem_124 (f : ℕ → ℝ) {m n : ℕ} (h : m ≤ n) :
    ∑ i : Fin n with i.val < m, f i = ∑ i ∈ Finset.range m, f i := by
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i < m then f i else 0) n,
    ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private theorem sum_lt_lem_62 (d : WittSubspaceFactorsNs F s r) {j : ℕ} (hj : j ≤ s) :
    ∑ k : Fin s with k.val < j, d.L k = ∑ i ∈ Finset.range j, IsSumLePred10 d i := by
  rw [← sum_lt_lem_124 (IsSumLePred10 d) hj]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [IsSumLePred10, k.2]

private theorem log_le_lem_338 (d : WittSubspaceFactorsNs F s r) (hl : 0 < d.logDef_26) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (i : Fin (s + r)) (hij : i.val < j) (his : i.val < s) :
    d.L ⟨i, his⟩ + ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logDef_26 ∧
      (d.size j i : ℝ) * d.logDef_26 ≤ d.L ⟨i, his⟩ +
          ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_26 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold WittSubspaceFactorsNs.size
  rw [dite_eq_left ⟨hij, his⟩, max_eq_left (hL _).le]
  exact abelian_heights_le_lem_1176 (add_nonneg (hL _).le hN) hl

private theorem log_le_lem_720 (d : WittSubspaceFactorsNs F s r) (hl : 0 < d.logDef_26) {j : ℕ} (i : Fin (s + r))
    (hij : ¬ i.val < j) :
    ((s + r) ^ 2 : ℕ) * Real.log 2 ≤ (d.size j i : ℝ) * d.logDef_26 ∧
      (d.size j i : ℝ) * d.logDef_26 ≤ ((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_26 := by
  have hN : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
  unfold WittSubspaceFactorsNs.size
  rw [dite_eq_right (fun h => hij h.1)]
  exact abelian_heights_le_lem_1176 hN hl

private theorem matrix_linear_le_lem_2 (d : WittSubspaceFactorsNs F s r) (hl : 0 < d.logDef_26) (hL : ∀ a, 0 < d.L a)
    {j : ℕ} (hj : j ≤ s) (i : Fin (s + r)) :
    (d.size j i : ℝ) * d.logDef_26 ≤
      (if i.val < j then IsSumLePred10 d i else 0) + (((s + r) ^ 2 : ℕ) * Real.log 2 + d.logDef_26) := by
  by_cases hij : i.val < j
  · have his : i.val < s := by omega
    have := (log_le_lem_338 d hl hL    i hij his).2
    simp only [ite_eq_left hij, IsSumLePred10, dite_eq_left his]
    linarith
  · have := (log_le_lem_720 d hl i hij).2
    simp only [ite_eq_right hij]
    linarith

private theorem card_le_of_mono_lem (d : WittSubspaceFactorsNs F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : c ≤ d.L m) : (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ m := by
  calc (Finset.univ.filter fun k : Fin s => d.L k < c).card ≤ (Finset.Iio m).card := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra artin_galois_eq_lem_8704
        exact absurd (h.trans (hmono (not_lt.mp artin_galois_eq_lem_8704))) (not_le.mpr hk)
    _ = m := Fin.card_Iio m

private theorem card_le_of_mono_lem_2 (d : WittSubspaceFactorsNs F s r) (hmono : Monotone d.L) (c : ℝ) (m : Fin s)
    (h : d.L m < c) : m.val + 1 ≤ (Finset.univ.filter fun k : Fin s => d.L k < c).card := by
  calc m.val + 1 = (Finset.Iic m).card := (Fin.card_Iic m).symm
    _ ≤ _ := by
        refine Finset.card_le_card fun k hk => ?_
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact lt_of_le_of_lt (hmono hk) h

private theorem abelian_heights_le_of_mono_lem (d : WittSubspaceFactorsNs F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : d.first ≤ m) : 2 * d.K * d.J ≤ d.L m := by
  by_contra h
  have h1 := card_le_of_mono_lem_2 d hmono _ m (not_le.mp h)
  have h2 : (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card ≤ d.first :=
    le_max_right _ _
  omega

private theorem abelian_heights_eq_zero_of_mono_lem (d : WittSubspaceFactorsNs F s r) (hmono : Monotone d.L) (m : Fin s)
    (hm : m.val < d.first) : d.L m < 2 * d.K * d.J ∨ m.val = 0 := by
  by_cases h : d.L m < 2 * d.K * d.J
  · exact Or.inl h
  · right
    have h1 := card_le_of_mono_lem d hmono _ m (not_lt.mp h)
    have h2 : d.first ≤ max 1 m.val := max_le_max le_rfl h1
    have h3 : m.val < max 1 m.val := lt_of_lt_of_le hm h2
    rcases le_total 1 m.val with h4 | h4
    · rw [max_eq_right h4] at h3; omega
    · omega

private theorem abelian_heights_le_lem_238 (d : WittSubspaceFactorsNs F s r) (j : ℕ) : d.defect (j + 1) ≤ d.defect j := by
  conv_rhs => rw [WittSubspaceFactorsNs.defect]
  split_ifs with h
  · rw [WittSubspaceFactorsNs.defect, ite_eq_left (by omega)]
  · omega

private theorem abelian_heights_eq_lem_1834 (d : WittSubspaceFactorsNs F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    d.defect (j - 1) = d.defect j + (2 * d.defect j + 1) * (j + 1) + 1 + 11 * (d.K + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [Nat.add_sub_cancel, WittSubspaceFactorsNs.defect, ite_eq_right (by omega)]

private theorem abelian_heights_le_lem_370 (d : WittSubspaceFactorsNs F s r) (m : ℕ) : ∀ j, j + m = s →
    (j + 2).factorial * (d.defect j + 6 * (d.K + 1)) ≤
      2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  induction m with
  | zero =>
    intro j hj
    subst hj
    have : d.defect (j + 0) = d.y := by rw [WittSubspaceFactorsNs.defect, ite_eq_left le_rfl]
    simp only [add_zero] at this ⊢
    rw [this]; simp
  | succ m ih =>
    intro j hj
    have h1 := ih (j + 1) (by omega)
    have h_step_hyp_50860 : d.defect j = d.defect (j + 1) + (2 * d.defect (j + 1) + 1) * (j + 2) + 1 +
        11 * (d.K + 1) := by
      rw [WittSubspaceFactorsNs.defect, ite_eq_right (by omega)]
    have hz : d.defect j + 6 * (d.K + 1) ≤ 2 * (j + 3) * (d.defect (j + 1) + 6 * (d.K + 1)) := by
      rw [h_step_hyp_50860]; nlinarith
    have hf : (j + 1 + 2).factorial = (j + 3) * (j + 2).factorial := by
      rw [show j + 1 + 2 = (j + 2) + 1 by ring, Nat.factorial_succ]
    calc (j + 2).factorial * (d.defect j + 6 * (d.K + 1))
        ≤ (j + 2).factorial * (2 * (j + 3) * (d.defect (j + 1) + 6 * (d.K + 1))) :=
          Nat.mul_le_mul_left _ hz
      _ = 2 * ((j + 1 + 2).factorial * (d.defect (j + 1) + 6 * (d.K + 1))) := by rw [hf]; ring
      _ ≤ 2 * (2 ^ m * (s + 2).factorial * (d.y + 6 * (d.K + 1))) := Nat.mul_le_mul_left _ h1
      _ = 2 ^ (m + 1) * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by ring

private theorem abelian_heights_le_lem_468 (d : WittSubspaceFactorsNs F s r) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ s) :
    6 * (d.defect j + 6 * (d.K + 1)) ≤ 2 ^ s * (s + 2).factorial * (d.y + 6 * (d.K + 1)) := by
  have h := abelian_heights_le_lem_370 d (s - j) j (by omega)
  have hf : 6 ≤ (j + 2).factorial := by
    calc 6 = (1 + 2).factorial := by decide
      _ ≤ _ := Nat.factorial_le (by omega)
  have hp : 2 ^ (s - j) ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 6 * (d.defect j + 6 * (d.K + 1)) ≤ (j + 2).factorial * (d.defect j + 6 * (d.K + 1)) :=
        Nat.mul_le_mul_right _ hf
    _ ≤ _ := h
    _ ≤ _ := by gcongr

private theorem finrank_le_lem_262 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  positivity

private theorem mvpoly_poly_le_lem_62 {γ : Type} [Fintype γ] (c : γ → F) : 1 ≤ height_2 c := by
  have h : 0 ≤ ∑ k, ht (c k) := Finset.sum_nonneg fun k _ =>
    div_nonneg (Height.zero_le_logHeight₁ (c k)) (Nat.cast_nonneg _)
  unfold height_2
  linarith

private theorem abelian_heights_le_lem_1098 (hF : IsCoreArithmeticLePred296) (g : ℕ) : 1000 * (g + 1) ^ 6 ≤ artinGaloisDef_40 0 2 g := by
  have h := ((hF 0).2.2 (coreArithmeticDef_1626 0) (hF 0).1).1 1 (9 ^ 2) g g (by norm_num) le_rfl
  rw [Function.iterate_one] at h
  refine le_trans ?_ h
  have h1 : (g + 1) ^ 6 ≤ (g + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h2 : 1000 ≤ (g + 2) ^ 94 :=
    calc 1000 ≤ 2 ^ 94 := by norm_num
      _ ≤ (g + 2) ^ 94 := Nat.pow_le_pow_left (by omega) 94
  calc 1000 * (g + 1) ^ 6 ≤ (g + 2) ^ 94 * (g + 2) ^ 6 := Nat.mul_le_mul h2 h1
    _ = coreArithmeticDef_1626 0 g := by simp only [coreArithmeticDef_1626]; ring

private theorem abelian_heights_prop_lem_198 {T y K J l N2 CoreArithmeticNs3504 n j matrix_det_deriv_eq_lem_18 G P E c : ℝ} (hc : c = N2 + l)
    (hE : E = N2 + 2 * (n + 1) ^ 2 * matrix_det_deriv_eq_lem_18) (hN2 : 0 ≤ N2) (h_le_hyp_4918 : N2 ≤ CoreArithmeticNs3504) (h_ne_zero_hyp_608 : 0 ≤ l)
    (hl : 10 * K * T * l ≤ J + 10 * K * T) (hj : j ≤ K) (core_arithmetic_le_lem_1142 : 0 ≤ n) (hn : n ≤ K)
    (hy : 2 * y + 1 ≤ T) (hT : 2 ≤ T) (hK : 1 ≤ K)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : 3 * K * T * CoreArithmeticNs3504 + 3 * K * T + T * CoreArithmeticNs3504 ≤ 7 * P) (h_step_hyp_45354 : T * (n + 1) ^ 2 ≤ P)
    (hP : 1000 * P ≤ G) (h_step_hyp_54284 : G ≤ J) (h_le_hyp_770 : G * matrix_det_deriv_eq_lem_18 ≤ J) (hfe : 0 ≤ matrix_det_deriv_eq_lem_18) :
    T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J := by
  have hc0 : 0 ≤ c := by rw [hc]; linarith
  have hP0 : 0 ≤ P := le_trans (by positivity) h_step_hyp_45354
  have a1 : T * j ≤ T * K := mul_le_mul_of_nonneg_left hj (by linarith)
  have a2 : (2 * y + 1) * n ≤ T * K := mul_le_mul hy hn core_arithmetic_le_lem_1142 (by linarith)
  have a3 : 0 ≤ K * (T - 2) := mul_nonneg (by linarith) (by linarith)
  have h_compact_hyp_6 : T * j + (2 * y + 1) * n + (j + n) ≤ 3 * K * T := by nlinarith
  have e0 : (T * j + (2 * y + 1) * n + (j + n)) * c ≤ 3 * K * T * c :=
    mul_le_mul_of_nonneg_right h_compact_hyp_6 hc0
  have e1 : K * T * N2 ≤ K * T * CoreArithmeticNs3504 := mul_le_mul_of_nonneg_left h_le_hyp_4918 (by positivity)
  have e2 : T * N2 ≤ T * CoreArithmeticNs3504 := mul_le_mul_of_nonneg_left h_le_hyp_4918 (by linarith)
  have matrix_linear_eq_lem_9940 : T * (n + 1) ^ 2 * matrix_det_deriv_eq_lem_18 ≤ P * matrix_det_deriv_eq_lem_18 := mul_le_mul_of_nonneg_right h_step_hyp_45354 hfe
  have matrix_linear_eq_lem_662 : 1000 * P * matrix_det_deriv_eq_lem_18 ≤ G * matrix_det_deriv_eq_lem_18 := mul_le_mul_of_nonneg_right hP hfe
  subst hc hE
  nlinarith

private theorem abelian_heights_prop_lem_174 {T y D K J R Γ SL U Q CombinatoricsGraphNs978 E c n j MatrixLinearNs2280 MatrixLinearNs298 : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ 2 * K * J) (h_log_supp_eq_hyp : 2 * K * J ≤ MatrixLinearNs2280)
    (val_fld_5846 : SL ≤ j * MatrixLinearNs2280) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_step_hyp_480 : CombinatoricsGraphNs978 ≤ Q + U)
    (h_measurable_hyp_14 : MatrixLinearNs2280 ≤ MatrixLinearNs298) (h_step_hyp_27566 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hM : 2 * y + 1 ≤ T) (hE : 0 ≤ E)
    (hj0 : 0 ≤ j) (hj : j ≤ K) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + CombinatoricsGraphNs978 + y * MatrixLinearNs298 - (y + ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1))) * MatrixLinearNs298) := by
  have h_le_hyp_2202 : 0 ≤ MatrixLinearNs2280 := le_trans (by positivity) h_log_supp_eq_hyp
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by linarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have core_arithmetic_ne_zero_lem_70 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have matrix_linear_le_lem_512 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have core_arithmetic_iff_lem_736 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) h_step_hyp_14068
  have matrix_linear_eq_lem_10522 : (2 * y + 1) * R ≤ (2 * y + 1) * MatrixLinearNs2280 :=
      mul_le_mul_of_nonneg_left (hR.trans h_log_supp_eq_hyp) (by linarith)
  have val_fld_5902 : (2 * y + 2) * SL ≤ (2 * y + 2) * (j * MatrixLinearNs2280) := mul_le_mul_of_nonneg_left val_fld_5846 (by linarith)
  have core_arithmetic_le_lem_5828 : ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * MatrixLinearNs2280 ≤
      ((2 * y + 1) * (j + 1) + 1 + 11 * (K + 1)) * MatrixLinearNs298 :=
          mul_le_mul_of_nonneg_left h_measurable_hyp_14 (by positivity)
  have h_eq_hyp_2622 : j * MatrixLinearNs2280 ≤ K * MatrixLinearNs2280 := mul_le_mul_of_nonneg_right hj h_le_hyp_2202
  have h_eq_hyp_1038 : (K + 1) * (2 * K * J) ≤ (K + 1) * MatrixLinearNs2280 := mul_le_mul_of_nonneg_left h_log_supp_eq_hyp (by linarith)
  have p11 : 0 ≤ (K ^ 2 - 4) * J := mul_nonneg (by nlinarith) matrix_eq_zero_lem_168
  linarith

private theorem abelian_heights_le_lem_514 {y K Y : ℝ} (hy0 : 0 ≤ y) (hK : 2 ≤ K)
    (hY : 6 * (y + 6 * (K + 1)) ≤ Y) :
    y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2 ≤
      20 * (K + 1) ^ 2 * Y := by
  have h1 : (K + 1) ^ 2 * (6 * (y + 6 * (K + 1))) ≤ (K + 1) ^ 2 * Y :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : 0 ≤ y * K := mul_nonneg hy0 (by linarith)
  have h3 : 0 ≤ y * K ^ 2 := mul_nonneg hy0 (by positivity)
  have h4 : 0 ≤ K ^ 3 := by positivity
  nlinarith

private theorem abelian_heights_prop_lem_362 {T y D K J R Γ SL U Q CombinatoricsGraphNs978 E c n j h_eq_hyp_7516 PolynomialRingsNs498 k Z : ℝ}
    (hΓ : R + SL + U - E ≤ Γ) (h_step_hyp_14068 : 0 ≤ R) (hR : R ≤ 2 * K * J)
    (val_fld_5846 : SL ≤ K * (h_eq_hyp_7516 + 2 * K * J)) (hQ : Q ≤ SL + j * c) (hU : U ≤ n * c) (h_step_hyp_480 : CombinatoricsGraphNs978 ≤ Q + U)
    (h_ne_zero_hyp_1368 : h_eq_hyp_7516 ≤ PolynomialRingsNs498) (h_le_hyp_4022 : J ≤ k * h_eq_hyp_7516) (hk : 1 ≤ k) (h_mem_hyp_2734 : k * Z ≤ T)
    (IsConvexMeasureExistsPred82 : y + 3 + (2 * y + 2) * K + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 *
             (K + 1) ^ 2 + 2 ≤ Z)
    (h_step_hyp_27566 : D + 1 ≤ T) (hy0 : 0 ≤ y) (hE : 0 ≤ E) (hK : 2 ≤ K)
    (hB : T * j * c + (2 * y + 1) * n * c + (j + n) * c + T * E ≤ J) (matrix_eq_zero_lem_168 : 0 ≤ J) :
    J ≤ (T - 2 * y - 1) * Γ - (D + 1) * R - 10 * (K + 1) ^ 2 * J -
      (T * (Q + U) + CombinatoricsGraphNs978 + (y + 3) * PolynomialRingsNs498 - T * PolynomialRingsNs498) := by
  set w := y + 3 + (2 * y + 2) * K with hw
  have hw0 : 0 ≤ w := by positivity
  have h_eq_hyp_1896 : w ≤ Z := by nlinarith
  have h_diff_hyp : 0 ≤ Z := hw0.trans h_eq_hyp_1896
  have h_le_hyp_10418 : Z ≤ T := le_trans (le_mul_of_one_le_left h_diff_hyp hk) h_mem_hyp_2734
  have h_eq_hyp_5540 : 0 ≤ h_eq_hyp_7516 := by nlinarith
  have p1 : (T - 2 * y - 1) * (R + SL + U - E) ≤ (T - 2 * y - 1) * Γ :=
    mul_le_mul_of_nonneg_left hΓ (by nlinarith)
  have p2 : T * Q ≤ T * (SL + j * c) := mul_le_mul_of_nonneg_left hQ (by linarith)
  have core_arithmetic_ne_zero_lem_70 : (2 * y + 1) * U ≤ (2 * y + 1) * (n * c) := mul_le_mul_of_nonneg_left hU (by linarith)
  have matrix_linear_le_lem_512 : 0 ≤ (2 * y + 1) * E := mul_nonneg (by linarith) hE
  have core_arithmetic_iff_lem_736 : 0 ≤ (T - D - 1) * R := mul_nonneg (by linarith) h_step_hyp_14068
  have matrix_linear_eq_lem_10522 : (2 * y + 1) * R ≤ (2 * y + 1) * (2 * K * J) :=
      mul_le_mul_of_nonneg_left hR (by linarith)
  have val_fld_5902 : (2 * y + 2) * SL ≤ (2 * y + 2) * (K * (h_eq_hyp_7516 + 2 * K * J)) :=
    mul_le_mul_of_nonneg_left val_fld_5846 (by linarith)
  have core_arithmetic_le_lem_5828 : (T - y - 3) * h_eq_hyp_7516 ≤ (T - y - 3) * PolynomialRingsNs498 := mul_le_mul_of_nonneg_left h_ne_zero_hyp_1368 (by nlinarith)
  have h_eq_hyp_2622 : 0 ≤ (T - w - k * (Z - w)) * h_eq_hyp_7516 := mul_nonneg (by nlinarith) h_eq_hyp_5540
  have h_eq_hyp_1038 : 0 ≤ (Z - w) * (k * h_eq_hyp_7516 - J) := mul_nonneg (by linarith) (by linarith)
  have p11 : 0 ≤ (Z - (w + 2 * K * (2 * y + 1) + 4 * K ^ 2 * (y + 1) + 10 * (K + 1) ^ 2 + 2)) * J :=
    mul_nonneg (by linarith) matrix_eq_zero_lem_168
  nlinarith

theorem abelian_heights_eq_lem_722 : IsCoreArithmeticEqPred3024 := by
  intro hF F _ _ s r φ _ d k θ g 𝓛 c V A S ch hP hC j hj R Γ h_step_hyp_14068 hR hΓ
  obtain ⟨hk, hs, hr, h_step_hyp_61672, h_step_hyp_27566, h_eq_hyp_5894, hKW, -, h_log_hyp_348, h_nat_deg_le_hyp_114, -, -, h_step_hyp_45500, -, -, -, -, hMin, h_coeff_eq_hyp_4,
      -⟩ := hP
  have hmono : Monotone d.L := hMin.2.1
  have hK2 : 2 ≤ d.K := by omega
  have h_le_hyp_4416 : d.K ≤ g := by
    have : d.K + 1 ≤ (d.K + 1) ^ d.K := Nat.le_self_pow (by omega) _
    omega
  have h_step_hyp_8726 : d.T ≤ g := h_eq_hyp_5894.trans h_nat_deg_le_hyp_114
  have hjs : j.val ≤ s := Nat.lt_succ_iff.mp j.2
  have hj1 : 1 ≤ j.val := le_trans (le_max_left _ _) hj
  set Y := 2 ^ s * (s + 2).factorial * (d.y + 12 * (d.K + 1)) with hY
  have h_le_hyp_9088 : 6 * (d.defect j + 6 * (d.K + 1)) ≤ Y := by
    refine (abelian_heights_le_lem_468 d hj1 hjs).trans ?_
    rw [hY]; gcongr; omega
  have h_step_hyp_48446 : k * (20 * (d.K + 1) ^ 2 * Y) ≤ d.T := by
    calc k * (20 * (d.K + 1) ^ 2 * Y) = 20 * k * (d.K + 1) ^ 2 * Y := by ring
      _ ≤ d.T := h_log_hyp_348
  have h_le_hyp_10358 : Y ≤ 20 * (d.K + 1) ^ 2 * Y := Nat.le_mul_of_pos_left _ (by positivity)
  have h_step_hyp_53972 : 20 * (d.K + 1) ^ 2 * Y ≤ d.T := le_trans (Nat.le_mul_of_pos_left _ hk) h_step_hyp_48446
  have h_step_hyp_29554 : 2 * d.defect j + 1 ≤ d.T := by omega
  have hG := abelian_heights_le_lem_1098 hF g
  generalize artinGaloisDef_40 0 2 g = CoreArithmeticNs3620 at hG h_step_hyp_45500
  have h_mem_hyp_3442 : 1000 * ((g : ℝ) + 1) ^ 6 ≤ (CoreArithmeticNs3620 : ℝ) := by exact_mod_cast hG
  have h_le_hyp_2780 : (0 : ℝ) ≤ CoreArithmeticNs3620 := Nat.cast_nonneg _
  have hfe := finrank_le_lem_262 F
  have hh := mvpoly_poly_le_lem_62 c
  have h_step_hyp_54284 : (CoreArithmeticNs3620 : ℝ) ≤ d.J := by nlinarith
  have h_le_hyp_770 : (CoreArithmeticNs3620 : ℝ) * finrankLogDef_14 F ≤ d.J := by nlinarith
  have h_lt_hyp_600 : 0 < d.J := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) h_mem_hyp_3442) h_step_hyp_54284
  have h_lt_hyp_1492 : (0 : ℝ) < 10 * d.K * d.T := by
    have : 0 < d.T := by omega
    positivity
  have hx : 0 ≤ d.J / (10 * d.K * d.T) := (div_pos h_lt_hyp_600 h_lt_hyp_1492).le
  obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := log_le_lem_1562 d hx
  have h_lt_hyp_852 : 0 < d.logDef_26 := lt_of_lt_of_le (div_pos h_lt_hyp_600 h_lt_hyp_1492) val_fld_1682
  have hl : 10 * (d.K : ℝ) * d.T * d.logDef_26 ≤ d.J + 10 * d.K * d.T := by
    have := mul_le_mul_of_nonneg_left polynomial_rings_mem_of_mvpoly_poly_lem_170 h_lt_hyp_1492.le
    rwa [mul_add, mul_div_cancel₀ _ h_lt_hyp_1492.ne', mul_one] at this
  have h_lt_hyp_660 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_le_hyp_7954 : ∀ a, d.J ≤ k * d.L a := fun a => by
    have := h_coeff_eq_hyp_4 a
    rw [div_lt_iff₀ h_lt_hyp_660] at this
    linarith
  have hL : ∀ a, 0 < d.L a := fun a => lt_trans (div_pos h_lt_hyp_600 h_lt_hyp_660) (h_coeff_eq_hyp_4 a)
  set l := d.logDef_26 with h_step_hyp_316
  set N2 : ℝ := (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 with hN2
  set cc := N2 + l with hcc
  set SL := ∑ k : Fin s with k.val < j.val, d.L k with h_step_hyp_3418
  set Q := ∑ i : Fin (s + r) with i.val < j.val, (d.size j i : ℝ) * l with h_step_hyp_55996
  set U := ∑ i : Fin (s + r) with j.val ≤ i.val, (d.size j i : ℝ) * l with h_step_hyp_7584
  have hsum : ∑ i, (d.size j i : ℝ) * l = Q + U := by
    rw [h_step_hyp_55996, h_step_hyp_7584, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin (s + r) => i.val < j.val)]
    simp only [not_lt]
  have h_eq_hyp_1138 := sum_lt_lem_62 d hjs
  have hQ : Q ≤ SL + j.val * cc := by
    calc Q ≤ ∑ i : Fin (s + r) with i.val < j.val,
          ((if i.val < j.val then IsSumLePred10 d i else 0) + cc) :=
          Finset.sum_le_sum fun i _ => matrix_linear_le_lem_2 d h_lt_hyp_852 hL hjs i
      _ = ∑ n ∈ Finset.range j.val, ((if n < j.val then IsSumLePred10 d n else 0) + cc) :=
          sum_lt_lem_124 (fun n => (if n < j.val then IsSumLePred10 d n else 0) + cc) (by omega)
      _ = SL + j.val * cc := by
          rw [Finset.sum_add_distrib, h_step_hyp_3418, h_eq_hyp_1138, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul]
          congr 1
          exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_range.mp hn)
  have hU : U ≤ ((s + r : ℕ) : ℝ) * cc := by
    calc U ≤ (Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card • cc :=
          Finset.sum_le_card_nsmul _ _ _ fun i hi =>
            (log_le_lem_720 d h_lt_hyp_852 i (not_lt.mpr (Finset.mem_filter.mp hi).2)).2
      _ ≤ ((s + r : ℕ) : ℝ) * cc := by
          rw [nsmul_eq_mul]
          have hc0 : 0 ≤ cc := by positivity
          have : ((Finset.univ.filter fun i : Fin (s + r) => j.val ≤ i.val).card : ℝ) ≤
              (s + r : ℕ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact mul_le_mul_of_nonneg_right this hc0
  have h_step_hyp_480 : ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l ≤ Q + U := by
    rw [← hsum, ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ h_lt_hyp_852.le
    exact_mod_cast Finset.sup_le fun i _ =>
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h_sum_le_hyp_28 : ∀ i, d.size j i ≤ ∑ i, d.size j i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hB : d.T * (j.val : ℝ) * cc + (2 * (d.defect j : ℝ) + 1) * ((s + r : ℕ) : ℝ) * cc +
      ((j.val : ℝ) + ((s + r : ℕ) : ℝ)) * cc +
      d.T * (N2 + 2 * (((s + r : ℕ) : ℝ) + 1) ^ 2 * finrankLogDef_14 F) ≤ d.J := by
    have h_le_hyp_4918 : N2 ≤ (((s + r) ^ 2 : ℕ) : ℝ) :=
      mul_le_of_le_one_right (Nat.cast_nonneg _) (by
        have := Real.log_two_lt_d9; linarith)
    have convexMeasureDef_680 : d.K ≤ g + 1 := by omega
    have artinGaloisDef_1138 : d.T ≤ g + 1 := by omega
    have h_le_hyp_15276 : s + r ≤ g + 1 := by omega
    have h_le_hyp_8748 : s + r + 1 ≤ g + 1 := by omega
    have polynomial_rings_eq_of_mvpoly_poly_lem_560 : 3 * d.K * d.T * (s + r) ^ 2 + 3 * d.K * d.T + d.T * (s + r) ^ 2 ≤
        7 * (g + 1) ^ 6 := by
      have h1 : d.K * d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.K * d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul convexMeasureDef_680 artinGaloisDef_1138) (Nat.pow_le_pow_left h_le_hyp_15276 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two, ← pow_add]; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      have h2 : d.K * d.T ≤ (g + 1) ^ 6 := by
        calc d.K * d.T ≤ (g + 1) * (g + 1) := Nat.mul_le_mul convexMeasureDef_680 artinGaloisDef_1138
          _ ≤ (g + 1) ^ 6 := by rw [← pow_two]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have h3 : d.T * (s + r) ^ 2 ≤ (g + 1) ^ 6 := by
        calc d.T * (s + r) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
              Nat.mul_le_mul artinGaloisDef_1138 (Nat.pow_le_pow_left h_le_hyp_15276 2)
          _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega)
                                  (by norm_num)
      nlinarith
    have h_step_hyp_45354 : d.T * (s + r + 1) ^ 2 ≤ (g + 1) ^ 6 := by
      calc d.T * (s + r + 1) ^ 2 ≤ (g + 1) * (g + 1) ^ 2 :=
            Nat.mul_le_mul artinGaloisDef_1138 (Nat.pow_le_pow_left h_le_hyp_8748 2)
        _ ≤ (g + 1) ^ 6 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by norm_num)
    refine abelian_heights_prop_lem_198 (T := d.T) (y := d.defect j) (K := d.K) (l := l)
        (CoreArithmeticNs3504 := (((s + r) ^ 2 : ℕ) : ℝ))
      (P := ((g : ℝ) + 1) ^ 6) (G := (CoreArithmeticNs3620 : ℝ)) rfl rfl (by positivity) h_le_hyp_4918 h_lt_hyp_852.le hl
      (by exact_mod_cast (le_trans hjs (by omega) : j.val ≤ d.K)) (by positivity)
      (by exact_mod_cast h_step_hyp_61672) (by exact_mod_cast h_step_hyp_29554) (by exact_mod_cast (by omega : 2 ≤ d.T))
      (by exact_mod_cast (by omega : 1 ≤ d.K)) ?_ ?_ h_mem_hyp_3442 h_step_hyp_54284 h_le_hyp_770 hfe
    · exact_mod_cast polynomial_rings_eq_of_mvpoly_poly_lem_560
    · exact_mod_cast h_step_hyp_45354
  have h_eq_hyp_5284 : ((d.T - 2 * d.defect j - 1 : ℕ) : ℝ) = d.T - 2 * d.defect j - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub h_step_hyp_29554]; push_cast; ring
  rw [h_eq_hyp_5284]
  have h_le_hyp_6080 : (d.D : ℝ) + 1 ≤ d.T := by exact_mod_cast h_step_hyp_27566
  have hy0 : (0 : ℝ) ≤ d.defect j := Nat.cast_nonneg _
  have h_step_hyp_4768 : 2 * (d.defect j : ℝ) + 1 ≤ d.T := by exact_mod_cast h_step_hyp_29554
  have hE : 0 ≤ N2 + 2 * ((s : ℝ) + r + 1) ^ 2 * finrankLogDef_14 F := by positivity
  have h_le_hyp_10474 : (2 : ℝ) ≤ d.K := by exact_mod_cast hK2
  have h_step_hyp_45132 : (j.val : ℝ) ≤ d.K := by exact_mod_cast (by omega : j.val ≤ d.K)
  have h_le_hyp_12796 : 0 ≤ (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 := by positivity
  have hs0 : 0 < s + r := by omega
  push_cast at hU hB
  by_cases core_arithmetic_lt_lem_364 : j.val = d.first
  ·
    have hb : d.T * d.IsWittSubspaceLtPred22 j ≤ d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) +
        (d.defect j + 3) * d.IsWittSubspaceLtPred22 j := by
      have h1 : d.IsWittSubspaceLtPred22 j ≤ ∑ i, d.size j i := by
        unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred22; rw [dite_eq_left hs0]; exact h_sum_le_hyp_28 _
      exact (Nat.mul_le_mul_left d.T h1).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have deriv_coeff_nat_deg_le_lem_6 : (d.power_2 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        (d.defect j + 3) * ((d.IsWittSubspaceLtPred22 j : ℝ) * l) - d.T * ((d.IsWittSubspaceLtPred22 j : ℝ) * l) := by
      rw [WittSubspaceFactorsNs.power_2, ite_eq_left core_arithmetic_lt_lem_364, Nat.cast_sub hb]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_ne_zero_hyp_1368 : d.L ⟨0, hs⟩ ≤ (d.IsWittSubspaceLtPred22 j : ℝ) * l := by
      unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred22; rw [dite_eq_left hs0]
      have h0 : d.L ⟨0, hs⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤ (d.size j ⟨0, hs0⟩ : ℝ) * l :=
        (log_le_lem_338 d h_lt_hyp_852 hL (j := j.val) ⟨0, hs0⟩ (by show 0 < j.val; omega) hs).1
      linarith only [h0, h_le_hyp_12796]
    have val_fld_5846 : SL ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
      have h_le_hyp_4022 := hL ⟨0, hs⟩
      have h_step_hyp_28052 : 0 ≤ 2 * (d.K : ℝ) * d.J := by positivity
      rw [h_step_hyp_3418, h_eq_hyp_1138]
      calc ∑ n ∈ Finset.range j.val, IsSumLePred10 d n
          ≤ ∑ n ∈ Finset.range j.val, (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold IsSumLePred10; rw [dite_eq_left hns]
            rcases abelian_heights_eq_zero_of_mono_lem d hmono ⟨n, hns⟩ (by show n < d.first; omega) with h | h
            · linarith
            · have : (⟨n, hns⟩ : Fin s) = ⟨0, hs⟩ := Fin.ext h
              rw [this]; linarith
        _ = j.val * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ d.K * (d.L ⟨0, hs⟩ + 2 * d.K * d.J) := mul_le_mul_of_nonneg_right h_step_hyp_45132 (by positivity)
    have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h_mem_hyp_2734 : (k : ℝ) * (20 * ((d.K : ℝ) + 1) ^ 2 * (Y : ℝ)) ≤ d.T := by exact_mod_cast h_step_hyp_48446
    have h_step_hyp_59806 : 6 * ((d.defect j : ℝ) + 6 * ((d.K : ℝ) + 1)) ≤ (Y : ℝ) := by exact_mod_cast h_le_hyp_9088
    have key := abelian_heights_prop_lem_362 hΓ h_step_hyp_14068 hR val_fld_5846 hQ hU h_step_hyp_480 h_ne_zero_hyp_1368 (h_le_hyp_7954 _) schemes_curves_mem_lem_272 h_mem_hyp_2734
      (abelian_heights_le_lem_514 hy0 h_le_hyp_10474 h_step_hyp_59806) h_le_hyp_6080 hy0 hE h_le_hyp_10474 hB h_lt_hyp_600.le
    rw [← deriv_coeff_nat_deg_le_lem_6] at key
    exact key
  ·
    have hlt : d.first < j.val := lt_of_le_of_ne hj (Ne.symm core_arithmetic_lt_lem_364)
    have hf1 : 1 ≤ d.first := le_max_left _ _
    have h_lt_hyp_1772 : j.val - 1 < s + r := by omega
    have h_lt_hyp_308 : j.val - 1 < s := by omega
    have hlast : d.IsWittSubspaceLtPred52 j = d.size j ⟨j.val - 1, h_lt_hyp_1772⟩ := by
      unfold WittSubspaceFactorsNs.IsWittSubspaceLtPred52; rw [dite_eq_left h_lt_hyp_1772]
    have prop_fld_1074 : 6 * (d.defect (j.val - 1) + 6 * (d.K + 1)) ≤ Y := by
      refine (abelian_heights_le_lem_468 d (by omega) (by omega)).trans ?_
      rw [hY]; gcongr; omega
    have core_arithmetic_prop_of_abs_lem_6 := abelian_heights_eq_lem_1834 d hj1 hjs
    have hb : d.defect (j.val - 1) * d.IsWittSubspaceLtPred52 j ≤ d.T * ∑ i, d.size j i +
        Finset.univ.sup (d.size j) + d.defect j * d.IsWittSubspaceLtPred52 j := by
      have h1 : d.defect (j.val - 1) ≤ d.T := by omega
      have h2 : d.IsWittSubspaceLtPred52 j ≤ ∑ i, d.size j i := by rw [hlast]; exact h_sum_le_hyp_28 _
      exact (Nat.mul_le_mul h1 h2).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have deriv_coeff_nat_deg_le_lem_6 : (d.power_2 j : ℝ) * l = d.T * (Q + U) + ((Finset.univ.sup (d.size j) : ℕ) : ℝ) * l +
        d.defect j * ((d.IsWittSubspaceLtPred52 j : ℝ) * l) - (d.defect j +
            ((2 * d.defect j + 1) * (j.val + 1) + 1 +
          11 * (d.K + 1))) * ((d.IsWittSubspaceLtPred52 j : ℝ) * l) := by
      rw [WittSubspaceFactorsNs.power_2, ite_eq_right core_arithmetic_lt_lem_364, Nat.cast_sub hb, core_arithmetic_prop_of_abs_lem_6]
      push_cast
      rw [← hsum, ← Finset.sum_mul]
      ring
    have h_log_supp_eq_hyp : 2 * d.K * d.J ≤ d.L ⟨j.val - 1, h_lt_hyp_308⟩ :=
      abelian_heights_le_of_mono_lem d hmono _ (by show d.first ≤ j.val - 1; omega)
    have h_measurable_hyp_14 : d.L ⟨j.val - 1, h_lt_hyp_308⟩ ≤ (d.IsWittSubspaceLtPred52 j : ℝ) * l := by
      rw [hlast]
      have h0 : d.L ⟨j.val - 1, h_lt_hyp_308⟩ + (((s + r) ^ 2 : ℕ) : ℝ) * Real.log 2 ≤
          (d.size j ⟨j.val - 1, h_lt_hyp_1772⟩ : ℝ) * l :=
        (log_le_lem_338 d h_lt_hyp_852 hL (j := j.val) ⟨j.val - 1, h_lt_hyp_1772⟩ (by show j.val - 1 < j.val; omega)
          h_lt_hyp_308).1
      linarith only [h0, h_le_hyp_12796]
    have val_fld_5846 : SL ≤ j.val * d.L ⟨j.val - 1, h_lt_hyp_308⟩ := by
      rw [h_step_hyp_3418, h_eq_hyp_1138]
      calc ∑ n ∈ Finset.range j.val, IsSumLePred10 d n
          ≤ ∑ n ∈ Finset.range j.val, d.L ⟨j.val - 1, h_lt_hyp_308⟩ := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnj := Finset.mem_range.mp hn
            have hns : n < s := by omega
            unfold IsSumLePred10; rw [dite_eq_left hns]
            exact hmono (Fin.mk_le_mk.mpr (by omega))
        _ = j.val * d.L ⟨j.val - 1, h_lt_hyp_308⟩ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have key := abelian_heights_prop_lem_174 hΓ h_step_hyp_14068 hR h_log_supp_eq_hyp val_fld_5846 hQ hU h_step_hyp_480 h_measurable_hyp_14 h_le_hyp_6080 hy0 h_step_hyp_4768 hE
        (Nat.cast_nonneg _) h_step_hyp_45132 h_le_hyp_10474 hB
      h_lt_hyp_600.le
    rw [← deriv_coeff_nat_deg_le_lem_6] at key
    exact key

end Arithmetic2.FixedDegree
