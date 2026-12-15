module
public import Proofs.CoreArithmetic.CoreArithmeticNs2462MvpolyPoly720

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs2462

open scoped BigOperators

variable {e al absDef_232 : ℝ} {ω : ℕ → ℝ} {n : ℕ} {i₀ : ℕ}

theorem abs_le_lem_1624 (u : ℝ) : max u 0 ^ 2 = max u 0 * u := by
  rcases le_total u 0 with hu | hu
  · rw [max_eq_right hu]; ring
  · rw [max_eq_left hu]; ring

theorem core_arithmetic_le_lem_5642 (a b : ℝ) : max a 0 - max b 0 ≤ max (a - b) 0 := by
  have h1 : a ≤ max (a - b) 0 + max b 0 := by linarith [le_max_left (a - b) 0, le_max_left b 0]
  have h2 : (0 : ℝ) ≤ max (a - b) 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
  linarith [max_le h1 h2]

theorem core_arithmetic_le_lem_3490 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) : i₀ + 3 ≤ n := by
  have he := h.polynomial_rings_lt_lem_40
  have hp : (0 : ℝ) < 1 / (2 * e) := by positivity
  have : (i₀ : ℝ) + 3 ≤ n := by linarith [h.prop_fld_2204]
  exact_mod_cast this

theorem core_arithmetic_eq_lem_32 : T e al absDef_232 ω 0 = min (absDef_496 al absDef_232) (ω 0 + 1 - mvpolyPolyDef_720 e) := rfl

theorem core_arithmetic_le_lem_376 (i : ℕ) : T e al absDef_232 ω (i + 1) =
    max 0 (min (min (T e al absDef_232 ω i) (ω (i + 1) + 1 - mvpolyPolyDef_720 e)) (T e al absDef_232 ω i + ω i + ω (i + 1) - 2 * e)) := rfl

theorem core_arithmetic_le_lem_5858 : absDef_496 al absDef_232 ≤ 1 / 2 := min_le_left _ _

theorem abs_le_lem_2126 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : 0 ≤ T e al absDef_232 ω i := by
  cases i with
  | zero =>
    rw [core_arithmetic_eq_lem_32]
    refine le_min ?_ ?_
    · unfold absDef_496; exact le_min (by norm_num) (by linarith [h.core_arithmetic_eq_lem_17296, h.val_fld_5790])
    · unfold mvpolyPolyDef_720; linarith [h.prop_fld_2124 0, h.tot_deg_le_lem_36]
  | succ i => rw [core_arithmetic_le_lem_376]; exact le_max_left _ _

theorem core_arithmetic_le_lem_1832 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : T e al absDef_232 ω (i + 1) ≤ T e al absDef_232 ω i := by
  rw [core_arithmetic_le_lem_376]; exact max_le (abs_le_lem_2126 h i) ((min_le_left _ _).trans (min_le_left _ _))

theorem abs_le_lem_1634 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : T e al absDef_232 ω i ≤ absDef_496 al absDef_232 := by
  induction i with
  | zero => rw [core_arithmetic_eq_lem_32]; exact min_le_left _ _
  | succ i ih => exact (core_arithmetic_le_lem_1832 h i).trans ih

theorem core_arithmetic_le_lem_3352 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (k : ℕ) :
    T e al absDef_232 ω (i₀ + k) ≤ max 0 (1 / 2 - 2 * e * k) := by
  induction k with
  | zero =>
    simp only [add_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (abs_le_lem_1634 h _).trans (core_arithmetic_le_lem_5858.trans (le_max_right _ _))
  | succ k ih =>
    have matrix_linear_eq_lem_13028 : ω (i₀ + k + 1) = 0 := h.core_arithmetic_eq_zero_lem_84 _ (by omega)
    have h_step_hyp_21172 : ω (i₀ + k) = 0 := h.core_arithmetic_eq_zero_lem_84 _ (by omega)
    have h1 : T e al absDef_232 ω (i₀ + k + 1) ≤ max 0 (T e al absDef_232 ω (i₀ + k) - 2 * e) := by
      rw [core_arithmetic_le_lem_376, matrix_linear_eq_lem_13028, h_step_hyp_21172]
      exact max_le_max le_rfl ((min_le_right _ _).trans (by linarith))
    show T e al absDef_232 ω (i₀ + k + 1) ≤ _
    push_cast
    refine h1.trans (max_le (le_max_left _ _) ?_)
    rcases le_total (1 / 2 - 2 * e * k) 0 with hk | hk
    · rw [max_eq_left hk] at ih
      linarith [h.polynomial_rings_lt_lem_40, le_max_left (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]
    · rw [max_eq_right hk] at ih
      linarith [le_max_right (0 : ℝ) (1 / 2 - 2 * e * (k + 1))]

theorem core_arithmetic_eq_zero_lem_514 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) (hi : n - 1 ≤ i) : T e al absDef_232 ω i = 0 := by
  have he := h.polynomial_rings_lt_lem_40
  have hn3 := core_arithmetic_le_lem_3490 h
  obtain ⟨k, rfl⟩ : ∃ k, i = i₀ + k := ⟨i - i₀, by omega⟩
  have hk : (n : ℝ) ≤ i₀ + k + 1 := by exact_mod_cast (show n ≤ i₀ + k + 1 by omega)
  have hk' : 1 / (2 * e) + 2 ≤ (k : ℝ) := by linarith [h.prop_fld_2204]
  have h2 : 2 * e * (1 / (2 * e) + 2) ≤ 2 * e * k := mul_le_mul_of_nonneg_left hk' (by linarith)
  have h1 : 2 * e * (1 / (2 * e) + 2) = 1 + 4 * e := by
    rw [mul_add, mul_one_div_cancel (by linarith : (2 : ℝ) * e ≠ 0)]; ring
  have hT := core_arithmetic_le_lem_3352 h k
  rw [max_eq_left (by linarith)] at hT
  exact le_antisymm hT (abs_le_lem_2126 h _)

theorem sqrt_le_lem_72 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : 0 ≤ ackermannBound e al absDef_232 ω i := by
  unfold ackermannBound
  split_ifs
  · exact abs_le_lem_2126 h i
  · exact le_min (abs_le_lem_2126 h i) h.val_fld_5790.le

theorem core_arithmetic_le_lem_960 (i : ℕ) : ackermannBound e al absDef_232 ω i ≤ T e al absDef_232 ω i := by
  unfold ackermannBound
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem core_arithmetic_eq_lem_20954 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    q e al absDef_232 ω n i = ackermannBound e al absDef_232 ω i + T e al absDef_232 ω (i + 1) + q e al absDef_232 ω n (i + 1) := by
  unfold q
  by_cases hi : i + 1 < n
  · have hs : Finset.Ioo i n = insert (i + 1) (Finset.Ioo (i + 1) n) := by
      ext l; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]; ring
  · have h1 : Finset.Ioo i n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have h2 : Finset.Ioo (i + 1) n = ∅ := by ext l; simp only [Finset.mem_Ioo]; simp; omega
    have hT : T e al absDef_232 ω (i + 1) = 0 := core_arithmetic_eq_zero_lem_514 h _ (by omega)
    have schemes_curves_mem_lem_272 : ackermannBound e al absDef_232 ω (i + 1) ≤ T e al absDef_232 ω (i + 1) := core_arithmetic_le_lem_960 _
    have hk : ackermannBound e al absDef_232 ω (i + 1) = 0 := le_antisymm (by linarith) (sqrt_le_lem_72 h _)
    rw [h1, h2, Finset.sum_empty, hT, hk]; ring

theorem core_arithmetic_le_lem_3090 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    ω (i + 1) ≤ CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i ∧ ω i ≤ CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i ∧
      CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i - ω i ≤ max (artinGaloisDef_1432 al absDef_232) 0 := by
  unfold CoreArithmeticNs3406.IsCoreArithmeticIffPred82
  split_ifs with hi
  · subst hi
    have matrix_linear_le_lem_662 := h.sum_eq_lem_88 (Nat.zero_le (0 + 1))
    have hm := le_max_right (artinGaloisDef_1432 al absDef_232) 0
    refine ⟨by linarith, by linarith, by linarith⟩
  · refine ⟨h.sum_eq_lem_88 (by omega), h.sum_eq_lem_88 (by omega), ?_⟩
    have hs := h.prop_fld_1300 (i - 1)
    rw [Nat.sub_add_cancel (by omega)] at hs
    linarith

theorem core_arithmetic_eq_zero_lem_644 (i : ℕ) : mvpoly_poly_eq_lem_126 e al absDef_232 ω (i + 1) = coreArithmeticDef_1234 e ω i := by
  simp [mvpoly_poly_eq_lem_126, coreArithmeticDef_1234, CoreArithmeticNs3406.convexMeasureDef_308, CoreArithmeticNs3406.convexMeasureDef_146, CoreArithmeticNs3406.IsCoreArithmeticIffPred82]

theorem core_arithmetic_eq_zero_lem_1066 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (hg : artinGaloisDef_1432 al absDef_232 < 0) (i : ℕ) : ω i = 0 := by
  have core_arithmetic_exists_lem_630 : ∀ j, ω j ≤ ω (j + 1) := fun j => by
    have := h.prop_fld_1300 j
    rw [max_eq_right hg.le] at this
    linarith
  have hk : ∀ k, ω i ≤ ω (i + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => exact ih.trans (core_arithmetic_exists_lem_630 (i + k))
  have h1 := hk i₀
  rw [h.core_arithmetic_eq_zero_lem_84 (i + i₀) (by omega)] at h1
  linarith [h.prop_fld_2124 i]

theorem core_arithmetic_eq_zero_lem_694 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) :
    Antitone (T e al absDef_232 ω) ∧ ∀ i, n - 1 ≤ i → T e al absDef_232 ω i = 0 :=
  ⟨antitone_nat_of_succ_le (core_arithmetic_le_lem_1832 h), fun i hi => core_arithmetic_eq_zero_lem_514 h i hi⟩

theorem norm_le_of_poly_log_height_lem (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) : tau_2 e al absDef_232 ω i ≤ 1 - al := by
  have hT := abs_le_lem_1634 h i
  have hs : absDef_496 al absDef_232 ≤ 1 - al + absDef_232 := min_le_right _ _
  have matrix_linear_ne_zero_lem_686 := h.core_arithmetic_eq_lem_17296
  unfold tau_2 ackermannBound
  split_ifs with hc
  · linarith
  · rcases le_total (T e al absDef_232 ω i) absDef_232 with ht | ht
    · rw [min_eq_left ht]; linarith
    · rw [min_eq_right ht]; linarith

theorem core_arithmetic_le_lem_1596 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    coreArithmeticDef_1234 e ω i ≤ mvpoly_poly_eq_lem_126 e al absDef_232 ω i ∧ mvpoly_poly_eq_lem_126 e al absDef_232 ω (i + 1) ≤ coreArithmeticDef_1234 e ω i := by
  refine ⟨?_, (core_arithmetic_eq_zero_lem_644 i).le⟩
  have h1 := (core_arithmetic_le_lem_3090 h i).1
  unfold mvpoly_poly_eq_lem_126 coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_146
  exact max_le_max (by linarith) le_rfl

theorem core_arithmetic_le_lem_316 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i ≤ max (artinGaloisDef_1432 al absDef_232) 0 ∧ max (artinGaloisDef_1432 al absDef_232) 0 ≤ 1 := by
  refine ⟨?_, max_le (by unfold artinGaloisDef_1432; linarith [h.core_arithmetic_eq_lem_17296, h.val_fld_5790]) zero_le_one⟩
  obtain ⟨h1, h2, h3⟩ := core_arithmetic_le_lem_3090 h i
  have hs := h.prop_fld_1300 i
  have hm := le_max_right (artinGaloisDef_1432 al absDef_232) 0
  unfold mvpoly_poly_eq_lem_126 coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.convexMeasureDef_146
  refine (core_arithmetic_le_lem_5642 _ _).trans (max_le ?_ hm)
  linarith

theorem core_arithmetic_le_lem_2670 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) (i : ℕ) :
    0 ≤ q e al absDef_232 ω n i ∧ q e al absDef_232 ω n i ≤ p e al absDef_232 ω n i ∧ p e al absDef_232 ω n i ≤ n ∧
      p e al absDef_232 ω n (i + 1) ≤ q e al absDef_232 ω n i := by
  have h_le_hyp_8318 : ∀ l, 0 ≤ ackermannBound e al absDef_232 ω l := sqrt_le_lem_72 h
  have h_mem_hyp_2636 : ∀ l, ackermannBound e al absDef_232 ω l ≤ T e al absDef_232 ω l := fun l => core_arithmetic_le_lem_960 l
  have h_eq_hyp_2368 : ∀ l, 0 ≤ tau_2 e al absDef_232 ω l := fun l => by unfold tau_2; linarith [h_mem_hyp_2636 l]
  have htT : ∀ l, tau_2 e al absDef_232 ω l ≤ T e al absDef_232 ω l := fun l => by unfold tau_2; linarith [h_le_hyp_8318 l]
  have hq : ∀ l, 0 ≤ q e al absDef_232 ω n l := fun l =>
    add_nonneg (h_le_hyp_8318 l) (Finset.sum_nonneg fun m _ => add_nonneg (abs_le_lem_2126 h m) (h_le_hyp_8318 m))
  have h_le_hyp_1738 : ∀ l, T e al absDef_232 ω l ≤ 1 / 2 := fun l => (abs_le_lem_1634 h l).trans core_arithmetic_le_lem_5858
  refine ⟨hq i, ?_, ?_, ?_⟩
  · unfold p; linarith [h_eq_hyp_2368 i]
  · have hsum : ∑ l ∈ Finset.Ioo i n, (T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l) ≤ ((Finset.Ioo i n).card : ℝ) := by
      have := Finset.sum_le_card_nsmul (Finset.Ioo i n) (fun l => T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l) 1
        (fun l _ => by linarith [h_le_hyp_1738 l, h_mem_hyp_2636 l])
      simpa using this
    have hn3 := core_arithmetic_le_lem_3490 h
    have hcard : ((Finset.Ioo i n).card : ℝ) + 1 ≤ n := by
      have : (Finset.Ioo i n).card + 1 ≤ n := by rw [Nat.card_Ioo]; omega
      exact_mod_cast this
    have hp : p e al absDef_232 ω n i = T e al absDef_232 ω i + ∑ l ∈ Finset.Ioo i n, (T e al absDef_232 ω l + ackermannBound e al absDef_232 ω l) := by
      unfold p q tau_2; ring
    rw [hp]; linarith [h_le_hyp_1738 i]
  · show q e al absDef_232 ω n (i + 1) + tau_2 e al absDef_232 ω (i + 1) ≤ q e al absDef_232 ω n i
    rw [core_arithmetic_eq_lem_20954 h i]; linarith [htT (i + 1), h_le_hyp_8318 i]

theorem sum_mem_lem_1814 (h : MatrixLinearNs104 e al absDef_232 ω n i₀) :
    ∑ i ∈ Finset.range n, ((2 * ω i + 1 - 2 * mvpolyPolyDef_720 e) * coreArithmeticDef_1234 e ω i +
        (ω i + al - absDef_232 - mvpolyPolyDef_720 e) * (mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i)) =
      ∑ i ∈ Finset.range n, (mvpoly_poly_eq_lem_126 e al absDef_232 ω i ^ 2 + coreArithmeticDef_1234 e ω i ^ 2) := by
  have h_abs_hyp_36 : ∀ i, ((2 * ω i + 1 - 2 * mvpolyPolyDef_720 e) * coreArithmeticDef_1234 e ω i +
      (ω i + al - absDef_232 - mvpolyPolyDef_720 e) * (mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i)) - (mvpoly_poly_eq_lem_126 e al absDef_232 ω i ^ 2 + coreArithmeticDef_1234 e ω i ^ 2) =
      mvpoly_poly_eq_lem_126 e al absDef_232 ω (i + 1) * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω (i + 1) - ω (i + 1)) / 2 - artinGaloisDef_1432 al absDef_232 / 2) -
      mvpoly_poly_eq_lem_126 e al absDef_232 ω i * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i - ω i) / 2 - artinGaloisDef_1432 al absDef_232 / 2) := by
    intro i
    have hp : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω (i + 1) = ω i := by simp [CoreArithmeticNs3406.IsCoreArithmeticIffPred82]
    have hx2 : mvpoly_poly_eq_lem_126 e al absDef_232 ω i ^ 2 = mvpoly_poly_eq_lem_126 e al absDef_232 ω i * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i + ω i) / 2 - e) := abs_le_lem_1624 _
    have hy2 : coreArithmeticDef_1234 e ω i ^ 2 = coreArithmeticDef_1234 e ω i * ((ω i + ω (i + 1)) / 2 - e) := abs_le_lem_1624 _
    rw [hp, hx2, hy2, core_arithmetic_eq_zero_lem_644]
    unfold mvpolyPolyDef_720 artinGaloisDef_1432; ring
  have hF0 : mvpoly_poly_eq_lem_126 e al absDef_232 ω 0 * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω 0 - ω 0) / 2 - artinGaloisDef_1432 al absDef_232 / 2) = 0 := by
    rcases le_or_gt 0 (artinGaloisDef_1432 al absDef_232) with hg | hg
    · have hp0 : CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω 0 = ω 0 + artinGaloisDef_1432 al absDef_232 := by simp [CoreArithmeticNs3406.IsCoreArithmeticIffPred82, max_eq_left hg]
      rw [hp0]; ring
    · have hb : mvpoly_poly_eq_lem_126 e al absDef_232 ω 0 = 0 := by
        have hz := core_arithmetic_eq_zero_lem_1066 h hg
        unfold mvpoly_poly_eq_lem_126 CoreArithmeticNs3406.convexMeasureDef_308 CoreArithmeticNs3406.IsCoreArithmeticIffPred82
        rw [hz 0, max_eq_right hg.le]
        simp only [↓reduceIte]
        exact max_eq_right (by linarith [h.polynomial_rings_lt_lem_40])
      rw [hb, zero_mul]
  have hFn : mvpoly_poly_eq_lem_126 e al absDef_232 ω n * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω n - ω n) / 2 - artinGaloisDef_1432 al absDef_232 / 2) = 0 := by
    have hn := core_arithmetic_le_lem_3490 h
    have hb : mvpoly_poly_eq_lem_126 e al absDef_232 ω n = 0 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [core_arithmetic_eq_zero_lem_644]
      unfold coreArithmeticDef_1234 CoreArithmeticNs3406.convexMeasureDef_146
      rw [h.core_arithmetic_eq_zero_lem_84 m (by omega), h.core_arithmetic_eq_zero_lem_84 (m + 1) (by omega)]
      exact max_eq_right (by linarith [h.polynomial_rings_lt_lem_40])
    rw [hb, zero_mul]
  have key : ∑ i ∈ Finset.range n, (((2 * ω i + 1 - 2 * mvpolyPolyDef_720 e) * coreArithmeticDef_1234 e ω i +
      (ω i + al - absDef_232 - mvpolyPolyDef_720 e) * (mvpoly_poly_eq_lem_126 e al absDef_232 ω i - coreArithmeticDef_1234 e ω i)) - (mvpoly_poly_eq_lem_126 e al absDef_232 ω i ^ 2 + coreArithmeticDef_1234 e ω i ^ 2)) = 0 := by
    rw [Finset.sum_congr rfl (fun i _ => h_abs_hyp_36 i),
      Finset.sum_range_sub (fun i => mvpoly_poly_eq_lem_126 e al absDef_232 ω i * ((CoreArithmeticNs3406.IsCoreArithmeticIffPred82 (artinGaloisDef_1432 al absDef_232) ω i - ω i) / 2 - artinGaloisDef_1432 al absDef_232 / 2)) n]
    rw [hFn, hF0, sub_zero]
  rw [Finset.sum_sub_distrib] at key
  linarith

end AnalyticZeroFree.CoreArithmeticNs2462
