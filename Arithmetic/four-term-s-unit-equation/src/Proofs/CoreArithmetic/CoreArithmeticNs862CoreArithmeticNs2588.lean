import Proofs.CoreArithmetic.CoreArithmeticNs862MatrixLinearExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven ArtinGaloisNs780

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D E : Derivation K F F} {S : CoreArithmeticNs212 2 K F D}
  {u θ η : Fin 4 → F} {q : S.Dir → F → F}
local notation "ι" => algebraMap K F
variable (E S u θ η q) in
structure CoreArithmeticNs2588 : Prop where
  pt : ArtinGaloisNs1088 E u θ η S.polynomial_rings_lt_lem_158 1
  hz : S.polynomial_rings_lt_lem_158 (1 ^ 7 * MatrixLinearNs332 E u θ) ≤ S.polynomial_rings_lt_lem_158 8
  fr : ∀ d, CombinatoricsGraphStruct30 (S.w d) (S.δ d) (q d)
  hs : ∃ (s : Fin 4 → F) (k : Fin 4 → K), ∀ d i, s i * s i = θ i - θ 3 ∧
    2 * s i * S.δ d (s i) = η i - η 3 + 2 * ι (k i) ∧ ι (k i) ∈ S.polynomial_rings_lt_lem_158.valuationSubring
  hH : ∀ d, S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 E (S.δ d) (q d) (absSumAbsDef u 0) (absSumAbsDef u 1)) < 1 ∧ S.polynomial_rings_lt_lem_158 (sum_eq_lem_32 E (S.δ d) (q d) (absSumAbsDef u 1) (absSumAbsDef u 2)) < 1
  matrix_linear_le_lem_368 : ∀ i, ∃ c, θ i - θ 3 = ι c
  mv : ∃ i j, ∀ c, ¬ S.polynomial_rings_lt_lem_158 (u j / u i - ι c) < 1
omit [CharZero F] in
theorem matrix_linear_exists_lem_1198 {x : F} (h : S.polynomial_rings_lt_lem_158 x = 1) : matrixLinearDef_666 S x⁻¹ * matrixLinearDef_666 S x = 1 := by
  rw [← matrix_linear_mem_lem_1366 (complex_analytic_prop_lem_94 h) h.le, inv_mul_cancel₀ fun z => by simp [z] at h, matrix_linear_mem_lem_1402]
omit [CharZero F] in
theorem core_arithmetic_eq_lem_12876 (hu : ∀ i, u i ≠ 0) : ∀ m, absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 =
    absSumAbsDef (coreArithmeticDef_26 m u) 0 * absSumAbsDef (coreArithmeticDef_26 m u) 1 * absSumAbsDef (coreArithmeticDef_26 m u) 2 * absSumAbsDef u (coreArithmeticDef_26 m id 3) ^ 4 := by
  have := hu 0; have := hu 1; have := hu 2; have := hu 3
  refine card_prod_ne_zero_lem ?_ ?_ ?_ ?_ <;> simp only [coreArithmeticDef_26, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, absSumAbsDef, id] <;> field_simp
namespace CoreArithmeticNs2588
variable (h : CoreArithmeticNs2588 E S u θ η q)
include h
omit [CharZero F] in
theorem core_arithmetic_mem_lem_348 (i : Fin 4) (hi : i ≠ 3) : matrixLinearDef_666 S (θ i - θ 3) ∈ IsAbelianHeightsLePred24 S := by
  obtain ⟨c, e⟩ := h.matrix_linear_le_lem_368 i
  exact ⟨c, e ▸ (h.pt.un i 3 hi).le, by rw [e]⟩
omit [CharZero F] in
theorem coreArithmeticDef_2204 : matrixLinearDef_666 S (absSumAbsDef u 3) = 1 := by
  rw [absSumAbsDef, neg_div, div_self (h.pt.ne 3), ← zero_sub, val_mem_lem_2 (zero_mem _) (one_mem _), core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402]
  c2 (matrix_linear_le_lem_1004 (S := S)), (matrix_linear_le_lem_1004 (S := S))
omit [CharZero F] in
theorem coreArithmeticDef_2886 {z : CoreArithmeticNs2294 S} (complexAnalyticDef_58 : ∀ i, i ≠ 3 → matrixLinearDef_666 S (θ i - θ 3) ≠ 0 ∧ matrixLinearDef_666 S (absSumAbsDef u i) = 1 + matrixLinearDef_666 S (θ i - θ 3) * z) :
    z ∉ IsAbelianHeightsLePred24 S := fun hz => by
  obtain ⟨i, j, mv⟩ := h.mv
  have u1 := (matrix_linear_le_lem_16 h.pt).1
  have c : ∀ i, matrixLinearDef_666 S (absSumAbsDef u i) ∈ IsAbelianHeightsLePred24 S := fun i => by
    rcases eq_or_ne i 3 with rfl | hi
    · rw [h.coreArithmeticDef_2204]; exact one_mem _
    · rw [(complexAnalyticDef_58 i hi).2]; exact add_mem (one_mem _) (mul_mem (h.core_arithmetic_mem_lem_348 i hi) hz)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := mul_mem (c j) (inv_mem (c i))
  rw [← eq_inv_of_mul_eq_one_left (matrix_linear_exists_lem_1198 (u1 i)), ← matrix_linear_mem_lem_1366 (u1 j).le (complex_analytic_prop_lem_94 (u1 i))] at linear_recurrence_eq_lem_500
  have := h.pt.ne i; have := h.pt.ne 3
  refine mv k ?_
  rw [show u j / u i = absSumAbsDef u j * (absSumAbsDef u i)⁻¹ by simp only [absSumAbsDef]; field_simp]
  exact (matrix_linear_iff_lem_860 (core_arithmetic_le_lem_110 (u1 j).le (complex_analytic_prop_lem_94 (u1 i))) linear_recurrence_eq_lem_486).1 linear_recurrence_eq_lem_500.symm
theorem matrix_linear_eq_lem_2192 {Y : Γ} (d : S.Dir) (h2 : S.polynomial_rings_lt_lem_158 2 ≤ Y) (hL : S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η (S.δ d)) ≤ Y) :
    S.polynomial_rings_lt_lem_158 (IsSubmoduleIffPred42 E u θ η (S.δ d) 1) ≤ Y ∧ S.polynomial_rings_lt_lem_158 (coreArithmeticDef_1412 E u θ η (S.δ d) - MatrixLinearNs2444 E u θ η (S.δ d)) < Y := by
  have a : S.polynomial_rings_lt_lem_158 (IsSubmoduleIffPred42 E u θ η (S.δ d) 1) ≤ Y := le_of_not_gt fun c => by
    have p := zero_le'.trans_lt c
    have n : IsSubmoduleIffPred42 E u θ η (S.δ d) 1 ≠ 0 := S.polynomial_rings_lt_lem_158.ne_zero_iff.1 p.ne'
    have matrix_linear_le_lem_2338 : ∀ {x}, S.polynomial_rings_lt_lem_158 x ≤ Y → S.polynomial_rings_lt_lem_158 (x * (IsSubmoduleIffPred42 E u θ η (S.δ d) 1)⁻¹) < 1 := fun b => by
      rw [← div_eq_mul_inv, map_div₀, div_lt_one₀ p]; exact b.trans_lt c
    obtain ⟨s, k, hs⟩ := h.hs
    obtain ⟨z, e0, complexAnalyticDef_58⟩ := poly_eq_lem_2 h.pt
    have := matrixDef_808 (k := fun i => ι (k i)) (core_arithmetic_prop_lem_3816 S d) (core_arithmetic_prop_lem_1628 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 complexAnalyticDef_58 (matrix_linear_le_lem_2338 h2).le
      (matrix_linear_le_lem_2338 hL).le (by rw [mul_inv_cancel₀ n]; exact one_mem _)
    rw [core_arithmetic_eq_zero_lem_802 (matrix_linear_le_lem_2338 h2), core_arithmetic_eq_zero_lem_802 (matrix_linear_le_lem_2338 hL), mul_inv_cancel₀ n, matrix_linear_mem_lem_1402] at this
    exact pow_ne_zero 2 (mul_ne_zero (fun c : z = 0 => h.coreArithmeticDef_2886 complexAnalyticDef_58 (by rw [c]; exact zero_mem _)) (mul_ne_zero (mul_ne_zero (complexAnalyticDef_58 0 (by decide)).1
      (complexAnalyticDef_58 1 (by decide)).1) (complexAnalyticDef_58 2 (by decide)).1)) (by linear_combination -this)
  obtain ⟨r, hr, e, -⟩ := val_exists_lem_160 (η := η) (core_arithmetic_prop_lem_1628 S d (h.fr d)) h.pt (by decide) (by decide) (h.hH d).1
  have b := S.polynomial_rings_lt_lem_158.map_add_le ((core_arithmetic_le_lem_5160 hr e).trans h2) ((core_arithmetic_le_lem_5160 ((matrix_linear_le_lem_16 h.pt).2 0 (by decide)).2.1.le rfl).trans a)
  rw [sub_add_cancel, map_mul, h.pt.polynomial_rings_le_lem_12, mul_one] at b
  obtain ⟨g, hg, eg⟩ := prime_exists_lem_40 h.pt.logSuppCoeffDef
  refine ⟨a, (core_arithmetic_le_lem_5160 (y := 2 * IsSubmoduleIffPred42 E u θ η (S.δ d) 0) (mul_mem (mul_mem (h.pt.MatrixLinearNs328 h.hz).le hg) h.pt.val_mem_lem_44)
    (by rw [coreArithmeticDef_1412]; linear_combination CoreArithmeticNs3660 E u * IsSubmoduleIffPred42 E u θ η (S.δ d) 0 / 7 * eg)).trans_lt ?_⟩
  rw [map_mul]
  exact (mul_le_mul' le_rfl b).trans_lt (mul_lt_of_lt_one_left
    ((zero_lt_iff.2 (S.polynomial_rings_lt_lem_158.ne_zero_iff.2 two_ne_zero)).trans_le h2) h.pt.two)
theorem combinatoricsGraphDef_306 (d : S.Dir) : S.w d (CoreArithmeticNs820 E u (S.δ d)) ≤ S.w d 2 := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h.pt
  have a : ∀ i, i ≠ 3 → S.w d (q d (absSumAbsDef u i) / absSumAbsDef u i ^ 2) ≤ 1 ∧ coreArithmeticDef_730 E u i 3 ∈ (S.w d).valuationSubring := fun i hi => by
    obtain ⟨c, e⟩ := h.matrix_linear_le_lem_368 i
    refine ⟨?_, (sum_ne_zero_of_abs_lem S d (((core_arithmetic_eq_lem_20322 i hi).1.trans_lt h.pt.two).trans_eq (h.pt.un i 3 hi).symm)).trans_le ?_⟩
    · rw [map_div₀, map_pow, div_le_one₀ (pow_pos (zero_lt_iff.2 ((S.w d).ne_zero_iff.2 (h.pt.toPolynomialRingsNs280.matrixLinearDef_936 i))) 2)]
      exact (h.fr d).bound _
    · rw [e, core_arithmetic_lt_lem_44, ← e]; exact (h.pt.un i 3 hi).le
  have H := core_arithmetic_eq_zero_lem_950 S d norm_eventually_lem_12 (h.hH d).1
  rw [sum_eq_lem_32, h.pt.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922, h.pt.toPolynomialRingsNs280.core_arithmetic_eq_lem_8922] at H
  obtain ⟨a1, a2⟩ := a 0 (by decide)
  obtain ⟨a3, polynomial_rings_le_lem_1128⟩ := a 1 (by decide)
  have := h.pt.toPolynomialRingsNs280.matrixLinearDef_936 0; have := h.pt.toPolynomialRingsNs280.matrixLinearDef_936 1
  refine core_arithmetic_le_lem_5160 (r := LevelSeven.combinatoricsGraphDef_306 E (S.δ d) (absSumAbsDef u 0) (absSumAbsDef u 1)) (polynomial_rings_exists_lem_588 ((congrArg (S.w d) (by ring)).trans_le
    ((S.w d).map_sub_le H.le (add_mem (s := (S.w d).valuationSubring) (add_mem (mul_mem a1 (pow_mem polynomial_rings_le_lem_1128 2))
      (mul_mem a3 (pow_mem a2 2))) (mul_mem a2 polynomial_rings_le_lem_1128))))) ?_
  simp only [CoreArithmeticNs820, LevelSeven.combinatoricsGraphDef_306, symbol, h.pt.toPolynomialRingsNs280.IsPolynomialRingsExistsPred178]
  field_simp
theorem exit (cm : IsCoreArithmeticExistsPred284 S ∅) {y : K} {L : F} (h2 : 2 * ι y ∈ S.polynomial_rings_lt_lem_158.valuationSubring) (hL : L ∈ S.polynomial_rings_lt_lem_158.valuationSubring)
    (h0 : S.polynomial_rings_lt_lem_158 (2 * ι y) = 1 ∨ S.polynomial_rings_lt_lem_158 L = 1) (hl : ∀ d, S.polynomial_rings_lt_lem_158 (MatrixLinearNs2444 E u θ η (S.δ d) * ι y - L) < 1)
    (hA : ∀ d, (∀ i, S.w d (absSumAbsDef u i) = 1) → S.w d L ≤ 1 ∧ S.w d (IsSubmoduleIffPred42 E u θ η (S.δ d) 1 * ι y) ≤ 1)
    (hP : ∀ d, ∃ j, S.w d (absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4) ≤ S.w d (absSumAbsDef u j) ^ 4) :
    ∃ d i, S.w d (absSumAbsDef u i) < 1 ∧ (∀ j, S.w d (absSumAbsDef u j) ≤ 1) ∧ 1 ≤ S.w d (absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4) := by
  obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := matrix_linear_le_lem_16 h.pt
  obtain ⟨s, k, hs⟩ := h.hs
  obtain ⟨z, e0, complexAnalyticDef_58⟩ := poly_eq_lem_2 h.pt
  have two := matrix_linear_le_lem_1004 (S := S)
  have matrixLinearDef_936 : absSumAbsDef u 0 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 0).le
  have g1 : absSumAbsDef u 1 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 1).le
  have g2 : absSumAbsDef u 2 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (u1 2).le
  have h_ne_hyp_174 : absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := by vr
  have polynomial_rings_eq_of_inj_prod_lem : ∀ d i, val d (matrixLinearDef_666 S (absSumAbsDef u i)) = S.w d (absSumAbsDef u i) := fun d i => core_arithmetic_eq_zero_lem_624 d (u1 i)
  have c0 : matrixLinearDef_666 S (θ 0 - θ 3) ∈ (toPolynomialRingsNs712 cm).C := h.core_arithmetic_mem_lem_348 0 (by decide)
  have c1 : matrixLinearDef_666 S (θ 1 - θ 3) ∈ (toPolynomialRingsNs712 cm).C := h.core_arithmetic_mem_lem_348 1 (by decide)
  have matrix_linear_eq_lem_12938 : matrixLinearDef_666 S (θ 2 - θ 3) ∈ (toPolynomialRingsNs712 cm).C := h.core_arithmetic_mem_lem_348 2 (by decide)
  have ideal_norm_ideal_iff_lem : matrixLinearDef_666 S (2 * ι y) ∈ (toPolynomialRingsNs712 cm).C := ⟨2 * y, by rwa [map_mul, map_ofNat], by rw [map_mul, map_ofNat]⟩
  have coreArithmeticDef_926 : ∀ i, matrixLinearDef_666 S (ι (k i)) ∈ (toPolynomialRingsNs712 cm).C := fun i => by
    by_cases c : S.polynomial_rings_lt_lem_158 (ι (k i)) ≤ 1
    exacts [⟨_, c, rfl⟩, by rw [matrixLinearDef_666, dif_neg c]; exact zero_mem _]
  have matrixLinearDef_1192 : ∀ d j, S.w d (absSumAbsDef u j) ≤ max 1 (val d z) := fun d j => by
    rw [← polynomial_rings_eq_of_inj_prod_lem]
    rcases eq_or_ne j 3 with rfl | hj
    · rw [h.coreArithmeticDef_2204, map_one]; exact le_max_left _ _
    · have c : matrixLinearDef_666 S (θ j - θ 3) ∈ (toPolynomialRingsNs712 cm).C := h.core_arithmetic_mem_lem_348 j hj
      rw [(complexAnalyticDef_58 j hj).2, ← pow_one (max _ _)]
      exact (show (toPolynomialRingsNs712 cm).H z 1 (1 + matrixLinearDef_666 S (θ j - θ 3) * z) by hh) d
  have core_arithmetic_le_lem_5014 : matrixLinearDef_666 S (CoreArithmeticNs3660 E u)⁻¹ * (matrixLinearDef_666 S (θ 0 - θ 3) * matrixLinearDef_666 S (θ 1 - θ 3) * matrixLinearDef_666 S (θ 2 - θ 3)) = 1 := by
    have matrix_linear_le_lem_2040 : coreArithmeticDef_730 E u 1 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.pt.polynomial_rings_le_lem_12.le
    have polynomial_rings_le_lem_1078 : coreArithmeticDef_730 E u 2 3 ∈ S.polynomial_rings_lt_lem_158.valuationSubring := h.pt.mvpoly_poly_eq_lem_1986.le
    have artinGaloisDef_192 : CoreArithmeticNs3660 E u ∈ S.polynomial_rings_lt_lem_158.valuationSubring := (h.pt.MatrixLinearNs328 h.hz).le
    have a := core_arithmetic_eq_zero_lem_802 ((h.pt.abelianHeightsDef_240 h.hz).trans_lt h.pt.two)
    rw [sub_neg_eq_add] at a
    simp (disch := vr) only [val_mem_lem_48, val_mem_lem_2, diff_eq_lem_124, submoduleMatrixMatrixDef, core_arithmetic_eq_zero_lem_174, core_arithmetic_eq_zero_lem_902, matrix_linear_mem_lem_1402] at a
    rw [(core_arithmetic_eq_lem_20322 1 (by decide)).2.2, (core_arithmetic_eq_lem_20322 2 (by decide)).2.2] at a
    rw [e0]
    c2 two, matrix_linear_exists_lem_1198 (h.pt.MatrixLinearNs328 h.hz) + matrixLinearDef_666 S (CoreArithmeticNs3660 E u)⁻¹ * a
  have convexMeasureDef_106 := right_ne_zero_of_mul (core_arithmetic_le_lem_5014.trans_ne one_ne_zero)
  have three : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := fun a b c i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨d, i, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := core_arithmetic_exists_lem_940 (G := toPolynomialRingsNs712 cm) (P := matrixLinearDef_666 S (absSumAbsDef u 0 * absSumAbsDef u 1 * absSumAbsDef u 2 * L ^ 4))
    (t := ![matrixLinearDef_666 S (θ 0 - θ 3), matrixLinearDef_666 S (θ 1 - θ 3), matrixLinearDef_666 S (θ 2 - θ 3)]) (h.coreArithmeticDef_2886 complexAnalyticDef_58)
    (three ⟨c0, (complexAnalyticDef_58 0 (by decide)).1⟩ ⟨c1, (complexAnalyticDef_58 1 (by decide)).1⟩ ⟨matrix_linear_eq_lem_12938, (complexAnalyticDef_58 2 (by decide)).1⟩) e0
    (pow_mem (mul_mem (mul_mem ideal_norm_ideal_iff_lem (mul_mem (mul_mem c0 c1) matrix_linear_eq_lem_12938)) (add_mem (add_mem (coreArithmeticDef_926 0) (coreArithmeticDef_926 1)) (coreArithmeticDef_926 2))) 4)
    (mul_mem (pow_mem ideal_norm_ideal_iff_lem 2) (pow_mem (mul_mem (mul_mem c0 c1) matrix_linear_eq_lem_12938) 3))
    (fun (d : S.Dir) => by
      obtain ⟨j, hj⟩ := hP d
      exact ((abs_exists_lem_370 d h_ne_hyp_174).trans hj).trans (pow_le_pow_left' (matrixLinearDef_1192 d j) 4))
    (by
      by_cases c : matrixLinearDef_666 S (2 * ι y) = 0
      · refine Or.inr ⟨by rw [c]; ring, fun c' => ((matrix_linear_eq_zero_lem_638 h_ne_hyp_174).1 c').ne ?_⟩
        rw [map_mul, map_mul, map_mul, map_pow, u1, u1, u1, h0.resolve_left ((matrix_linear_eq_zero_lem_638 h2).1 c).ne]; simp
      · exact Or.inl (mul_ne_zero (pow_ne_zero 2 c) (pow_ne_zero 3 convexMeasureDef_106)))
    (fun (d : S.Dir) hd => by
      have hd' : val d z < 1 := hd
      have linear_recurrence_eq_lem_486 : ∀ {x}, x ∈ (toPolynomialRingsNs712 cm).C → x ∈ (val d).valuationSubring := fun c => (toPolynomialRingsNs712 cm).const d _ c
      have un : ∀ i, S.w d (absSumAbsDef u i) = 1 := fun i => by
        rw [← polynomial_rings_eq_of_inj_prod_lem]
        rcases eq_or_ne i 3 with rfl | hi
        · rw [h.coreArithmeticDef_2204, map_one]
        · rw [(complexAnalyticDef_58 i hi).2]
          refine Valuation.map_one_add_of_lt _ ?_
          rw [mul_comm, map_mul]; exact mul_lt_one_of_lt_of_le hd' (linear_recurrence_eq_lem_486 (h.core_arithmetic_mem_lem_348 i hi))
      have linear_recurrence_eq_lem_500 : ∀ {x}, S.w d x ≤ 1 → matrixLinearDef_666 S x ∈ (val d).valuationSubring := fun c => (abs_exists_lem_370 d (matrix_linear_mem_lem_1976 S d norm_eventually_lem_12 c)).trans c
      have IsFinrankExistsPred28 := S.polynomial_rings_lt_lem_158.map_add_le (hl d).le hL
      rw [sub_add_cancel] at IsFinrankExistsPred28
      have sc := matrixDef_808 (k := fun i => ι (k i)) (core_arithmetic_prop_lem_3816 S d) (core_arithmetic_prop_lem_1628 S d (h.fr d)) h.pt h.hz (hs d) (h.hH d) e0 complexAnalyticDef_58 h2 IsFinrankExistsPred28
        (matrix_linear_mem_lem_1976 S d norm_eventually_lem_12 (hA d un).2)
      rw [(matrix_linear_iff_lem_860 IsFinrankExistsPred28 hL).2 (hl d)] at sc
      have m1 := linear_recurrence_eq_lem_500 (hA d un).1
      have log_sum_prod_exists_lem := linear_recurrence_eq_lem_500 (hA d un).2
      have abelian_heights_eq_lem_2914 := linear_recurrence_eq_lem_500 (x := q d (absSumAbsDef u 1) * (absSumAbsDef u 1)⁻¹ ^ 2) (mul_mem (s := (S.w d).valuationSubring)
        (((h.fr d).bound _).trans (pow_le_one' (un 1).le 2)) (pow_mem (complex_analytic_prop_lem_94 (un 1)) 2))
      have val_fld_1812 := linear_recurrence_eq_lem_486 c1; have val_fld_5106 := linear_recurrence_eq_lem_486 matrix_linear_eq_lem_12938; have val_fld_2816 := linear_recurrence_eq_lem_486 ideal_norm_ideal_iff_lem
      have val_fld_4138 := linear_recurrence_eq_lem_486 (coreArithmeticDef_926 0); have val_fld_5732 := linear_recurrence_eq_lem_486 (coreArithmeticDef_926 1); have val_fld_3294 := linear_recurrence_eq_lem_486 (coreArithmeticDef_926 2)
      have witt_subspace_eq_lem_2366 : z ∈ (val d).valuationSubring := hd'.le
      have n1 := (complexAnalyticDef_58 1 (by decide)).1
      show val d _ ≤ val d z ^ 4
      rw [← map_pow, diff_eq_lem_124 (by vr) (by vr), diff_eq_lem_124 (by vr) g2, diff_eq_lem_124 matrixLinearDef_936 g1, submoduleMatrixMatrixDef hL]
      simp only [Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [(complexAnalyticDef_58 0 (by decide)).2, (complexAnalyticDef_58 1 (by decide)).2, (complexAnalyticDef_58 2 (by decide)).2] at sc ⊢
      rw [e0] at sc core_arithmetic_le_lem_5014 ⊢
      generalize matrixLinearDef_666 S (θ 1 - θ 3) = t1, matrixLinearDef_666 S (θ 2 - θ 3) = t2, matrixLinearDef_666 S L = l, matrixLinearDef_666 S (2 * ι y) = e, matrixLinearDef_666 S (ι (k 0)) = linear_recurrence_eq_lem_476,
        matrixLinearDef_666 S (ι (k 1)) = k1', matrixLinearDef_666 S (ι (k 2)) = matrix_linear_eq_lem_1882, matrixLinearDef_666 S (IsSubmoduleIffPred42 E u θ η (S.δ d) 1 * ι y) = x,
        matrixLinearDef_666 S (q d (absSumAbsDef u 1) * (absSumAbsDef u 1)⁻¹ ^ 2) = n, matrixLinearDef_666 S (CoreArithmeticNs3660 E u)⁻¹ = m at sc core_arithmetic_le_lem_5014 m1 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 val_fld_1812 val_fld_5106 val_fld_2816 val_fld_4138 val_fld_5732 val_fld_3294 n1 ⊢
      obtain ⟨X, hX⟩ : ∃ X, X = ((t1 + t2) * t1 * t2) ^ 2 * (((t1 + t2) * t2) ^ 2 * (x ^ 2 + e ^ 2 * n) +
        e ^ 2 * ((t1 + t2) * t1 * t2 * t1 + (linear_recurrence_eq_lem_476 * (t1 + t2) + k1' * t1 + matrix_linear_eq_lem_1882 * t2) ^ 2)) := ⟨_, rfl⟩
      have h_mem_hyp_1364 : X ∈ (val d).valuationSubring := by rw [hX]; vr
      have s1 : ((1 + (t1 + t2) * z) * l) ^ 2 = z ^ 2 * X + e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 * z +
          (e * ((t1 + t2) * t1 * t2) * (linear_recurrence_eq_lem_476 + k1' + matrix_linear_eq_lem_1882)) ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 n1) (by
        c2 two, ((t1 + t2) * t1 * t2) ^ 2 * sc + (t1 * z) ^ 2 * hX +
          (t1 * (1 + (t1 + t2) * z) * l) ^ 2 * (m * ((t1 + t2) * t1 * t2) + 1) * core_arithmetic_le_lem_5014)
      have IsCoreArithmeticLePred324 : e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 ∈ (val d).valuationSubring := by vr
      generalize e ^ 2 * ((t1 + t2) * t1 * t2) ^ 3 = b, e * ((t1 + t2) * t1 * t2) * (linear_recurrence_eq_lem_476 + k1' + matrix_linear_eq_lem_1882) = a at s1 IsCoreArithmeticLePred324 ⊢
      exact core_arithmetic_le_lem_5160 (r := (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) * (X ^ 2 + (t1 + t2) ^ 4 * l ^ 4) +
        b ^ 2 * (t1 ^ 2 + t1 * t2 + t2 ^ 2 + (t1 + t2) * t1 * t2 * z)) (by vr) (by
        c2 two, (1 + (t1 + t2) * z) * (1 + t1 * z) * (1 + t2 * z) *
          (((1 + (t1 + t2) * z) * l) ^ 2 + z ^ 2 * X + b * z + a ^ 2) * s1))
  change S.Dir at d
  obtain ⟨j, hj, polynomial_rings_eq_lem_3516⟩ : ∃ j, j ≠ 3 ∧ val d (1 + matrixLinearDef_666 S (θ j - θ 3) * z) < 1 := by
    fin_cases i
    exacts [⟨0, by decide, mvpoly_poly_eq_lem_1986⟩, ⟨1, by decide, mvpoly_poly_eq_lem_1986⟩, ⟨2, by decide, mvpoly_poly_eq_lem_1986⟩]
  have matrix_linear_mem_lem_1776 := (val d).map_sub_le polynomial_rings_eq_lem_3516.le (val d).map_one.le
  rw [add_sub_cancel_left, map_mul, show val d (matrixLinearDef_666 S (θ j - θ 3)) = 1 from
    PolynomialRingsNs712.tensor_liouville_prop_lem_2 (G := toPolynomialRingsNs712 cm) (h.core_arithmetic_mem_lem_348 j hj) (complexAnalyticDef_58 j hj).1 d, one_mul] at matrix_linear_mem_lem_1776
  rw [← (complexAnalyticDef_58 j hj).2, polynomial_rings_eq_of_inj_prod_lem] at polynomial_rings_eq_lem_3516
  exact ⟨d, j, polynomial_rings_eq_lem_3516, fun j => (matrixLinearDef_1192 d j).trans (max_le le_rfl matrix_linear_mem_lem_1776), polynomial_rings_eq_lem_4406.ge.trans (abs_exists_lem_370 d h_ne_hyp_174)⟩
end CoreArithmeticNs2588

end Arithmetic2.CoreArithmeticNs862
