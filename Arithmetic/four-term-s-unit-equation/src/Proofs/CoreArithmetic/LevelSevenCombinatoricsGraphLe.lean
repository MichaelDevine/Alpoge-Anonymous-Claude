import Proofs.CoreArithmetic.LevelSevenCoreArithmeticLt

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem combinatorics_graph_le_lem_38 {w : Valuation F Γ} {δ q : F → F} (ap : ConvexMeasureNs14 2 w δ) (fr : CombinatoricsGraphStruct30 w δ q) (polynomial_rings_not_lem_24 : (2 : F) ≠ 0) {g h c : F}
    (hg : g ≠ 0) (hh : h ≠ 0) {Y : Γ} (h1 : w (c * combinatoricsGraphDef_306 D δ g h) ≤ Y) (h2 : w (c * artinGaloisDef_26 D g) ≤ Y) (h3 : w (c * artinGaloisDef_26 D h) ≤ Y) :
    w (c ^ 2 * sum_eq_lem_32 D δ q (-g) h) ≤ Y ^ 2 := by
  have d0 : δ 0 = 0 := by simpa using ap.add 0 0
  have r : w ((δ g + δ (-g)) / (2 * g)) ≤ 1 := by
    have := ap.add g (-g)
    rw [add_neg_cancel, d0, zero_sub, ← neg_add', w.map_neg, w.map_neg, max_self] at this
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [polynomial_rings_not_lem_24, hg])), map_mul]; simpa using this
  have b : ∀ a, a ≠ 0 → w (q a / a ^ 2) ≤ 1 := fun a ha => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 (by simp [ha])), map_pow]; exact fr.bound a
  have e : c ^ 2 * sum_eq_lem_32 D δ q (-g) h = (c * combinatoricsGraphDef_306 D δ g h - (δ g + δ (-g)) / (2 * g) * (c * artinGaloisDef_26 D h)) ^ 2 +
      q (-g) / (-g) ^ 2 * (c * artinGaloisDef_26 D h) ^ 2 + q h / h ^ 2 * (c * artinGaloisDef_26 D g) ^ 2 + c * artinGaloisDef_26 D g * (c * artinGaloisDef_26 D h) := by
    simp only [sum_eq_lem_32, combinatoricsGraphDef_306, symbol, artinGaloisDef_26, map_neg]; field_simp; ring
  have p : ∀ a, w a ≤ Y → w (a ^ 2) ≤ Y ^ 2 := fun a ha => by rw [map_pow]; exact pow_le_pow_left₀ zero_le' ha 2
  rw [e]
  refine w.map_add_le (w.map_add_le (w.map_add_le (p _ (w.map_sub_le h1 ?_)) ?_) ?_) ?_ <;> rw [map_mul]
  · exact (mul_le_of_le_one_left' r).trans h3
  · exact (mul_le_of_le_one_left' (b _ (neg_ne_zero.2 hg))).trans (p _ h3)
  · exact (mul_le_of_le_one_left' (b _ hh)).trans (p _ h2)
  · rw [sq]; exact mul_le_mul' h2 h3

theorem core_arithmetic_eq_lem_8556 (hD : IsCombinatoricsGraphLtPred4) : IsCombinatoricsGraphLtPred28 := by
  rintro ⟨-, hS, -, hN, -⟩ K F _ _ _ _ _ D u s w δ q h2 ap fr convexMeasureDef_642 l1 ⟨σ, E, h_step_hyp_7516, h_step_hyp_43428, prod_eq_lem_152⟩
  have IsMatrixSumEqPred2 := hS K F D u s w δ q h2 ap fr
  have polynomial_rings_not_lem_24 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  obtain ⟨-, -, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := (combinatorics_graph_lt_lem_792 s (w.map_add_lt convexMeasureDef_642 l1)).resolve_left fun c => convexMeasureDef_642.ne c.1
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_ne_zero_hyp_176 : w (u 3 / u 2) = 1 := by rw [map_div₀, wittMvpolyPolyDef_84.trans core_arithmetic_eq_lem_20322.symm, div_self (pos v2).ne']
  have h_eq_hyp_176 := lt v2 (core_arithmetic_eq_lem_20322 ▸ convexMeasureDef_642)
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ {a b : F}, w a < norm_le_lem w u → w b = norm_le_lem w u → w (a + b) = norm_le_lem w u := fun ha hb =>
    (w.map_add_eq_of_lt_right (hb ▸ ha)).trans hb
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ PolynomialRingsNs1248 D w δ u → nu_2 w u G < PolynomialRingsNs1248 D w δ u :=
    fun e hf hk => by
      rw [nu_2, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 IsMatrixSumEqPred2.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ G, nu_2 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prod_eq_lem_546 w u 1
  have R : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ PolynomialRingsNs1248 D w δ u := by
    by_cases z : polynomial_rings_eq_lem_2 D w u < tensor_liouville_eq_lem D w u
    · rw [IsMatrixSumEqPred2.2.2 z]; exact le_max_of_le_left (le_max_left _ _)
    have nz : ¬ IsCombinatoricsGraphExistsPred20 D w u := by
      rintro ⟨i, hi⟩
      have := (hD K F D _ (s.combinatoricsGraphDef_24 (Equiv.swap 1 i.succ)) w (by rw [core_arithmetic_eq_lem_16528]; exact hi)).1
      rw [combinatorics_graph_eq_lem_5604] at this
      fin_cases i
      · exact z (by rw [coreArithmeticDef_2112, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326] at hi; exact hi)
      · exact this.ne (matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_642 core_arithmetic_eq_lem_20322)
      · exact this.ne (matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_642 wittMvpolyPolyDef_84)
    have : polynomial_rings_eq_lem_2 D w u ≤ tensor_liouville_eq_lem D w u := max_le (core_arithmetic_le_lem_5818 _ _ _ _) (core_arithmetic_le_lem_5818 _ _ _ _)
    calc _ ≤ (tensor_liouville_eq_lem D w u * tensor_liouville_eq_lem D w u) ^ 7 := by gcongr
      _ = tensor_liouville_eq_lem D w u ^ 14 := by rw [← sq, ← pow_mul]
      _ ≤ PolynomialRingsNs1248 D w δ u := by rw [PolynomialRingsNs1248, dif_neg nz]; exact pow_le_pow_left₀ zero_le' (le_max_left _ _) _
  have R' : ∀ i j k l, pp D w u k l ≤ polynomial_rings_eq_lem_2 D w u → w (linearRecurrenceDef D u i j 3 * linearRecurrenceDef D u k l 3) ^ 7 ≤ PolynomialRingsNs1248 D w δ u := fun i j k l h =>
    le_trans (by rw [map_mul, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84]; gcongr; exact core_arithmetic_le_lem_5818 _ _ _ _) R
  suffices h : ∃ E' M, IsCombinatoricsGraphLtPred2 D w δ q u E' ∧ nu_2 w u (E' - M) < PolynomialRingsNs1248 D w δ u ∧
      w M = w (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2) by
    obtain ⟨E', M, i', c, m⟩ := h
    have a := (((hN K F D u s w δ q h2 ap fr).2 E' i').2 σ E h_step_hyp_7516 h_step_hyp_43428).trans_lt
      (mul_lt_of_lt_one_left (zero_lt_iff.2 IsMatrixSumEqPred2.1) (pow_lt_one₀ zero_le' h2 (by norm_num)))
    rw [prod_eq_lem_546, h_step_hyp_7516] at prod_eq_lem_152
    rw [polynomial_rings_exists_of_coeff_lem_6] at a c
    rw [← w.map_eq_of_sub_lt (combinatorics_graph_lt_lem_76 (a.trans_eq prod_eq_lem_152.symm))] at prod_eq_lem_152
    rw [Valuation.map_sub_swap] at c
    rw [← w.map_eq_of_sub_lt (combinatorics_graph_lt_lem_76 (c.trans_eq prod_eq_lem_152.symm)), m, ← polynomial_rings_exists_of_coeff_lem_6, nu_2,
      show (∏ i, u i) ^ 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2) ^ 7 / u 0 =
        (u 3 / u 2) ^ 5 * (linearRecurrenceDef D u 0 1 3 * linearRecurrenceDef D u 1 3 3) by
          rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 1 / u 3) = x; generalize artinGaloisDef_26 D (u 0 / u 1) = y; field_simp,
      map_mul, map_pow, h_ne_zero_hyp_176, one_pow, one_mul, map_mul] at prod_eq_lem_152
    rwa [core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84, core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84]
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := s.core_arithmetic_eq_zero_lem_1008
  by_cases N : MatrixLinearExpansionNs D w u
  · have h_ne_zero_hyp_1158 := s.off 0 1 (by decide)
    have h_eq_hyp_6922 : w (u 0) = w (u 1) := convex_measure_eq_of_prime_lem_54 (by rw [add_comm]; exact N.2.1)
    have core_arithmetic_le_lem_2474 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_eq_hyp_6922, div_self (pos v1).ne']
    have IsNormAbsLtPred : (u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
        (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) + u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3 := by
      rw [core_arithmetic_eq_zero_lem_898 h_ne_zero_hyp_1158 v3, core_arithmetic_eq_zero_lem_898 v1 v3, core_arithmetic_eq_zero_lem_898 v0 v1, map_add]; field_simp; ring
    have mvpoly_poly_eq_lem_1986 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.card_prod_ne_zero_lem
    have on : artinGaloisDef_26 D (-(u 1 / u 3)) = artinGaloisDef_26 D (u 1 / u 3) := by simp [artinGaloisDef_26, neg_div_neg_eq]
    refine ⟨_, u 3 / u 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2), .inl ⟨N, rfl⟩, ?_, by rw [map_mul, h_ne_zero_hyp_176, one_mul]⟩
    have e : combinatoricsGraphDef_90 D δ q u / u 0 - u 3 / u 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2) =
        ((u 0 + u 1) / u 3) ^ 2 * sum_eq_lem_32 D δ q (-(u 1 / u 3)) ((u 0 + u 1) / u 3) * (u 3 ^ 2 / (u 0 * u 2 ^ 2)) := by
      simp only [combinatoricsGraphDef_90, neg_div, mvpoly_poly_eq_lem_1986, on]
      rw [show ∀ b x y : F, b * x * (y - x) = x * (b * y - b * x) from fun _ _ _ => by ring, IsNormAbsLtPred]
      generalize sum_eq_lem_32 D δ q _ _ = f; generalize artinGaloisDef_26 D (u 1 / u 3) = x; generalize artinGaloisDef_26 D (u 0 / u 1) = y
      field_simp; ring
    have Z := IsMatrixSumEqPred2.2.2 N.1
    have key : ∀ y : F, nu_2 w u (y ^ 2 * (u 3 ^ 2 / (u 0 * u 2 ^ 2))) < PolynomialRingsNs1248 D w δ u → w (u 1 * combinatoricsGraphDef_558 D δ u) ≤ w y →
        w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3)) ≤ w y → w (u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3) ≤ w y →
        nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0 - u 3 / u 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2)) < PolynomialRingsNs1248 D w δ u := fun y h a b c => by
      have := combinatorics_graph_le_lem_38 (D := D) ap fr polynomial_rings_not_lem_24 (div_ne_zero v1 v3) (div_ne_zero h_ne_zero_hyp_1158 v3) (c := (u 0 + u 1) / u 3)
        (by convert a using 2; unfold combinatoricsGraphDef_558; generalize combinatoricsGraphDef_306 D δ _ _ = j; field_simp) b (IsNormAbsLtPred ▸ w.map_add_le b c)
      refine lt_of_le_of_lt ?_ h
      rw [e, polynomial_rings_exists_of_coeff_lem_6, polynomial_rings_exists_of_coeff_lem_6, map_mul, map_mul w (y ^ 2), map_pow w y]; gcongr
    have linear_recurrence_eq_lem_486 := key (u 1 * combinatoricsGraphDef_558 D δ u) (small (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
      (k := ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize combinatoricsGraphDef_558 D δ u = j; field_simp)
      (by simp only [map_mul, map_pow, core_arithmetic_le_lem_2474, h_ne_zero_hyp_176, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_eq_hyp_176 (by norm_num))
      (by rw [Z, map_pow, ← pow_mul, map_mul, map_pow w (u 3), wittMvpolyPolyDef_84]
          refine le_max_of_le_right (le_max_of_le_right ?_)
          rw [prodDef_92, if_pos N])) le_rfl
    have linear_recurrence_eq_lem_500 := key ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))
      (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
      (k := ((u 0 + u 1) / u 3) ^ 7 * linearRecurrenceDef D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
      (by rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
      (by simp only [map_mul, map_pow, core_arithmetic_le_lem_2474, h_ne_zero_hyp_176, one_pow, mul_one]
          exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
      (by rw [Z]
          refine le_max_of_le_left (le_max_of_le_right ?_)
          rw [matrix_linear_eq_of_mvpoly_poly_lem_4, h_eq_hyp_6922, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, max_self, max_self, min_eq_left l1.le, map_div₀, map_mul, map_pow, map_pow, map_pow,
            map_div₀, map_div₀, wittMvpolyPolyDef_84, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84]
          have := core_arithmetic_le_lem_5818 (D := D) w u 1 3
          refine pow_le_pow_left₀ zero_le' ?_ 7
          rw [div_eq_mul_inv, div_eq_mul_inv (_ * tensor_liouville_eq_lem D w u ^ 2)]
          exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
    have linear_recurrence_eq_lem_320 := key (u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3) (small (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
      (k := linearRecurrenceDef D u 0 1 3 * linearRecurrenceDef D u 0 1 3) (by rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 0 / u 1) = x; field_simp)
      (by simp only [map_mul, map_pow, h_ne_zero_hyp_176, one_pow, mul_one]; exact pow_lt_one₀ zero_le' h_eq_hyp_176 (by norm_num))
      (R' 0 1 0 1 (le_max_left _ _)))
    by_contra c
    have c1 := fun a b => c (linear_recurrence_eq_lem_486 a b); have c2 := fun a b => c (linear_recurrence_eq_lem_500 a le_rfl b); have matrix_linear_eq_lem_12938 := fun a b => c (linear_recurrence_eq_lem_320 a b le_rfl)
    generalize w (u 1 * combinatoricsGraphDef_558 D δ u) = x at c1 c2 matrix_linear_eq_lem_12938
    generalize w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3)) = y at c1 c2 matrix_linear_eq_lem_12938
    generalize w (u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3) = z at c1 c2 matrix_linear_eq_lem_12938
    rcases le_total x y with a | a
    · exact (le_total z y).elim (c2 a) fun b => matrix_linear_eq_lem_12938 (a.trans b) b
    · exact (le_total z x).elim (c1 a) fun b => matrix_linear_eq_lem_12938 b (a.trans b)
  · have t0 : coreArithmeticDef_2112 0 u = u := by ext i; simp [coreArithmeticDef_2112]
    have core_arithmetic_le_lem_2850 : IsCombinatoricsGraphLtPred2 D w δ q (u ∘ Equiv.swap 0 2) (complexAnalyticDef_2 D δ q (u ∘ Equiv.swap 0 2) / u 2) := by
      refine .inr ⟨fun i c => ?_,    .inl ⟨by rw [combinatorics_graph_eq_lem_5604]; exact core_arithmetic_eq_lem_20322, rfl⟩⟩
      fin_cases i
      · exact absurd (show w (u 2    + u 1) < w (u 1) from c.2.1) (by rw [add_comm, matrix_linear_mem_of_mvpoly_poly_lem_134 l1 core_arithmetic_eq_lem_20322]; exact l1.not_gt)
      · exact absurd (show w (u 2    + u 0) < w (u 0) from c.2.1) (by rw [add_comm, matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_642 core_arithmetic_eq_lem_20322]; exact convexMeasureDef_642.not_gt)
      · obtain ⟨a, b, c⟩ := c
        have e : w (u 0 + u 1) = w   (u 2 + u 3) := by
          rw [show u 0 + u 1 = -(u   2 + u 3) by linear_combination s.card_prod_ne_zero_lem, w.map_neg]
        rw [coreArithmeticDef_2112, core_arithmetic_eq_lem_16528, core_arithmetic_eq_lem_16528, polynomial_rings_eq_lem_2, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, combinatorics_graph_eq_lem_1326, max_comm] at a
        exact N ⟨a, e.trans_lt c,    e.trans_lt b⟩
    have polynomial_rings_eq_lem_4406 := ((hN K F D _ (s.combinatoricsGraphDef_24 _) w δ q h2 ap fr).2 _ core_arithmetic_le_lem_2850).1
    rw [IsMatrixSumEqPred2.2.1, nu_2, show ∏ i, (u ∘ Equiv.swap 0 2) i = ∏ i, u i from Equiv.prod_comp _ u] at polynomial_rings_eq_lem_4406
    refine ⟨_, _, .inr ⟨fun i c =>   ?_, .inr ⟨convexMeasureDef_642, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, rfl⟩⟩, ?_, rfl⟩
    · fin_cases i
      · exact N (t0 ▸ c)
      · exact (show w (u 0 + u 2)    < w (u 2) from c.2.1).ne ((matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_642 core_arithmetic_eq_lem_20322).trans core_arithmetic_eq_lem_20322.symm)
      · exact (show w (u 0 + u 3)    < w (u 3) from c.2.1).ne ((matrix_linear_mem_of_mvpoly_poly_lem_134 convexMeasureDef_642 wittMvpolyPolyDef_84).trans wittMvpolyPolyDef_84.symm)
    refine (combinatorics_graph_le_lem_2460 w u 1 _ (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 2 / u 3) / u 2)).trans_lt (max_lt ?_ ?_)
    · refine small (f := (u 0 / u    2) ^ 6) ?_ (by rw [map_pow]; exact pow_lt_one₀ zero_le' h_eq_hyp_176 (by norm_num)) polynomial_rings_eq_lem_4406
      rw [artinGaloisDef_1432, show (u ∘ Equiv.swap 0 2) 0 = u 2 from rfl]
      generalize complexAnalyticDef_2 D δ q _ = H
      rw [show ∀ x y z : F, u 0 *    H / u 2 ^ 2 + x * (y + z) / u 2 - x * y / u 2 - x * z / u 2 = u 0 * H / u 2 ^ 2 from
        fun _ _ _ => by ring]
      field_simp
    · refine small (f := u 0 / u 2   * (u 1 / u 2) * (u 3 / u 2) ^ 4) ?_ ?_ (R' 1 3 2 3 (le_max_right _ _))
      · rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 1 / u 3) = x; generalize artinGaloisDef_26 D (u 2 / u 3) = y; field_simp
      · rw [map_mul, map_pow, h_ne_zero_hyp_176, one_pow, mul_one, map_mul]
        exact (mul_le_of_le_one_right' (lt v2 (core_arithmetic_eq_lem_20322 ▸ l1)).le).trans_lt h_eq_hyp_176

end Arithmetic2.LevelSeven
