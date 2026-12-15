import Proofs.CoreArithmetic.LevelSevenCombinatoricsGraphLe

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem core_arithmetic_lt_lem_350 (δ : F → F) (u : Fin 4 → F) (i j : Fin 4) : u i + u j ∈ complex_analytic_eq_lem_98 D δ u := by
  unfold complex_analytic_eq_lem_98
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨i, List.mem_finRange i,
    List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.2 ⟨j, rfl⟩))⟩))

theorem val_eq_lem_210 [IsAlgClosed K] [CharZero K] (hS : IsMatrixLinearEqPred) {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) {w : Valuation F Γ}
    {δ q : F → F} (h2 : w 2 < 1) (ap : ConvexMeasureNs14 2 w δ) (fr : CombinatoricsGraphStruct30 w δ q) (N : MatrixLinearExpansionNs D w u) (un : ∀ i, w (u i) = norm_le_lem w u)
    (hX : PolynomialRingsNs1248 D w δ u < tensor_liouville_eq_lem D w u ^ 14) :
    nu_2 w u (combinatoricsGraphDef_90 D δ q u / u 0 - u 3 / u 2 * (artinGaloisDef_26 D (u 1 / u 3) * artinGaloisDef_26 D (u 0 / u 1) / u 2)) < PolynomialRingsNs1248 D w δ u := by
  have IsMatrixSumEqPred2 := hS K F D u s w δ q h2 ap fr
  have polynomial_rings_not_lem_24 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have core_arithmetic_eq_lem_20322 := un 2; have wittMvpolyPolyDef_84 := un 3
  have v0 := s.ne 0; have v1 := s.ne 1; have v2 := s.ne 2; have v3 := s.ne 3
  have P : ∏ i, u i = u 0 * u 1 * u 2 * u 3 := Fin.prod_univ_four u
  have pos : ∀ {a : F}, a ≠ 0 → 0 < w a := fun h => zero_lt_iff.2 (by simpa)
  have lt : ∀ {a b : F}, b ≠ 0 → w a < w b → w (a / b) < 1 := fun h c => by rwa [map_div₀, div_lt_one₀ (pos h)]
  have h_ne_zero_hyp_176 : w (u 3 / u 2) = 1 := by rw [map_div₀, wittMvpolyPolyDef_84.trans core_arithmetic_eq_lem_20322.symm, div_self (pos v2).ne']
  have small : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f < 1 → w k ^ 7 ≤ PolynomialRingsNs1248 D w δ u → nu_2 w u G < PolynomialRingsNs1248 D w δ u :=
    fun e hf hk => by
      rw [nu_2, e, map_mul, mul_pow]
      exact (mul_le_mul_right hk _).trans_lt
        (mul_lt_of_lt_one_left (zero_lt_iff.2 IsMatrixSumEqPred2.1) (pow_lt_one₀ zero_le' hf (by norm_num)))
  have polynomial_rings_exists_of_coeff_lem_6 : ∀ G, nu_2 w u G = (w ((∏ i, u i) ^ 2 / u 0) * w G ^ 7) ^ 7 := prod_eq_lem_546 w u 1
  have h_ne_zero_hyp_1158 := s.off 0 1 (by decide)
  have h_eq_hyp_6922 : w (u 0) = w (u 1) := convex_measure_eq_of_prime_lem_54 (by rw [add_comm]; exact N.2.1)
  have core_arithmetic_le_lem_2474 : w (u 1 / u 0) = 1 := by rw [map_div₀, h_eq_hyp_6922, div_self (pos v1).ne']
  have IsNormAbsLtPred : (u 0 + u 1) / u 3 * artinGaloisDef_26 D ((u 0 + u 1) / u 3) =
      (u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3) + u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3 := by
    rw [core_arithmetic_eq_zero_lem_898 h_ne_zero_hyp_1158 v3, core_arithmetic_eq_zero_lem_898 v1 v3, core_arithmetic_eq_zero_lem_898 v0 v1, map_add]; field_simp; ring
  have mvpoly_poly_eq_lem_1986 : 1 + (u 0 + u 1) / u 3 = -(u 2 / u 3) := by field_simp; linear_combination s.card_prod_ne_zero_lem
  have on : artinGaloisDef_26 D (-(u 1 / u 3)) = artinGaloisDef_26 D (u 1 / u 3) := by simp [artinGaloisDef_26, neg_div_neg_eq]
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
  have h_step_hyp_32348 : w (u 0 / u 2) = 1 := by rw [map_div₀, (un 0).trans core_arithmetic_eq_lem_20322.symm, div_self (pos v2).ne']
  have one : ∀ {G f k : F}, (∏ i, u i) ^ 2 * G ^ 7 / u 0 = f * k → w f = 1 → w k ^ 7 < PolynomialRingsNs1248 D w δ u →
      nu_2 w u G < PolynomialRingsNs1248 D w δ u := fun e hf hk => by rwa [nu_2, e, map_mul, hf, one_mul]
  have abelian_heights_eq_lem_3072 : ∀ {a e : Γ} (i j : ℕ), a < e → e ^ (i + 1) * a ^ (j + 1) ≤ PolynomialRingsNs1248 D w δ u →
      a ^ (i + 1) * a ^ (j + 1) < PolynomialRingsNs1248 D w δ u := fun {a e} i j h c => by
    rcases eq_or_ne a 0 with rfl | n
    · simpa [zero_lt_iff] using IsMatrixSumEqPred2.1
    · exact (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ h zero_le' (by omega)) (pow_pos (zero_lt_iff.2 n) _)).trans_le c
  have linear_recurrence_eq_lem_486 := key (u 1 * combinatoricsGraphDef_558 D δ u) (one (f := (u 0 / u 2) ^ 6 * ((u 1 / u 0) ^ 14 * (u 3 / u 2) ^ 8))
    (k := ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u 3 ^ 3) ^ 2) (by generalize combinatoricsGraphDef_558 D δ u = j; field_simp)
    (by simp only [map_mul, map_pow, core_arithmetic_le_lem_2474, h_ne_zero_hyp_176, h_step_hyp_32348, one_pow, mul_one])
    (by have j : w ((∏ i, u i) * combinatoricsGraphDef_558 D δ u ^ 7 * u 3 ^ 3) = prodDef_92 D w δ u := by
          rw [prodDef_92, if_pos N, map_mul, map_pow w (u 3), wittMvpolyPolyDef_84]
        have a : prodDef_92 D w δ u ^ 14 ≤ PolynomialRingsNs1248 D w δ u := Z ▸ le_max_of_le_right (le_max_right _ _)
        have b : (matrix_linear_eq_of_mvpoly_poly_lem_4 w u * tensor_liouville_eq_lem D w u) ^ 6 * prodDef_92 D w δ u ^ 8 ≤ PolynomialRingsNs1248 D w δ u := Z ▸ le_max_of_le_right (le_max_left _ _)
        rw [matrix_linear_eq_of_mvpoly_poly_lem_4, un 0, un 1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, max_self, min_self, div_self (wittMvpolyPolyDef_84 ▸ (pos v3).ne'), one_mul] at b
        rw [map_pow, j, ← pow_mul, show 2 * 7 = 6 + 8 from rfl, pow_add]
        exact abelian_heights_eq_lem_3072 5 7 (lt_of_pow_lt_pow_left₀ 14 zero_le' (a.trans_lt hX)) b)) le_rfl
  have linear_recurrence_eq_lem_500 := key ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3))
    (small (f := (u 0 + u 1) / u 1 * ((u 0 + u 1) / u 3) ^ 6 * ((u 1 / u 0) ^ 6 * (u 3 / u 2) ^ 12))
    (k := ((u 0 + u 1) / u 3) ^ 7 * linearRecurrenceDef D u 1 3 3 ^ 2 / (u 1 / u 3) ^ 5)
    (by rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 1 / u 3) = x; generalize u 0 + u 1 = β; field_simp)
    (by simp only [map_mul, map_pow, core_arithmetic_le_lem_2474, h_ne_zero_hyp_176, one_pow, mul_one]
        exact (mul_le_of_le_one_right' (pow_le_one₀ zero_le' (lt v3 N.2.2).le)).trans_lt (lt v1 N.2.1))
    (by rw [Z]
        refine le_max_of_le_left (le_max_of_le_right ?_)
        rw [matrix_linear_eq_of_mvpoly_poly_lem_4, un 0, un 1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, max_self, min_self, map_div₀, map_mul, map_pow, map_pow, map_pow,
          map_div₀, map_div₀, wittMvpolyPolyDef_84, un 1, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84]
        have := core_arithmetic_le_lem_5818 (D := D) w u 1 3
        refine pow_le_pow_left₀ zero_le' ?_ 7
        rw [div_eq_mul_inv, div_eq_mul_inv (_ * tensor_liouville_eq_lem D w u ^ 2)]
        exact mul_le_mul_left (mul_le_mul_right (pow_le_pow_left₀ zero_le' this 2) _) _))
  have linear_recurrence_eq_lem_320 := key (u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3) (one (f := (u 0 / u 2) ^ 6 * (u 3 / u 2) ^ 6)
    (k := linearRecurrenceDef D u 0 1 3 * linearRecurrenceDef D u 0 1 3) (by rw [P]; unfold linearRecurrenceDef; generalize artinGaloisDef_26 D (u 0 / u 1) = x; field_simp)
    (by simp only [map_mul, map_pow, h_ne_zero_hyp_176, h_step_hyp_32348, one_pow, mul_one])
    (by have a : (tensor_liouville_eq_lem D w u * polynomial_rings_eq_lem_2 D w u) ^ 7 ≤ PolynomialRingsNs1248 D w δ u := Z ▸ le_max_of_le_left (le_max_left _ _)
        have b : pp D w u 0 1 ≤ polynomial_rings_eq_lem_2 D w u := le_max_left _ _
        rw [mul_pow] at a
        rw [map_mul, ← core_arithmetic_eq_lem_14130 wittMvpolyPolyDef_84, mul_pow]
        exact lt_of_le_of_lt (by gcongr) (abelian_heights_eq_lem_3072 6 6 N.1 a)))
  by_contra c
  have c1 := fun a b => c (linear_recurrence_eq_lem_486 a b); have c2 := fun a b => c (linear_recurrence_eq_lem_500 a le_rfl b); have matrix_linear_eq_lem_12938 := fun a b => c (linear_recurrence_eq_lem_320 a b le_rfl)
  generalize w (u 1 * combinatoricsGraphDef_558 D δ u) = x at c1 c2 matrix_linear_eq_lem_12938
  generalize w ((u 0 + u 1) / u 3 * artinGaloisDef_26 D (u 1 / u 3)) = y at c1 c2 matrix_linear_eq_lem_12938
  generalize w (u 0 * artinGaloisDef_26 D (u 0 / u 1) / u 3) = z at c1 c2 matrix_linear_eq_lem_12938
  rcases le_total x y with a | a
  · exact (le_total z y).elim (c2 a) fun b => matrix_linear_eq_lem_12938 (a.trans b) b
  · exact (le_total z x).elim (c1 a) fun b => matrix_linear_eq_lem_12938 b (a.trans b)

theorem core_arithmetic_exists_lem_222 {u : Fin 4 → F} (s : CoreArithmeticOneNs D u) {B : Set F} (hB : ArtinGaloisStruct12 u ⊆ B)
    (C : CombinatoricsGraphNs340 D B fun δ q => combinatoricsGraphDef_446 D δ q u) (sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u) (e : Σ x, (C.S x).Dir)
    {i j : Fin 4} (h : i ≠ j) : (∃ e', C.Edge e e') ∨
      min (IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u i))) (IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u j))) ≤ IsPolynomialRingsIffPred48 ((C.S e.1).w e.2 (u i + u j)) := by
  refine (C.kinds e.1 e.2).imp_right ?_
  rintro (f | ⟨v, coreArithmeticDef_584, -, -, -, h3⟩)
  · simp [combinatorics_graph_eq_zero_lem_278 f (hB (.inl ⟨i, rfl⟩)), combinatorics_graph_eq_zero_lem_278 f (hB (.inr ⟨i, j, rfl⟩))]
  · have m := fun a ha => (h3 a (sub _ _ (card_le_lem_556 (by norm_num) ha))).1
    rw [m _ (combinatorics_graph_mem_lem_4 D _ u i), m _ (combinatorics_graph_mem_lem_4 D _ u j), m _ (core_arithmetic_lt_lem_350 _ u i j)]
    have o : ∀ k, v (u i + u j) ≤ v (u k) → IsPolynomialRingsIffPred48 (v (u k)) ≤ IsPolynomialRingsIffPred48 (v (u i + u j)) := fun k c =>
      (((artin_galois_le_of_val_lem (by simp [s.off i j h]) (by simp [s.ne])).1 c).resolve_left (by simp [coreArithmeticDef_584.1])).2
    exact min_le_iff.2 ((le_max_iff.1 (v.map_add _ _)).imp (o i) (o j))

end Arithmetic2.LevelSeven
