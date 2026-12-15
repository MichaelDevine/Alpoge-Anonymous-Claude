import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphEq

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

theorem core_arithmetic_eq_lem_9144 : IsWittSubspaceEqPred1524 := by
  rintro ⟨hL, -, hO, hP, -, -, -, -, -, hE⟩ hM K F _ _ _ _ _ D u s - B hB C ⟨-, ty⟩ ⟨x0, h0⟩ k hk hd
  have := C.finite
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  have bs : ∀ x, ∃ t, ArtinGaloisNs758 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.prop_fld_2232 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hL.1.1 K F D u s _ _ t (combinatorics_graph_lt_lem_788 _).1 (C.S x).matrix_linear_eq_lem_1908 h.1
  choose q0 hq using hq
  have low := fun x => (matrix_linear_eq_lem_5254 hL hE s _ (bs x) (hq x) (C.frob x) (ty x) (C.derivDef_6 s hB x).some).1
  have out := C.MatrixLinearNs2798 (fun x => ¬ IsCombinatoricsGraphExistsPred20 D (C.S x).polynomial_rings_lt_lem_158 u) (fun e e' he h ⟨i, hi⟩ => by
    obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
    have z : IsCombinatoricsGraphExistsPred20 D ((C.S e.1).w e.2) u :=
      ⟨i, (combinatorics_graph_iff_lem_414 s.ne (fun g hg => (t g (sub _ _ hg)).2.2) _).2 (combinatorics_graph_lt_lem_500 s.ne _ e'.2 _ hi)⟩
    by_cases o : IsCombinatoricsGraphLtPred26 (C.S e.1).polynomial_rings_lt_lem_158 u
    · exact (hP K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1 _ z
    · exact ((hO K F D u s _ _ _ (bs _) (hq _) (C.frob _) (low _) h o).2 (ty _).1).1 _ z) h0
  obtain ⟨x, m, least⟩ := Set.exists_min_image {x | ConvexMeasureNs1152 u (C.S x)} C.height (Set.toFinite _) (C.core_arithmetic_exists_lem_1016 s hB)
  obtain ⟨n, ideal_zmod_eventually_lem, hn, mv⟩ := id m
  set S := C.S x
  have pos : ∀ (w : Valuation F Γ) {a : F}, a ≠ 0 → 0 < w a := fun w _ h => zero_lt_iff.2 (by simpa)
  have no : ¬ IsCombinatoricsGraphLtPred26 S.polynomial_rings_lt_lem_158 u := fun o => mv (-1) <| by
    rw [show u ideal_zmod_eventually_lem / u n - algebraMap K F (-1) = (u ideal_zmod_eventually_lem + u n) / u n by simp; field_simp [s.ne n], map_div₀,
      div_lt_one₀ (pos _ (s.ne n)), hn]
    exact o _ _
  have eq := ((hO K F D u s _ _ _ (bs x) (hq x) (C.frob x) (low x) (out x) no).2 (ty x).1).2 m
  obtain ⟨d0⟩ := C.derivDef_6 s hB x
  set b := u 0 + u 3
  have matrix_linear_eq_lem_4104 : b ≠ 0 := s.off 0 3 (by decide)
  have artin_galois_le_lem_2990 : ∀ i j, i ≠ j → S.polynomial_rings_lt_lem_158 (u i + u j) = S.polynomial_rings_lt_lem_158 b := fun i j h =>
    le_antisymm (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d0 (eq d0 i j 0 3 h (by decide)).le) (CoreArithmeticNs212.core_arithmetic_iff_lem_812 S d0 (eq d0 i j 0 3 h (by decide)).ge)
  have matrixDef_316 : ∀ i, S.polynomial_rings_lt_lem_158 (u i + u i) < S.polynomial_rings_lt_lem_158 (u n) := fun i => by
    rw [← two_mul, map_mul]
    exact (mul_lt_of_lt_one_left (pos _ (s.ne i)) (combinatorics_graph_lt_lem_788 S).1).trans_le (core_arithmetic_iff_lem_402.1 hn i)
  have nb : S.polynomial_rings_lt_lem_158 (u n) = S.polynomial_rings_lt_lem_158 b := by
    refine le_antisymm ?_ (S.polynomial_rings_lt_lem_158.map_add_le (core_arithmetic_iff_lem_402.1 hn 0) (core_arithmetic_iff_lem_402.1 hn 3))
    by_contra c
    refine no fun i j => hn ▸ ?_
    rcases eq_or_ne i j with rfl | h
    exacts [matrixDef_316 i, artin_galois_le_lem_2990 i j h ▸ not_le.1 c]
  have mvpoly_poly_val_lt_lem_4 : ∀ a, S.polynomial_rings_lt_lem_158 (a / b) < 1 ↔ S.polynomial_rings_lt_lem_158 a < S.polynomial_rings_lt_lem_158 b := fun a => by rw [map_div₀, div_lt_one₀ (pos _ matrix_linear_eq_lem_4104)]
  have witt_subspace_le_of_fin_place_ideal_lem_2 : ∀ i, S.polynomial_rings_lt_lem_158 (u i / b) ≤ 1 := fun i => by
    rw [map_div₀, div_le_one₀ (pos _ matrix_linear_eq_lem_4104), ← nb]; exact core_arithmetic_iff_lem_402.1 hn i
  have hc : ∀ i, ∃ c : K, S.polynomial_rings_lt_lem_158 ((u i + u 3) / b - algebraMap K F c) < 1 := fun i => by
    rcases eq_or_ne i 3 with rfl | h
    · exact ⟨0, by rw [map_zero, sub_zero, mvpoly_poly_val_lt_lem_4, ← nb]; exact matrixDef_316 3⟩
    · exact S.regular _ fun d => by rw [map_div₀, eq d i 3 0 3 h (by decide), div_self (pos _ matrix_linear_eq_lem_4104).ne']
  choose c hc using hc
  have hc' : ∀ i, S.polynomial_rings_lt_lem_158 (u 3 / b - algebraMap K F (c i) - -(u i / b)) < 1 := fun i => by
    convert hc i using 2; ring
  have core_arithmetic_le_lem_4224 : ∀ a : K, ¬ S.polynomial_rings_lt_lem_158 (u 3 / b - algebraMap K F a) < 1 := fun a ha => by
    have v : ∀ i, S.polynomial_rings_lt_lem_158 (u i / b - algebraMap K F (c i - a)) < 1 := fun i => by
      convert S.polynomial_rings_lt_lem_158.map_sub_lt (hc' i) ha using 2; rw [map_sub]; ring
    have un : S.polynomial_rings_lt_lem_158 (u n / b) = 1 := by rw [map_div₀, nb, div_self (pos _ matrix_linear_eq_lem_4104).ne']
    have cn : S.polynomial_rings_lt_lem_158 (algebraMap K F (c n - a)) = 1 := by
      rw [← un]; exact S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt (by rw [un, Valuation.map_sub_swap]; exact v n)
    have c0 : algebraMap K F (c n - a) ≠ 0 := fun z => by simp [z] at cn
    refine mv ((c ideal_zmod_eventually_lem - a) / (c n - a)) ?_
    have e : u ideal_zmod_eventually_lem / u n - algebraMap K F ((c ideal_zmod_eventually_lem - a) / (c n - a)) = ((u ideal_zmod_eventually_lem / b - algebraMap K F (c ideal_zmod_eventually_lem - a)) * (u n / b) -
        (u n / b - algebraMap K F (c n - a)) * (u ideal_zmod_eventually_lem / b)) / (u n / b * algebraMap K F (c n - a)) := by
      rw [map_div₀]; field_simp [s.ne n]; ring
    rw [e, map_div₀, map_mul, un, cn, mul_one, div_one]
    refine S.polynomial_rings_lt_lem_158.map_sub_lt ?_ ?_ <;> rw [map_mul] <;> exact (mul_le_of_le_one_right' (witt_subspace_le_of_fin_place_ideal_lem_2 _)).trans_lt (v _)
  have c1 : ∀ i, S.polynomial_rings_lt_lem_158 (algebraMap K F (c i)) ≤ 1 := fun i => by
    have := S.polynomial_rings_lt_lem_158.map_sub_le (S.polynomial_rings_lt_lem_158.map_add_le (witt_subspace_le_of_fin_place_ideal_lem_2 i) (witt_subspace_le_of_fin_place_ideal_lem_2 3)) (hc i).le
    rwa [← add_div, sub_sub_cancel] at this
  have key := hM K F D u s S (C.IsSumPrimeExistsPred2 x) (u 3 / b) 4 c k 1 (C.prop_fld_2232 x)
    (le_antisymm (witt_subspace_le_of_fin_place_ideal_lem_2 3) (by simpa using core_arithmetic_le_lem_4224 0)) core_arithmetic_le_lem_4224 hk.1 odd_one (fun i => ⟨c1 i, fun j h => ?_⟩) (by norm_num)
    (fun d hd' => ⟨fun _ => by simp, fun i hi => ?_⟩)
  · have := hk.2.1; norm_num at key this; linarith
  · have one : S.polynomial_rings_lt_lem_158 ((u i + u j) / b) = 1 := by rw [map_div₀, artin_galois_le_lem_2990 i j h, div_self (pos _ matrix_linear_eq_lem_4104).ne']
    rw [← one]
    refine S.polynomial_rings_lt_lem_158.map_eq_of_sub_lt ?_
    rw [one]
    convert S.polynomial_rings_lt_lem_158.map_sub_lt (S.polynomial_rings_lt_lem_158.map_sub_lt (hc j) (hc i)) ((mvpoly_poly_val_lt_lem_4 _).2 (nb ▸ matrixDef_316 j)) using 2
    simp; ring
  · have one : S.polynomial_rings_lt_lem_158 (u 3 / b - algebraMap K F (c i)) = 1 :=
      le_antisymm (S.polynomial_rings_lt_lem_158.map_sub_le (witt_subspace_le_of_fin_place_ideal_lem_2 3) (c1 i)) (not_lt.1 (core_arithmetic_le_lem_4224 _))
    have e1 : S.w d (u i / b) = S.w d (u 3 / b - algebraMap K F (c i)) := by
      rw [← Valuation.map_neg]
      exact (S.w d).map_eq_of_sub_lt (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 S d (by rw [one, Valuation.map_sub_swap]; exact hc' i))
    have matrix_linear_le_lem_2338 : S.w d (u i) < S.w d b := by
      rw [← div_lt_one₀ (pos _ matrix_linear_eq_lem_4104), ← map_div₀, combinatorics_graph_iff_lem_280 (pos _ (div_ne_zero (s.ne i) matrix_linear_eq_lem_4104)).ne' one_ne_zero, e1, S.size, one,
        norm_eventually_lem_12]
      exact .inr ⟨rfl, hi⟩
    have core_arithmetic_prop_lem_698 : ∀ j, j ≠ i → S.w d (u j) = S.w d b := fun j h => by
      rw [← eq d j i 0 3 h (by decide)] at matrix_linear_le_lem_2338 ⊢
      exact (S.w d).map_eq_of_sub_lt (by simpa using matrix_linear_le_lem_2338)
    obtain ⟨j, hj⟩ := exists_ne i
    rw [← e1, map_div₀, ← core_arithmetic_prop_lem_698 j hj, ← map_div₀]
    have m := fun δ a => artin_galois_mem_lem_70 (M := 200) (by norm_num) (card_le_lem_556 one_pos (combinatorics_graph_mem_lem_4 D δ u a))
    refine C.discr_finrank_dvd_lem (u i / u j) (fun δ q => sub δ q (combinatorics_graph_mem_lem_190 (by norm_num) (combinatorics_graph_mem_lem_4 D δ u i) (combinatorics_graph_mem_lem_4 D δ u j)
      (s.ne j))) _ (fun e => (C.S e.1).w e.2 (u j) = norm_le_lem ((C.S e.1).w e.2) u ∧ C.height e.1 ≤ C.height x)
      (fun e e' he lt p a => ?_) (fun e p => (C.kinds e.1 e.2).imp_right ?_) x d hd' ⟨core_arithmetic_iff_lem_402.2 fun a => ?_, le_rfl⟩
    · obtain ⟨-, -, l, -, t⟩ := C.edge e e' he
      exact ⟨core_arithmetic_eq_lem_16134 s.ne _ (fun mm => absurd (least _ mm) (not_le.2 (lt.trans_le p.2))) (core_arithmetic_iff_lem_402.2 fun r => CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ e'.2
        ((combinatorics_graph_iff_lem_222 (fun g hg => (t g (sub _ _ hg)).2.2) (m _ r) (m _ j)).1 (core_arithmetic_iff_lem_402.1 p.1 r))) a, lt.le.trans p.2⟩
    · rw [combinatorics_graph_eq_lem_4784 (s.ne i) (s.ne j)]
      rintro (h | h)
      · simp [combinatorics_graph_eq_zero_lem_278 h (hB (.inl ⟨i, rfl⟩)), combinatorics_graph_eq_zero_lem_278 h (hB (.inl ⟨j, rfl⟩))]
      · rw [p.1]; exact hd e.1 e.2 h i
    · rcases eq_or_ne a i with rfl | h
      exacts [(matrix_linear_le_lem_2338.trans_eq (core_arithmetic_prop_lem_698 j hj).symm).le, ((core_arithmetic_prop_lem_698 a h).trans (core_arithmetic_prop_lem_698 j hj).symm).le]

end Arithmetic2.LevelSeven
