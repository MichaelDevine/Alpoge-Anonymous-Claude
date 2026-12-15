import Proofs.CombinatoricsGraph.LevelSevenCombinatoricsGraphLtPart2

namespace Arithmetic2.LevelSeven
open Arithmetic2.CoreArithmeticNs2070 Classical

theorem combinatorics_graph_lt_lem_76 {a b c : Γ} (h : (c * a ^ 7) ^ 7 < (c * b ^ 7) ^ 7) : a < b := by
  by_contra hn
  exact absurd h (not_lt.2 (by have := not_lt.1 hn; gcongr))

theorem ArtinGaloisNs2728 : IsWittSubspaceEqPred1130 := by
  rintro ⟨⟨⟨hF, -⟩, hS, hC, hN, hA, -⟩, -, -, -, -, hL, h_supp_mem_hyp_54, IsTensorLiouvillePropPred10, h_eq_hyp_2426, hE⟩ K F _ _ _ _ _ D u s f B hB C
  have polynomial_rings_not_lem_24 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero (α := K)); simpa [map_ofNat] using this
  have s0 : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 < 1 := fun x => by simpa using (C.S x).small
  have s2 : ∀ x d, (C.S x).w d 2 < 1 := fun x d => by
    simpa using CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d (g := 2) (h := 1) (by simpa using s0 x)
  have bs : ∀ x, ∃ t, ArtinGaloisNs758 (C.S x) t := fun x => have ⟨t, h, _⟩ := C.prop_fld_2232 x; ⟨t, h⟩
  have hq : ∀ x, ∃ q, CombinatoricsGraphStruct30 (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 q := fun x =>
    have ⟨t, h⟩ := bs x; hF K F D u s _ _ t (s0 x) (C.S x).matrix_linear_eq_lem_1908 h.1
  choose q0 hq using hq
  have sub : ∀ δ q, sum_eq_lem_2612 D δ u ⊆ combinatoricsGraphDef_446 D δ q u := fun δ q => (hE K F D u s 1 1 δ q).2.1
  obtain ⟨d0⟩ := C.derivDef_6 s hB C.root
  have polynomial_rings_le_lem_1078 : ∀ x d, IsPolynomialRingsIffPred48 ((C.S x).w d 2) = 0 := fun x d => by simpa [map_ofNat] using (C.S x).const d 2
  obtain ⟨Z, CoreArithmeticNs3124, h_step_hyp_4154, IsConvexMeasureExistsPred82⟩ := C.max (fun e => (C.S e.1).w e.2 2) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun x d _ _ => ⟨fun d' => ⟨by simpa using polynomial_rings_not_lem_24, by simp only [(C.S x).size]⟩, fun _ => polynomial_rings_le_lem_1078 x⟩)
    (fun e e' he n => C.core_arithmetic_lt_lem_230 he (sub _ _ (card_le_lem_556 (by norm_num) (by simp [complex_analytic_eq_lem_98]))) n)
    (fun e => .inr (polynomial_rings_le_lem_1078 _ _).ge) (e0 := ⟨_, d0⟩) (by simpa using polynomial_rings_not_lem_24) trivial
  have abelianHeightsDef_526 := fun x d => (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1
  have rc := fun x => hC K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
  obtain ⟨X, MatrixLinearNs766, h_card_subset_hyp_2, hX⟩ := C.max (fun e => PolynomialRingsNs1248 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) u) (fun _ => True)
    (fun _ _ _ _ => trivial) (fun x d _ _ => ⟨fun d' => ⟨abelianHeightsDef_526 x d', (rc x d').trans (rc x d).symm⟩, fun h d' => by
      obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := hL K F D u s (C.S x) _ _ (bs x) (hq x) (C.frob x)
      exact le_antisymm (combinatorics_graph_eq_zero_of_supp_sum_lem g1 (fun i => (h i).trans (g2 i)) coreArithmeticDef_2204 d' ▸ g2 d') (h d')⟩)
    (fun e e' he n => by
      obtain ⟨a, -, l, -, h⟩ := C.edge e e' he
      obtain ⟨g, hg, g1, g2⟩ := (hE K F D u s _ _ _ (C.q e.1 e.2)).1 fun g hg => (h g (sub _ _ hg)).2.2
      rw [← a, g1, g2]; exact C.core_arithmetic_lt_lem_230 he (sub _ _ hg) (g1 ▸ n))
    (fun e => (C.kinds e.1 e.2).imp_right <| by
      rintro (⟨R, h1, h2⟩ | ⟨v, coreArithmeticDef_584, matrixDef_726, h1, h2, h3⟩)
      · exact (h_supp_mem_hyp_54 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).1
          ⟨R, h1, fun g hg => ⟨(h2 g hg).1, (h2 g hg).2.1, (h2 g hg).2.2.2⟩⟩
      · simpa using IsTensorLiouvillePropPred10 K F D u s _ _ v 0 1 7 coreArithmeticDef_584 (by norm_num) (by norm_num) (by simpa using h1)
          (fun g => (h2 g).1) (f v coreArithmeticDef_584 matrixDef_726) fun g hg => h3 g (sub _ _ hg))
    (e0 := ⟨_, d0⟩) (abelianHeightsDef_526 _ _) trivial
  have IsMatrixSumEqPred2 := fun x => hS K F D u s _ _ _ (s0 x) (C.S x).matrix_linear_eq_lem_1908 (hq x)
  have h_step_hyp_61424 : ∀ x, PolynomialRingsNs1248 D (C.S x).polynomial_rings_lt_lem_158 (C.S x).δ0 u = X := fun x => by
    obtain ⟨d⟩ := C.derivDef_6 s hB x
    obtain ⟨g, -, g1, -⟩ := (hE K F D u s (C.S x).polynomial_rings_lt_lem_158 _ (C.S x).δ0 (q0 x)).1 fun _ _ => Iff.rfl
    exact combinatorics_graph_iff_lem_46 (IsMatrixSumEqPred2 x).1 MatrixLinearNs766 ((rc x d).symm.trans (congrArg matrixLinearDef_900 (hX ⟨x, d⟩))) (by rw [g1, (C.S x).prop_fld_810, h_card_subset_hyp_2])
  have h_diff_hyp : ∀ x, (C.S x).polynomial_rings_lt_lem_158 2 = Z := fun x => by
    obtain ⟨d⟩ := C.derivDef_6 s hB x
    exact combinatorics_graph_iff_lem_46 (by simpa using polynomial_rings_not_lem_24) CoreArithmeticNs3124 (((C.S x).size d 2).symm.trans (congrArg matrixLinearDef_900 (IsConvexMeasureExistsPred82 ⟨x, d⟩)))
      (by rw [(C.S x).prop_fld_810, h_step_hyp_4154])
  set τ := Z ^ 49 * X with hτ
  have h_lt_hyp_930 : τ ≠ 0 := mul_ne_zero (pow_ne_zero _ CoreArithmeticNs3124) MatrixLinearNs766
  have h_step_hyp_46492 : IsPolynomialRingsIffPred48 τ = 0 := by rw [artin_galois_ne_zero_lem_252 (pow_ne_zero _ CoreArithmeticNs3124) MatrixLinearNs766, abs_ne_zero_lem_230 CoreArithmeticNs3124, h_step_hyp_4154, h_card_subset_hyp_2]; simp
  have h_lt_hyp_1762 : matrixLinearDef_900 τ < matrixLinearDef_900 X := by
    have := s0 C.root
    rw [h_diff_hyp, combinatorics_graph_iff_lem_280 CoreArithmeticNs3124 one_ne_zero, h_step_hyp_4154, norm_eventually_lem_12, matrix_linear_eq_zero_lem_146] at this
    rw [artin_galois_le_lem_1172 (pow_ne_zero _ CoreArithmeticNs3124) MatrixLinearNs766, card_eq_lem_550 CoreArithmeticNs3124]
    rcases this with h | h
    · push_cast; linarith
    · exact absurd h.2 (lt_irrefl _)
  let val := fun k (e : Σ x, (C.S x).Dir) => matrixDef_726 D ((C.S e.1).w e.2) ((C.S e.1).δ e.2) (C.q e.1 e.2) u k
  have form : ∀ k x d, ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧
      IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ σ) E ∧ val k ⟨x, d⟩ = nu_2 ((C.S x).w d) (u ∘ σ) E := by
    intro k x d
    obtain ⟨σ, E, h⟩ := (hN K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).1 k
    have h' : ∃ c : Equiv.Perm (Fin 4) × F, c.1 0 = k ∧
      IsCombinatoricsGraphLtPred2 D ((C.S x).w d) ((C.S x).δ d) (C.q x d) (u ∘ c.1) c.2 := ⟨(σ, E), h⟩
    exact ⟨_, _, h'.choose_spec.1, h'.choose_spec.2, dif_pos h'⟩
  have vle : ∀ k e, val k e ≤ X := fun k ⟨x, d⟩ => by
    obtain ⟨σ, E, -, h, e⟩ := form k x d
    rw [e, ← hX ⟨x, d⟩, ← (hS K F D u s _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2.1 σ]
    exact ((hN K F D _ (s.combinatoricsGraphDef_24 σ) _ _ _ (s2 x d) ((C.S x).ap d) (C.frob x d)).2 E h).1
  have v2 : ∀ k e e', C.Edge e e' → val k e ≠ 0 →
      val k e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ matrixLinearDef_900 (val k e') = matrixLinearDef_900 (val k e) - l * IsPolynomialRingsIffPred48 (val k e) := fun k e e' he n => by
    obtain ⟨a, a', l, -, h⟩ := C.edge e e' he
    rcases (hE K F D u s _ _ _ _).2.2 (fun g hg => (h g hg).2.2) k with z | ⟨g, hg, g1, g2⟩
    · exact absurd z.1 n
    · simp only [val] at n ⊢
      rw [← a, ← a', g1, g2]; exact C.core_arithmetic_lt_lem_230 he hg (g1 ▸ n)
  have v3 : ∀ k e, (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (val k e) := fun k e => (C.kinds e.1 e.2).imp_right <| by
    rintro (h | h)
    · exact (h_supp_mem_hyp_54 K F D u s _ _ _ (bs _) (hq _) (C.frob _) e.2 B hB).2 h k
    · rcases eq_or_ne (val k e) 0 with z | n
      · rw [z]; simp [IsPolynomialRingsIffPred48]
      · exact (h_eq_hyp_2426 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f e.2 k h n).1
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : ∀ k e, val k e ≠ 0 → matrixLinearDef_900 τ < matrixLinearDef_900 (val k e) → ∃ Y, Y ≠ 0 ∧ IsPolynomialRingsIffPred48 Y = 0 ∧ ∀ e, val k e = Y := by
    intro k e n c
    refine C.max (val k) (matrixLinearDef_900 τ < ·) (fun _ _ => lt_of_lt_of_le) (fun x d n c => ?_) (v2 k) (v3 k) n c
    obtain ⟨h_step_hyp_7516, PolynomialRingsNs1206, linear_recurrence_eq_lem_476, h0⟩ := (hN K F D u s _ _ _ (s0 x) (C.S x).matrix_linear_eq_lem_1908 (hq x)).1 k
    set a := (∏ i, u i) ^ 2 / u k
    have complex_analytic_eq_lem_432 : ∀ d, ∃ E, val k ⟨x, d⟩ = (C.S x).w d ((a * E ^ 7) ^ 7) ∧
        ((C.S x).polynomial_rings_lt_lem_158 a * (C.S x).polynomial_rings_lt_lem_158 (PolynomialRingsNs1206 - E) ^ 7) ^ 7 ≤ τ := fun d => by
      obtain ⟨σ, E, linear_recurrence_eq_lem_486, h, e⟩ := form k x d
      have := hA K F D _ (s.combinatoricsGraphDef_24 h_step_hyp_7516) _ _ _ (bs x) (hq x) (C.frob x) d (h_step_hyp_7516⁻¹ * σ) PolynomialRingsNs1206 E (by simp [linear_recurrence_eq_lem_486, ← linear_recurrence_eq_lem_476]) h0
        (by convert h using 1; ext; simp)
      rw [prod_eq_lem_546, linear_recurrence_eq_lem_476, (IsMatrixSumEqPred2 x).2.1, h_diff_hyp, h_step_hyp_61424] at this
      exact ⟨E, by rw [e, prod_eq_lem_546, linear_recurrence_eq_lem_486]; simp [a], this⟩
    obtain ⟨E, e, le⟩ := complex_analytic_eq_lem_432 d
    have lt : τ < ((C.S x).polynomial_rings_lt_lem_158 a * (C.S x).polynomial_rings_lt_lem_158 E ^ 7) ^ 7 := by
      rw [e] at n c
      rw [← map_pow, ← map_mul, ← map_pow, combinatorics_graph_iff_lem_280 h_lt_hyp_930 (by simpa using n)]
      exact .inl ((C.S x).size d _ ▸ c)
    rw [← (C.S x).polynomial_rings_lt_lem_158.map_eq_of_sub_lt (combinatorics_graph_lt_lem_76 (le.trans_lt lt))] at lt
    have all : ∀ d', val k ⟨x, d'⟩ = (C.S x).w d' ((a * PolynomialRingsNs1206 ^ 7) ^ 7) := fun d' => by
      obtain ⟨E', e', le'⟩ := complex_analytic_eq_lem_432 d'
      have := CoreArithmeticNs212.combinatorics_graph_lt_lem_84 (C.S x) d' (combinatorics_graph_lt_lem_76 (le'.trans_lt lt))
      rw [Valuation.map_sub_swap] at this
      rw [e']; simp only [map_pow, map_mul, ((C.S x).w d').map_eq_of_sub_lt this]
    simp only [all] at n ⊢
    exact ⟨fun d' => ⟨by simpa using n, by simp only [(C.S x).size]⟩,
      fun h => combinatorics_graph_eq_zero_of_supp_sum_lem ((C.S x).fin _) h ((C.S x).sum _).le⟩
  have low : ∀ k, (∀ e, val k e ≠ 0 → matrixLinearDef_900 (val k e) ≤ matrixLinearDef_900 τ) → ∀ e, val k e ≤ τ := fun k h e => by
    rcases eq_or_ne (val k e) 0 with z | n
    · rw [z]; exact zero_le'
    rw [artin_galois_le_of_val_lem n h_lt_hyp_930, h_step_hyp_46492]
    refine (h e n).lt_or_eq.imp_right fun c => ⟨c, (v3 k e).elim (fun ⟨e', he⟩ => ?_) id⟩
    obtain ⟨n', l, hl, el⟩ := v2 k e e' he n
    have := h e' n'
    have : (0 : ℝ) ≤ IsPolynomialRingsIffPred48 (val k e) := by nlinarith
    exact_mod_cast this
  refine ⟨⟨{k | ∀ e, val k e = X}, ⟨X, h_step_hyp_61424⟩, fun x => ⟨fun d => (congrArg IsPolynomialRingsIffPred48 (hX ⟨x, d⟩)).trans h_card_subset_hyp_2, fun k d =>
    ⟨fun h => (h ⟨x, d⟩).trans (h_step_hyp_61424 x).symm, fun h => ?_⟩⟩⟩, ?_⟩
  · rw [h_step_hyp_61424]
    by_cases c : ∀ e, val k e ≠ 0 → matrixLinearDef_900 (val k e) ≤ matrixLinearDef_900 τ
    · exact ⟨τ, h_step_hyp_46492, low k c ⟨x, d⟩, (combinatorics_graph_iff_lem_280 h_lt_hyp_930 MatrixLinearNs766).2 (.inl h_lt_hyp_1762)⟩
    · push_neg at c
      obtain ⟨e, n, c⟩ := c
      obtain ⟨Y, -, h_card_subset_hyp, hY⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k e n c
      exact ⟨Y, h_card_subset_hyp, (hY ⟨x, d⟩).le, lt_of_le_of_ne (hY e ▸ vle k e) fun z => h fun e => (hY e).trans z⟩
  · by_cases c : ∀ k e, val k e ≠ 0 → matrixLinearDef_900 (val k e) ≤ matrixLinearDef_900 τ
    · refine .inr fun x d k => ?_
      rw [show (C.S x).w d 2 = Z from IsConvexMeasureExistsPred82 ⟨x, d⟩, show PolynomialRingsNs1248 D ((C.S x).w d) ((C.S x).δ d) u = X from hX ⟨x, d⟩]
      exact low k (c k) ⟨x, d⟩
    · push_neg at c
      obtain ⟨k, e, n, c⟩ := c
      obtain ⟨Y, IsPolynomialRingsExistsPred146, h_card_subset_hyp, hY⟩ := matrix_linear_mem_of_mvpoly_poly_lem_134 k e n c
      exact .inl fun x d h => (h_eq_hyp_2426 K F D u s _ _ _ (bs _) (hq _) (C.frob _) f d k h
        (fun z => IsPolynomialRingsExistsPred146 ((hY ⟨x, d⟩).symm.trans z))).2 ((congrArg IsPolynomialRingsIffPred48 (hY ⟨x, d⟩)).trans h_card_subset_hyp)

end Arithmetic2.LevelSeven
