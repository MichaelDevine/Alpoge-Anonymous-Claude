import Proofs.CoreArithmetic.CoreArithmeticNs306Matrix8
import Proofs.ArtinGalois.ArtinGaloisNs774ArtinGaloisMem

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven Equiv

section
variable {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [CharZero F] [Algebra K F]
  {D : Derivation K F F} {u : Fin 4 → F} {S : CoreArithmeticNs212 2 K F D} {L Θ : Γ} {d : S.Dir} {q : F → F} {T : Set F}
  {v : Valuation F Γ}
local notation "ι" => algebraMap K F

theorem coreArithmeticDef_324 (hY : IsCoreArithmeticNeZeroPred38) (s : LevelSeven.CoreArithmeticOneNs D u) (hC : MatrixLinearNs232 K F) (hA : IsWittSubspaceExistsPred316 K u fun _ e => e = 0 ∨ 7 ≤ e)
    (hn : IsCoreArithmeticNeZeroPred28 u S L Θ) (E : IsCoreArithmeticExistsPred140 S q T d v) (hx : wittSubspaceDef_4 D (S.δ d) u ⊆ T) (ArtinGaloisNs3102 : ∀ i j, u i / u j ∈ T) :
    (∀ m c, (S.w d (complex_analytic_eq_lem_4 u m 0) = S.w d (complex_analytic_eq_lem_4 u m 1) → v ((matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u m) + ι c) ^ 7) ≤ 1) ∧
      (ArtinGaloisNs2926 (S.w d) (complex_analytic_eq_lem_4 u m) → v (artin_galois_exists_lem_268 D (complex_analytic_eq_lem_4 u m) (ι c)) ≤ 1) ∧ (S.w d (complex_analytic_eq_lem_4 u m 0) < S.w d (complex_analytic_eq_lem_4 u m 1) →
        v (PolynomialRingsNs8 D (complex_analytic_eq_lem_4 u m) (ι c)) ≤ 1 ∧ (v (PolynomialRingsNs8 D (complex_analytic_eq_lem_4 u m) (ι c)) = 1 → ∀ i, nat_deg_exists_lem v u i = 0 ∨ nat_deg_exists_lem v u i = 8) ∧
        (IsPolynomialRingsIffPred48 (S.w d (complex_analytic_eq_lem_4 u m 0 / complex_analytic_eq_lem_4 u m 1)) = 8 → lam D (complex_analytic_eq_lem_4 u m) ∈ T →
          v (MatrixLinearNs332 D (complex_analytic_eq_lem_4 u m) 1 - coreArithmeticDef_1504 D (complex_analytic_eq_lem_4 u m) (ι c) - MatrixLinearNs766 D (complex_analytic_eq_lem_4 u m)) < v (MatrixLinearNs766 D (complex_analytic_eq_lem_4 u m))))) ∧
    ((¬ ∃ m, S.w d (complex_analytic_eq_lem_4 u m 0) < S.w d (complex_analytic_eq_lem_4 u m 1)) → v (ConvexMeasureNs736 D u) ≤ 1 ∧ ∀ i, nat_deg_exists_lem v u i = 0) := by
  obtain ⟨core_arithmetic_eq_lem_15176, ⟨t, ht⟩, h3, h4, core_arithmetic_eq_lem_9302⟩ := E
  have hE : ∀ g ∈ v.valuationSubring, D g ∈ v.valuationSubring := fun g hg => by simpa using val_mem_lem_78 core_arithmetic_eq_lem_15176 h3 1 g hg
  have mvpolyPolyMvpolyDef_202 := hY K F D u s S L Θ hn hA d q ⟨v, core_arithmetic_eq_lem_15176, ⟨t, ht⟩, h3, h4, fun g hg => core_arithmetic_eq_lem_9302 g (hx hg)⟩
  have O := hn.2.2.2.2.2.2 d
  have z := core_arithmetic_le_lem_5684 s O.2.1
  have un : ∀ i j, IsPolynomialRingsIffPred48 (S.w d (u i / u j)) = 0 → v (u i / u j) = 1 := fun i j h =>
    core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 (div_ne_zero (s.ne i) (s.ne j)) ((core_arithmetic_eq_lem_9302 _ (ArtinGaloisNs3102 i j)).1.symm.trans h)
  have matrix_linear_exists_of_matrix_lem_28 : ∀ i j, S.w d (u i) = S.w d (u j) → v (u i / u j) = 1 := fun i j h =>
    un i j (by rw [matrix_lt_lem_42 (s.ne j) h, norm_eventually_lem_12])
  have matrix_linear_eventually_lem_124 : ∀ p, (∀ i, v (u i / u p) ≤ 1) → ∀ i, nat_deg_exists_lem v u i = IsPolynomialRingsIffPred48 (v (u i / u p)) := fun p h i => by
    rw [LevelSeven.nat_deg_exists_lem, ← core_arithmetic_iff_lem_402.2 fun j => (div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 (s.ne p)))).1 (map_div₀ v _ _ ▸ h j),
      combinatorics_graph_eq_lem_4784 (s.ne i) (s.ne p)]
  have combinatoricsGraphDef_452 : ∀ p, S.w d (u p) = norm_le_lem (S.w d) u → ∀ i, nat_deg_exists_lem v u i = IsPolynomialRingsIffPred48 (v (u i / u p)) := fun p h =>
    matrix_linear_eventually_lem_124 p fun i => (core_arithmetic_eq_lem_9302 _ (ArtinGaloisNs3102 i p)).2 (abs_ne_zero_lem_118 (h ▸ z.le i))
  refine ⟨fun m c => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩, fun h => ?_⟩
  · exact (pow_mem (add_mem (val_eq_zero_lem_14 hE (matrix_linear_exists_of_matrix_lem_28 _ _ h)) (val_mem_lem_46 core_arithmetic_eq_lem_15176 c)) 7 : _ ∈ v.valuationSubring)
  · obtain ⟨-, e2, matrix_linear_eq_lem_9940⟩ := (z.complex_analytic_eq_lem_4 m).small (h.1.trans_le ((z.complex_analytic_eq_lem_4 m).le 3))
    exact core_arithmetic_le_lem_168 core_arithmetic_eq_lem_15176 ht hE (core_arithmetic_ne_zero_lem_38 s m).1 (val_mem_lem_46 core_arithmetic_eq_lem_15176 c) (matrix_linear_exists_of_matrix_lem_28 _ _ (e2.trans matrix_linear_eq_lem_9940.symm)) fun i => by
      have := hA v core_arithmetic_eq_lem_15176 ⟨t, ht⟩ (primeDef_258 m i)
      rwa [combinatoricsGraphDef_452 _ matrix_linear_eq_lem_9940] at this
  · obtain ⟨-, e2, matrix_linear_eq_lem_9940⟩ := (z.complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem h
    obtain ⟨m1, -, log_sum_prod_exists_lem, -⟩ := core_arithmetic_mem_lem_962 s O h
    have n := (core_arithmetic_ne_zero_lem_38 s m).1
    have h1 : v (complex_analytic_eq_lem_4 u m 1 / complex_analytic_eq_lem_4 u m 3) = 1 := un _ _ (mvpolyPolyMvpolyDef_202 _ m1).1
    have h2 : v (complex_analytic_eq_lem_4 u m 2 / complex_analytic_eq_lem_4 u m 3) = 1 := matrix_linear_exists_of_matrix_lem_28 _ _ (e2.trans matrix_linear_eq_lem_9940.symm)
    have o : ∀ j, nat_deg_exists_lem v u (primeDef_258 m j) = IsPolynomialRingsIffPred48 (v (complex_analytic_eq_lem_4 u m j / complex_analytic_eq_lem_4 u m 3)) := fun j => combinatoricsGraphDef_452 _ matrix_linear_eq_lem_9940 _
    have artin_galois_eq_lem_252 : nat_deg_exists_lem v u (primeDef_258 m 0) = IsPolynomialRingsIffPred48 (v (complex_analytic_eq_lem_4 u m 0 / complex_analytic_eq_lem_4 u m 1)) := by
      rw [o, ← div_mul_div_cancel₀ (n 1), map_mul, h1, mul_one]
    obtain ⟨a1, a2, a3⟩ := core_arithmetic_exists_lem_1142 core_arithmetic_eq_lem_15176 ht hE n (val_mem_lem_46 core_arithmetic_eq_lem_15176 c) h1 h2 (artin_galois_eq_lem_252 ▸ hA v core_arithmetic_eq_lem_15176 ⟨t, ht⟩ (primeDef_258 m 0))
    refine ⟨a1, fun y i => ?_, fun y hl => a3 ((core_arithmetic_eq_lem_9302 _ (ArtinGaloisNs3102 _ _)).1.symm.trans y) ?_ ?_⟩
    · obtain ⟨j, rfl⟩ := core_arithmetic_exists_lem_136 m i
      fin_cases j
      · exact artin_galois_eq_lem_252.symm ▸ a2 y
      · exact .inl ((o 1).trans (by rw [h1, norm_eventually_lem_12]))
      · exact .inl ((o 2).trans (by rw [h2, norm_eventually_lem_12]))
      · exact .inl ((o 3).trans (by rw [div_self (n 3), map_one, norm_eventually_lem_12]))
    · exact core_arithmetic_iff_lem_882 core_arithmetic_eq_lem_15176 (fun e => hn.1 (by rw [← log_sum_prod_exists_lem, e, map_zero])) (by rw [← (core_arithmetic_eq_lem_9302 _ hl).1, log_sum_prod_exists_lem, hn.2.1])
    · exact ArtinGaloisNs780.ArtinGaloisNs774.InjValStruct2 hC core_arithmetic_eq_lem_15176 (fun e => by simp [e, combinatorics_graph_eq_zero_lem_506] at ht)
        (artin_galois_exists_lem_16 (E := D) (m := 1) core_arithmetic_eq_lem_15176 ht hE (fun e => by simp [e, combinatorics_graph_eq_zero_lem_506] at ht) ht).1 h1.le
  · obtain ⟨a, e0, e2⟩ := core_arithmetic_le_lem_4194 h
    have h1 : v (u 1 / u 3) = 1 := un _ _ (mvpolyPolyMvpolyDef_202 u (by simp [a])).1
    have h0 := matrix_linear_exists_of_matrix_lem_28 _ _ e0
    have h2 := matrix_linear_exists_of_matrix_lem_28 _ _ e2
    have al : ∀ i, v (u i / u 3) = 1 := fun i => by
      fin_cases i
      exacts [(by rw [← div_mul_div_cancel₀ (s.ne 1), map_mul, h0, h1, mul_one] : v (u 0 / u 3) = 1), h1, h2,
        matrix_linear_exists_of_matrix_lem_28 3 3 rfl]
    refine ⟨(matrixDef_8 hE (val_eq_zero_lem_14 hE h1) (val_eq_zero_lem_14 hE h0) (zero_mem _) (by simpa using val_ne_zero_lem_66 core_arithmetic_eq_lem_15176 7) ?_).1,
      fun i => by rw [matrix_linear_eventually_lem_124 3 fun j => (al j).le, al, norm_eventually_lem_12]⟩
    show v _ ≤ 1
    rw [wt, map_mul, map_div₀ v (_ ^ 2), map_pow, map_pow, h0, h1, h2]; simp
end

theorem _root_.Arithmetic2.CoreArithmeticNs862.core_arithmetic_eq_lem_16072 : IsCoreArithmeticEqPred1930 := by
  intro hY K F _ _ _ _ _ D u s hC hA k
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let κ := fun m => algebraMap K F (sumDef_8 k m)
  refine ⟨{2, ConvexMeasureNs736 D u} ∪ Set.range (fun p : Fin 4 × Fin 4 => u p.1 / u p.2) ∪ ⋃ m, {g | g ∈ IsMatrixLinearExistsPred212 D (complex_analytic_eq_lem_4 u m) (κ m)},
    ((Set.toFinite _).union (Set.finite_range _)).union (Set.finite_iUnion fun m => List.finite_toSet _), ?_⟩
  rintro B T C L Θ hB hT hN ⟨x0, d0, v0, PolynomialRingsNs1206, z0, linear_recurrence_eq_lem_476⟩
  have ArtinGaloisNs1886 : ∀ e, ConvexMeasureNs736 D u ∈ WittSubspaceNs282 C e := fun e => (hT _ _).2 (.inl (.inl (.inr rfl)))
  have ArtinGaloisNs3102 : ∀ e i j, u i / u j ∈ WittSubspaceNs282 C e := fun e i j => (hT _ _).2 (.inl (.inr ⟨(i, j), rfl⟩))
  have core_arithmetic_le_lem_1384 : ∀ e m (j : Fin 6), (IsMatrixLinearExistsPred212 D (complex_analytic_eq_lem_4 u m) (κ m)).get j ∈ WittSubspaceNs282 C e := fun e m j =>
    (hT _ _).2 (.inr (Set.mem_iUnion.2 ⟨m, List.get_mem _ _⟩))
  have h_eq_hyp_9048 : ∀ i, u i ∈ B := fun i => hB (.inl (.inl ⟨i, rfl⟩))
  have dir := C.derivDef_6 s fun g hg => hB (.inl hg)
  obtain ⟨h_eq_hyp_7516, h_eq_hyp_7246, h_ne_zero_hyp_1596, h_step_hyp_992, h_step_hyp_13206, -⟩ := (hN x0).1
  have MatrixLinearNs2470 := fun x => (hN x).1.2.2.2.2.2.1
  have IsMvpolyPolyIdealExistsPred44 := fun e : MatrixLinearRingNs4 C => (hN e.1).1.2.2.2.2.2.2 e.2
  have matrix_linear_mem_lem_1776 := fun x => core_arithmetic_le_lem_5684 s (MatrixLinearNs2470 x).2.1
  have matrix_linear_ne_zero_lem_38 := fun e => core_arithmetic_le_lem_5684 s (IsMvpolyPolyIdealExistsPred44 e).2.1
  have n := fun m => (core_arithmetic_ne_zero_lem_38 s m).1
  obtain ⟨τ, c0, c1⟩ : ∃ τ, (∀ x, (C.S x).polynomial_rings_lt_lem_158 2 = τ) ∧ ∀ e, W C e 2 = τ := by
    have a := val_eq_lem_290 C 2 (fun e => by rw [map_ofNat]; exact (hT _ _).2 (.inl (.inl (.inl rfl)))) x0
    have b := fun e : MatrixLinearRingNs4 C => core_arithmetic_lt_lem_44 (C.S e.1) e.2 2
    simp only [map_ofNat] at a b
    exact ⟨_, a, fun e => (b e).trans (a _)⟩
  have h_le_hyp_8912 : τ < 1 := c0 x0 ▸ (combinatorics_graph_lt_lem_788 (C.S x0)).1
  have h_lt_hyp_930 : τ ≠ 0 := c0 x0 ▸ (Valuation.ne_zero_iff _).2 two_ne_zero
  have h_step_hyp_46492 : IsPolynomialRingsIffPred48 τ = 0 := c0 x0 ▸ (C.S x0).prop_fld_810 2
  have IsPolynomialRingsExistsPred146 : ∀ a b c : ℕ, τ ^ a * Θ ^ b * L ^ c ≠ 0 := fun a b c => by simp [h_lt_hyp_930, h_ne_zero_hyp_1596, h_eq_hyp_7516]
  have polynomial_rings_le_lem_1078 : ∀ a b : ℕ, IsPolynomialRingsIffPred48 (τ ^ a * Θ ^ b) = 0 := fun a b => by
    rw [artin_galois_ne_zero_lem_252 (pow_ne_zero _ h_lt_hyp_930) (pow_ne_zero _ h_ne_zero_hyp_1596), abs_ne_zero_lem_230 h_lt_hyp_930, abs_ne_zero_lem_230 h_ne_zero_hyp_1596, h_step_hyp_46492, h_step_hyp_992]; simp
  have h_card_subset_hyp : ∀ a b c : ℕ, IsPolynomialRingsIffPred48 (τ ^ a * Θ ^ b * L ^ c) = 0 := fun a b c => by
    rw [artin_galois_ne_zero_lem_252 (by simp [h_lt_hyp_930, h_ne_zero_hyp_1596]) (pow_ne_zero _ h_eq_hyp_7516), abs_ne_zero_lem_230 h_eq_hyp_7516, polynomial_rings_le_lem_1078, h_eq_hyp_7246]; simp
  have cross : ∀ e e', C.Edge e e' → ∀ i j, W C e' (u i) < W C e' (u j) ↔ W C e (u i) < W C e (u j) :=
    fun e e' he i j => by rw [← not_le, ← not_le, core_arithmetic_iff_lem_620 C he (s.ne i) (ArtinGaloisNs3102 e j i)]
  have h_step_hyp_15498 : ∀ e e', C.Edge e e' → ∀ m, ArtinGaloisNs2926 (W C e') (complex_analytic_eq_lem_4 u m) ↔ ArtinGaloisNs2926 (W C e) (complex_analytic_eq_lem_4 u m) :=
    fun e e' he m => and_congr (cross e e' he _ _) (cross e e' he _ _)
  have en := fun (e : MatrixLinearRingNs4 C) v (E : IsCoreArithmeticExistsPred140 (C.S e.1) (C.q e.1 e.2) (WittSubspaceNs282 C e) e.2 v) =>
    coreArithmeticDef_324 hY s hC hA (hN e.1).1 E (hT _ _).1 (ArtinGaloisNs3102 e)
  have PolynomialRingsNs1822 : ∀ (e : MatrixLinearRingNs4 C) m g, g ∈ WittSubspaceNs282 C e → (∀ R : Subalgebra K F, (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u m) + κ m) ^ 7 ∈ R ∧
      artin_galois_exists_lem_268 D (complex_analytic_eq_lem_4 u m) (κ m) ∈ R ∧ ConvexMeasureNs736 D (complex_analytic_eq_lem_4 u m) ∈ R ∧ PolynomialRingsNs8 D (complex_analytic_eq_lem_4 u m) (κ m) ∈ R → g ∈ R) →
      (∀ v, IsCoreArithmeticExistsPred140 (C.S e.1) (C.q e.1 e.2) (WittSubspaceNs282 C e) e.2 v → v g ≤ 1) → (∃ e', C.Edge e e') ∨ 0 ≤ IsPolynomialRingsIffPred48 (W C e g) := by
    intro e m g hg hf he
    rcases C.kinds e.1 e.2 with h | ⟨R, r1, r2⟩ | ⟨v, E⟩
    · exact .inl h
    · exact .inr (r2 g (hf R (ncard_supp_eq_zero_of_lin_indep_lem (fun g h => (r2 g h).1) (fun i => r1 _ (h_eq_hyp_9048 _)) (R.algebraMap_mem _)))).2.2.2
    · exact .inr (((abs_iff_lem_166 E.1).1 (he v E)).trans_eq (E.2.2.2.2 g hg).1.symm)
  have matrix_linear_eq_lem_3254 : ∀ x d m, ArtinGaloisNs2926 ((C.S x).w d) (complex_analytic_eq_lem_4 u m) → (∀ d', ArtinGaloisNs2926 ((C.S x).w d') (complex_analytic_eq_lem_4 u m)) ∨
      ∀ i, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u := fun x d m h => by
    refine (Classical.em (ArtinGaloisNs2926 (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m))).imp (fun a d' => ⟨CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' a.1, CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' a.2⟩) fun a i => ?_
    obtain ⟨j, rfl⟩ := core_arithmetic_exists_lem_136 m i
    refine ((matrix_linear_mem_lem_1776 x).complex_analytic_eq_lem_4 m).all a (((matrix_linear_mem_lem_1776 x).complex_analytic_eq_lem_4 m).ex.elim (fun e => le_antisymm (((matrix_linear_mem_lem_1776 x).complex_analytic_eq_lem_4 m).le 3) ?_) id) j
    exact e ▸ CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d h.2.le
  have g1 : matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2 - (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 1) + κ 1) = artinGaloisDef_1432 D u := by
    show artinGaloisDef_26 D (u 2 / u 3) + κ 1 - (artinGaloisDef_26 D (u 1 / u 0) + κ 1) = _
    rw [artinGaloisDef_1432, core_arithmetic_ne_zero_lem_718 (s.ne 1) (s.ne 0), core_arithmetic_ne_zero_lem_718 (s.ne 0) (s.ne 1)]; ring
  have h_step_hyp_46184 : ∀ x, (∀ i, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u) →
      (C.S x).polynomial_rings_lt_lem_158 (1 * artinGaloisDef_1432 D u ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧ (C.S x).polynomial_rings_lt_lem_158 (1 * (-artinGaloisDef_1432 D u) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 :=
    fun x h => by
      rw [one_mul, one_mul, map_pow, map_pow, Valuation.map_neg, and_self, ← c0 x]
      refine (hN x).2 ?_
      rw [matrix_linear_eq_of_mvpoly_poly_lem_4, h, h, h, h, max_self, min_self, div_self (h 0 ▸ (Valuation.ne_zero_iff _).2 (s.ne 0))]
  have PolynomialRingsNs498 : W C ⟨x0, d0⟩ (u 0) < norm_le_lem (W C ⟨x0, d0⟩) u := ((matrix_linear_ne_zero_lem_38 ⟨x0, d0⟩).le 0).lt_of_ne fun e => z0.ne (core_arithmetic_iff_lem_402.2 fun j =>
    (div_le_one₀ (zero_lt_iff.2 (v0.ne_zero_iff.2 (s.ne 0)))).1 (map_div₀ v0 _ _ ▸
      (PolynomialRingsNs1206.2.2.2.2 _ (ArtinGaloisNs3102 ⟨x0, d0⟩ j 0)).2 (abs_ne_zero_lem_118 (((matrix_linear_ne_zero_lem_38 ⟨x0, d0⟩).le j).trans e.ge))))
  obtain ⟨A1, A2, MatrixLinearNs2338⟩ := (matrix_linear_ne_zero_lem_38 ⟨x0, d0⟩).small PolynomialRingsNs498
  have MatrixLinearNs224 : ¬ ArtinGaloisNs2926 (W C ⟨x0, d0⟩) (complex_analytic_eq_lem_4 u 2) := fun h => h.1.not_ge (A1.le.trans A2.ge)
  have I : ∀ e, W C e (if ArtinGaloisNs2926 (W C e) (complex_analytic_eq_lem_4 u 2) then (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 1) + κ 1) ^ 7 else (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2) ^ 7) ≤
      τ ^ 7 * Θ ^ 4 * L ^ 7 := by
    refine (core_arithmetic_eq_zero_lem_474 C _ (IsPolynomialRingsExistsPred146 _ _ _) (h_card_subset_hyp _ _ _) (fun e => .inr ?_) (fun e e' he => if_congr (h_step_hyp_15498 e e' he 2) rfl rfl)
      (fun x d d' h => ?_) fun e => ?_).resolve_right fun h => ?_
    · split_ifs
      exacts [core_arithmetic_le_lem_1384 e 1 2, core_arithmetic_le_lem_1384 e 2 2]
    · by_cases a : ArtinGaloisNs2926 (W C ⟨x, d⟩) (complex_analytic_eq_lem_4 u 2) <;> by_cases b : ArtinGaloisNs2926 (W C ⟨x, d'⟩) (complex_analytic_eq_lem_4 u 2) <;>
        simp only [a, b, if_true, if_false] at h ⊢
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
      · have := (h_step_hyp_46184 x ((matrix_linear_eq_lem_3254 x d 2 a).resolve_left fun y => b (y d'))).1
        rw [← g1] at this
        have := core_arithmetic_lt_lem_690 (C.S x).polynomial_rings_lt_lem_158 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · have := (h_step_hyp_46184 x ((matrix_linear_eq_lem_3254 x d' 2 b).resolve_left fun y => a (y d))).2
        rw [← g1, neg_sub] at this
        have := core_arithmetic_lt_lem_690 (C.S x).polynomial_rings_lt_lem_158 (this.trans_lt (by rwa [one_mul]))
        rwa [one_mul, one_mul] at this
      · rw [sub_self, map_zero]; exact zero_le'.trans_lt h
    · split_ifs with a
      · have := ((matrix_linear_ne_zero_lem_38 e).complex_analytic_eq_lem_4 2).small (a.1.trans_le ((matrix_linear_ne_zero_lem_38 e).le 1))
        exact PolynomialRingsNs1822 e 1 _ (core_arithmetic_le_lem_1384 e 1 2) (fun _ h => h.1) fun v E => ((en e v E).1 1 _).1 (this.2.2.trans this.2.1.symm)
      · refine PolynomialRingsNs1822 e 2 _ (core_arithmetic_le_lem_1384 e 2 2) (fun _ h => h.1) fun v E => ((en e v E).1 2 _).1 ?_
        have := (matrix_linear_ne_zero_lem_38 e).ex.elim (fun y => ((matrix_linear_ne_zero_lem_38 e).complex_analytic_eq_lem_4 2).all a y 1) id
        exact ((matrix_linear_ne_zero_lem_38 e).t2.2 this).trans this.symm
    · obtain ⟨h1, h2⟩ := h ⟨x0, d0⟩
      simp only [if_neg MatrixLinearNs224] at h1 h2
      have sumDef_200 : (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2) ^ 7 ≠ 0 := fun e => by rw [e, map_zero] at h1; exact not_lt_zero' h1
      have core_arithmetic_le_lem_1694 := core_arithmetic_iff_lem_882 PolynomialRingsNs1206.1 sumDef_200 ((PolynomialRingsNs1206.2.2.2.2 _ (core_arithmetic_le_lem_1384 ⟨x0, d0⟩ 2 2)).1.symm.trans h2)
      have y2 := core_arithmetic_iff_lem_882 PolynomialRingsNs1206.1 (div_ne_zero (s.ne 2) (s.ne 3)) ((PolynomialRingsNs1206.2.2.2.2 _ (ArtinGaloisNs3102 ⟨x0, d0⟩ 2 3)).1.symm.trans
        (by rw [matrix_lt_lem_42 (s.ne 3) (A2.trans MatrixLinearNs2338.symm), norm_eventually_lem_12]))
      rw [map_div₀, div_eq_one_iff_eq (v0.ne_zero_iff.2 (s.ne 3))] at y2
      have h_val_hyp_172 := linear_recurrence_eq_lem_476 y2
      rw [sub_eq_add_neg, ← map_neg] at h_val_hyp_172
      rw [map_pow] at core_arithmetic_le_lem_1694
      exact (pow_lt_one₀ zero_le' h_val_hyp_172 (by norm_num)).ne core_arithmetic_le_lem_1694
  have U : ∀ x, (∀ i, (C.S x).polynomial_rings_lt_lem_158 (u i) = norm_le_lem (C.S x).polynomial_rings_lt_lem_158 u) → ∀ m,
      (C.S x).polynomial_rings_lt_lem_158 (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u m) + κ m) ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun x h => by
    obtain ⟨d⟩ := dir x
    have a := matrix_linear_mem_lem_1976 (C.S x) d (h_card_subset_hyp _ _ _) (I ⟨x, d⟩)
    have b : (C.S x).polynomial_rings_lt_lem_158 (1 * (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 1) + κ 1) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 ∧
        (C.S x).polynomial_rings_lt_lem_158 (1 * (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2) ^ 7) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := by
      split_ifs at a <;> rw [← one_mul (_ ^ 7 : F)] at a
      · exact ⟨a, by rw [sub_eq_iff_eq_add.1 g1]; exact (core_arithmetic_ne_zero_lem_610 _ _ _ _ 7).trans (max_le (h_step_hyp_46184 x h).1 a)⟩
      · refine ⟨?_, a⟩
        rw [show matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 1) + κ 1 = -artinGaloisDef_1432 D u + (matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2) by rw [← g1]; ring]
        exact (core_arithmetic_ne_zero_lem_610 _ _ _ _ 7).trans (max_le (h_step_hyp_46184 x h).2 a)
    rw [one_mul, one_mul, map_pow, map_pow] at b
    have r : ∀ i j, artinGaloisDef_26 D (u i / u j) + algebraMap K F k = -(artinGaloisDef_26 D (u j / u i) + algebraMap K F (-k)) := fun i j => by
      rw [core_arithmetic_ne_zero_lem_718 (s.ne i) (s.ne j), core_arithmetic_ne_zero_lem_718 (s.ne j) (s.ne i), map_neg]; ring
    intro m
    fin_cases m
    exacts [(congrArg (· ^ 7) ((congrArg _ (r 0 1)).trans (Valuation.map_neg _ _))).trans_le b.1, b.1, b.2,
      (congrArg (· ^ 7) ((congrArg _ (r 3 2)).trans (Valuation.map_neg _ _))).trans_le b.2]
  have II : ∀ m e, ArtinGaloisNs2926 (W C e) (complex_analytic_eq_lem_4 u m) → W C e (artin_galois_exists_lem_268 D (complex_analytic_eq_lem_4 u m) (κ m)) ≤ τ ^ 7 * Θ ^ 4 * L ^ 7 := fun m => by
    rcases core_arithmetic_eq_zero_lem_474 C (fun e => if ArtinGaloisNs2926 (W C e) (complex_analytic_eq_lem_4 u m) then artin_galois_exists_lem_268 D (complex_analytic_eq_lem_4 u m) (κ m) else 0) (IsPolynomialRingsExistsPred146 7 4 7) (h_card_subset_hyp _ _ _)
      (fun e => by split_ifs; exacts [.inr (core_arithmetic_le_lem_1384 e m 3), .inl rfl]) (fun e e' he => if_congr (h_step_hyp_15498 e e' he m) rfl rfl)
      (fun x d d' h => by
        have a : ArtinGaloisNs2926 ((C.S x).w d) (complex_analytic_eq_lem_4 u m) := by_contra fun a => by
          rw [if_neg a, map_zero] at h; exact not_lt_zero' h
        rw [if_pos a] at h ⊢
        rcases matrix_linear_eq_lem_3254 x d m a with y | y
        · rw [if_pos (y d'), sub_self, map_zero]; exact zero_le'.trans_lt h
        · have e : ∀ i, (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m i / complex_analytic_eq_lem_4 u m 3) = 1 := fun i => matrix_lt_lem_42 (n m 3) ((y _).trans (y _).symm)
          rw [artin_galois_exists_lem_268, map_mul, map_div₀ _ (_ * _), map_mul, map_pow, e, e, e, mul_one, div_one, one_mul] at h
          exact absurd h (U x y m).not_gt)
      (fun e => by
        split_ifs with a
        · exact PolynomialRingsNs1822 e m _ (core_arithmetic_le_lem_1384 e m 3) (fun _ h => h.2.1) fun v E => ((en e v E).1 m _).2.1 a
        · exact .inr (by rw [map_zero, combinatorics_graph_eq_zero_lem_506])) with h | h
    · exact fun e a => by simpa only [if_pos a] using h e
    have a : ∀ x d, (C.S x).w d (complex_analytic_eq_lem_4 u m 2) = norm_le_lem ((C.S x).w d) u ∧ (C.S x).w d (complex_analytic_eq_lem_4 u m 3) = norm_le_lem ((C.S x).w d) u :=
      fun x d => (((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m).small (LT.lt.trans_le (by_contra fun a => by
        have := (h ⟨x, d⟩).1
        rw [if_neg fun y : ArtinGaloisNs2926 _ _ => a y.1, map_zero] at this
        exact not_lt_zero' this) (((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m).le 3))).2
    obtain ⟨i, j, hm⟩ := s.core_arithmetic_exists_lem_1016
    obtain ⟨i, rfl⟩ := core_arithmetic_exists_lem_136 m i
    obtain ⟨j, rfl⟩ := core_arithmetic_exists_lem_136 m j
    rcases matrix_linear_eq_lem_120 (n m) ⟨i, j, hm⟩ with y | y | y <;> obtain ⟨x, d, y⟩ := C.full _ (h_eq_hyp_9048 _) _ (h_eq_hyp_9048 _) y
    exacts [absurd y (((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).le _).trans (a x d).1.ge).not_gt,
      absurd y (((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt, absurd y (((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).le _).trans (a x d).2.ge).not_gt]
  have h_eq_hyp_4270 : ∀ m e, W C e (κ m) ≤ L := by
    have convexMeasureDef_642 : ∀ {g}, W C ⟨x0, d0⟩ g = L → g ≠ 0 := fun h e => h_eq_hyp_7516 (by rw [← h, e, map_zero])
    have t1 := (c1 ⟨x0, d0⟩).trans_lt h_le_hyp_8912
    have a : W C ⟨x0, d0⟩ (artinGaloisDef_26 D (u 2 / u 3)) ≤ L := by
      by_cases y : W C ⟨x0, d0⟩ (u 1) < W C ⟨x0, d0⟩ (u 0)
      · obtain ⟨-, -, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := core_arithmetic_mem_lem_962 s (IsMvpolyPolyIdealExistsPred44 ⟨x0, d0⟩) (m := 1) y
        exact (matrix_linear_le_lem_2158 (n 1) (core_arithmetic_ne_zero_lem_38 s 1).2.1 t1 ((matrix_linear_ne_zero_lem_38 ⟨x0, d0⟩).complex_analytic_eq_lem_4 1) y.le MatrixLinearNs2338 (convexMeasureDef_642 log_sum_prod_exists_lem) h_step_hyp_13206.le abelian_heights_eq_lem_2914).trans_eq log_sum_prod_exists_lem
      · obtain ⟨log_sum_prod_exists_lem, -, abelian_heights_eq_lem_2914, -⟩ := IsMvpolyPolyIdealExistsPred44 ⟨x0, d0⟩
        rw [show core_arithmetic_eq_lem_22340 ((C.S x0).w d0) u = u by
          unfold core_arithmetic_eq_lem_22340; rw [if_neg y, if_neg (A2.trans MatrixLinearNs2338.symm).not_gt]; rfl] at log_sum_prod_exists_lem abelian_heights_eq_lem_2914
        exact (matrix_linear_le_lem_2158 s.ne (core_arithmetic_ne_zero_lem_38 s 0).2.1 t1 (matrix_linear_ne_zero_lem_38 ⟨x0, d0⟩) (not_lt.1 y) MatrixLinearNs2338 (convexMeasureDef_642 log_sum_prod_exists_lem) h_step_hyp_13206.le abelian_heights_eq_lem_2914).trans_eq log_sum_prod_exists_lem
    have b := I ⟨x0, d0⟩
    rw [if_neg MatrixLinearNs224, map_pow] at b
    have c := (W C ⟨x0, d0⟩).map_sub_le (core_arithmetic_ne_zero_lem_168 (b.trans (drop (mul_comm _ _) (mul_le_one'
      (pow_le_one₀ zero_le' h_le_hyp_8912.le) (pow_le_one₀ zero_le' h_step_hyp_13206.le))))) a
    rw [show matrix_linear_le_lem_2040 D (complex_analytic_eq_lem_4 u 2) + κ 2 - artinGaloisDef_26 D (u 2 / u 3) = κ 2 from add_sub_cancel_left _ _] at c
    intro m e
    have f : W C e (κ 2) ≤ L := ((core_arithmetic_lt_lem_44 _ e.2 _).trans ((val_eq_lem_290 C _ (fun e => core_arithmetic_le_lem_1384 e 2 0) x0 e.1).trans
      (core_arithmetic_lt_lem_44 _ d0 _).symm)).trans_le c
    have f' : W C e (algebraMap K F k) ≤ L := by rw [← Valuation.map_neg, ← map_neg]; exact f
    fin_cases m
    exacts [f', f, f, f']
  obtain ⟨f, f1, f2⟩ : ∃ f : MatrixLinearRingNs4 C → F, (∀ e m, W C e (complex_analytic_eq_lem_4 u m 0) < W C e (complex_analytic_eq_lem_4 u m 1) → f e = PolynomialRingsNs8 D (complex_analytic_eq_lem_4 u m) (κ m)) ∧
      ∀ e, (¬ ∃ m, W C e (complex_analytic_eq_lem_4 u m 0) < W C e (complex_analytic_eq_lem_4 u m 1)) → f e = ConvexMeasureNs736 D u :=
    ⟨fun e => if h : ∃ m, W C e (complex_analytic_eq_lem_4 u m 0) < W C e (complex_analytic_eq_lem_4 u m 1) then PolynomialRingsNs8 D (complex_analytic_eq_lem_4 u h.choose) (κ h.choose) else ConvexMeasureNs736 D u,
      fun e m h => by
        have y : ∃ m, W C e (complex_analytic_eq_lem_4 u m 0) < W C e (complex_analytic_eq_lem_4 u m 1) := ⟨m, h⟩
        simp only [dif_pos y, (matrix_linear_ne_zero_lem_38 e).matrix_linear_eq_of_mvpoly_poly_lem_8 y.choose_spec h], fun e h => dif_neg h⟩
  have mid : ∀ x d, (¬ ∃ m, (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 0) < (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 1)) → ∃ a y r, f ⟨x, d⟩ = a * y ^ 4 ∧
      ConvexMeasureNs736 D u = a * (y + r) ^ 4 ∧ (C.S x).polynomial_rings_lt_lem_158 (a * r ^ 4) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := fun x d h => by
    by_cases y : ∃ m, (C.S x).w d (complex_analytic_eq_lem_4 u m 0) < (C.S x).w d (complex_analytic_eq_lem_4 u m 1)
    swap
    · exact ⟨_, _, 0, f2 ⟨x, d⟩ y, by rw [add_zero]; rfl, by simp⟩
    obtain ⟨m, y⟩ := y
    obtain ⟨e1, e2, matrix_linear_eq_lem_9940⟩ := ((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem y
    obtain ⟨-, -, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := core_arithmetic_mem_lem_962 s (IsMvpolyPolyIdealExistsPred44 ⟨x, d⟩) y
    refine ⟨_, _, coreArithmeticDef_1504 D (complex_analytic_eq_lem_4 u m) (κ m), f1 ⟨x, d⟩ m y, by rw [sub_add_cancel]; exact (core_arithmetic_ne_zero_lem_38 s m).2.2.symm, ?_⟩
    rw [← c0 x]
    exact convex_measure_le_lem_3740 (n m) (combinatorics_graph_lt_lem_788 _).1 ((CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d y.le).eq_of_not_lt fun a => h ⟨m, a⟩)
      (le_antisymm (CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d (e2.trans matrix_linear_eq_lem_9940.symm).le) (CoreArithmeticNs212.core_arithmetic_iff_lem_812 _ d (e2.trans matrix_linear_eq_lem_9940.symm).ge)) h_ne_zero_hyp_1596 h_step_hyp_13206.le
      (artin_galois_iff_lem_36 _ d h_step_hyp_992 (abelian_heights_eq_lem_2914 (matrix_linear_eq_lem_9940.trans ((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m).sum_le_lem_288.symm)).1) (matrix_linear_mem_lem_1976 _ d h_eq_hyp_7246 log_sum_prod_exists_lem.le)
      (by rw [c0 x]; exact matrix_linear_mem_lem_1976 _ d (h_card_subset_hyp _ _ _) (II m ⟨x, d⟩ ⟨(y.trans e1).trans_eq matrix_linear_eq_lem_9940.symm, e1.trans_eq matrix_linear_eq_lem_9940.symm⟩))
  have artinGaloisDef_540 : ∀ e, f e ∈ WittSubspaceNs282 C e := fun e => (Classical.em _).elim (fun ⟨m, y⟩ => f1 e m y ▸ core_arithmetic_le_lem_1384 e m 4) fun y => f2 e y ▸ ArtinGaloisNs1886 e
  refine (core_arithmetic_eq_zero_lem_474 C f (IsPolynomialRingsExistsPred146 12 2 12) (h_card_subset_hyp _ _ _) (fun e => .inr (artinGaloisDef_540 e)) (fun e e' he => ?_) (fun x d d' h => ?_)
    fun e => ?_).symm.imp (fun h x d v E => ?_) fun h x => ?_
  · exact (Classical.em _).elim (fun ⟨m, y⟩ => (f1 e' m ((cross e e' he _ _).2 y)).trans (f1 e m y).symm) fun y =>
      (f2 e' fun ⟨m, a⟩ => y ⟨m, (cross e e' he _ _).1 a⟩).trans (f2 e y).symm
  · by_cases y : ∃ m, (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 0) < (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 ⟨x, d'⟩ m (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d' y), ← f1 ⟨x, d⟩ m (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d y), sub_self, map_zero]
      exact zero_le'.trans_lt h
    obtain ⟨a, z, r, e1, e2, matrix_linear_eq_lem_9940⟩ := mid x d y
    obtain ⟨a', z', r', matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972⟩ := mid x d' y
    have mvpoly_poly_eq_lem_1986 := core_arithmetic_lt_lem_690 (C.S x).polynomial_rings_lt_lem_158 (a := a) (x := z) (y := z + r) (n := 4)
      (by rw [add_sub_cancel_left, ← e1]; exact matrix_linear_eq_lem_9940.trans_lt h)
    rw [← e1, ← e2] at mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_4406 := Valuation.map_eq_of_sub_lt _ mvpoly_poly_eq_lem_1986
    have polynomial_rings_eq_lem_3516 := core_arithmetic_lt_lem_690 (C.S x).polynomial_rings_lt_lem_158 (a := a') (x := z' + r') (y := z') (n := 4)
      (by rw [sub_add_cancel_left, Even.neg_pow (by decide), ← matrix_linear_eq_lem_8308, polynomial_rings_eq_lem_4406]; exact core_arithmetic_eq_lem_18972.trans_lt h)
    rw [← matrix_linear_eq_lem_662, ← matrix_linear_eq_lem_8308, polynomial_rings_eq_lem_4406] at polynomial_rings_eq_lem_3516
    rw [← sub_add_sub_cancel _ (ConvexMeasureNs736 D u)]
    exact Valuation.map_add_lt _ polynomial_rings_eq_lem_3516 mvpoly_poly_eq_lem_1986
  · by_cases y : ∃ m, W C e (complex_analytic_eq_lem_4 u m 0) < W C e (complex_analytic_eq_lem_4 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [f1 e m y]
      exact PolynomialRingsNs1822 e m _ (core_arithmetic_le_lem_1384 e m 4) (fun _ h => h.2.2.2) fun v E => (((en e v E).1 m _).2.2 y).1
    · rw [f2 e y]
      exact PolynomialRingsNs1822 e 0 _ (ArtinGaloisNs1886 e) (fun _ h => (core_arithmetic_ne_zero_lem_38 s 0).2.2 ▸ h.2.2.1) fun v E => ((en e v E).2 y).1
  · by_cases y : ∃ m, (C.S x).w d (complex_analytic_eq_lem_4 u m 0) < (C.S x).w d (complex_analytic_eq_lem_4 u m 1)
    · obtain ⟨m, y⟩ := y
      refine (((en ⟨x, d⟩ v E).1 m _).2.2 y).2.1 (f1 ⟨x, d⟩ m y ▸ core_arithmetic_iff_lem_882 E.1 (fun e => ?_)
        ((E.2.2.2.2 _ (artinGaloisDef_540 ⟨x, d⟩)).1.symm.trans (h ⟨x, d⟩).2))
      have := (h ⟨x, d⟩).1
      rw [e, map_zero] at this
      exact not_lt_zero' this
    · exact fun i => .inl (((en ⟨x, d⟩ v E).2 y).2 i)
  have st : ∀ d m, (C.S x).w d (complex_analytic_eq_lem_4 u m 0) < (C.S x).w d (complex_analytic_eq_lem_4 u m 1) → polynomialRingsDef_754 D ((C.S x).w d) (complex_analytic_eq_lem_4 u m) ≤ τ ^ 4 * Θ ^ 2 :=
    fun d m y => by
      obtain ⟨-, -, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := core_arithmetic_mem_lem_962 s (IsMvpolyPolyIdealExistsPred44 ⟨x, d⟩) y
      rw [← c1 ⟨x, d⟩]
      exact core_arithmetic_le_lem_3052 (n m) ((combinatorics_graph_lt_lem_788 _).2 d) ((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m) y h_eq_hyp_7516 log_sum_prod_exists_lem h_step_hyp_13206.le abelian_heights_eq_lem_2914 (h_eq_hyp_4270 m ⟨x, d⟩)
        (by rw [c1 ⟨x, d⟩, ← f1 ⟨x, d⟩ m y]; exact h ⟨x, d⟩)
  have convexMeasureDef_126 : ∀ w δ, One D w δ u L Θ → (¬ ∃ m, w (complex_analytic_eq_lem_4 u m 0) < w (complex_analytic_eq_lem_4 u m 1)) → w (ConvexMeasureNs736 D u) ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 →
      submoduleDef_176 D w u ≤ τ ^ 4 * Θ ^ 2 := fun w δ o y b => by
    obtain ⟨a, e0, e2⟩ := core_arithmetic_le_lem_4194 y
    have l := o.1
    rw [a] at l
    have e := core_arithmetic_lt_lem_706 (w := w) s.ne fun e => h_eq_hyp_7516 (by rw [← l, e, map_zero])
    rw [if_neg e0.not_lt, l] at e
    rw [submoduleDef_176, if_pos e2, a]
    exact (witt_subspace_prop_lem_2 (pow_ne_zero 12 h_eq_hyp_7516) (e.trans_le b)).trans
      (mul_le_mul' (pow_le_pow_of_le_one zero_le' h_le_hyp_8912.le (by norm_num)) le_rfl)
  refine ⟨⟨?_, fun d => ?_⟩, fun d => (C.kinds x d).imp_right fun det_le_lem_16 b hb core_arithmetic_le_lem_4550 => ?_⟩
  · obtain ⟨d⟩ := dir x
    rw [c0 x]
    by_cases y : ∃ m, (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 0) < (C.S x).polynomial_rings_lt_lem_158 (complex_analytic_eq_lem_4 u m 1)
    · obtain ⟨m, y⟩ := y
      have a := st d m (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d y)
      rw [polynomialRingsDef_754, if_pos (CoreArithmeticNs212.combinatorics_graph_lt_lem_84 _ d y)] at a
      rw [(core_arithmetic_mem_lem_962 s (MatrixLinearNs2470 x) y).2.1, polynomialRingsDef_754, if_pos y]
      exact matrix_linear_mem_lem_1976 _ d (polynomial_rings_le_lem_1078 _ _) a
    · obtain ⟨a, z, r, e1, e2, matrix_linear_eq_lem_9940⟩ := mid x d y
      exact convexMeasureDef_126 _ _ (MatrixLinearNs2470 x) y (e2 ▸ (core_arithmetic_ne_zero_lem_610 _ _ _ _ 4).trans (max_le (e1 ▸ matrix_linear_mem_lem_1976 _ d (h_card_subset_hyp _ _ _) (h ⟨x, d⟩)) matrix_linear_eq_lem_9940))
  · rw [c0 x]
    by_cases y : ∃ m, (C.S x).w d (complex_analytic_eq_lem_4 u m 0) < (C.S x).w d (complex_analytic_eq_lem_4 u m 1)
    · obtain ⟨m, y⟩ := y
      rw [(core_arithmetic_mem_lem_962 s (IsMvpolyPolyIdealExistsPred44 ⟨x, d⟩) y).2.1]
      exact st d m y
    · exact convexMeasureDef_126 _ _ (IsMvpolyPolyIdealExistsPred44 ⟨x, d⟩) y (f2 ⟨x, d⟩ y ▸ h ⟨x, d⟩)
  obtain ⟨m, y, rfl⟩ := (matrix_linear_ne_zero_lem_38 ⟨x, d⟩).abs_le_of_sum_lem hb fun e => by
    by_cases matrix_linear_eq_lem_4104 : b 1 = 0
    · simp [matrix_linear_eq_lem_4104, combinatorics_graph_eq_zero_lem_506] at core_arithmetic_le_lem_4550
    · rw [matrix_lt_lem_42 matrix_linear_eq_lem_4104 e, norm_eventually_lem_12] at core_arithmetic_le_lem_4550; omega
  rcases det_le_lem_16 with det_le_lem_16 | ⟨v, E⟩
  · rw [combinatorics_graph_eq_lem_4784 (n m 0) (n m 1), combinatorics_graph_eq_zero_lem_278 det_le_lem_16 (a := complex_analytic_eq_lem_4 u m 0) (h_eq_hyp_9048 _), combinatorics_graph_eq_zero_lem_278 det_le_lem_16 (a := complex_analytic_eq_lem_4 u m 1) (h_eq_hyp_9048 _)] at core_arithmetic_le_lem_4550
    omega
  have a := (((en ⟨x, d⟩ v E).1 m (sumDef_8 k m)).2.2 y).2.2 core_arithmetic_le_lem_4550 (core_arithmetic_le_lem_1384 ⟨x, d⟩ m 1)
  have b : (C.S x).w d (MatrixLinearNs332 D (complex_analytic_eq_lem_4 u m) 1 - coreArithmeticDef_1504 D (complex_analytic_eq_lem_4 u m) (κ m)) = (C.S x).w d (MatrixLinearNs766 D (complex_analytic_eq_lem_4 u m)) := by
    by_cases e : MatrixLinearNs332 D (complex_analytic_eq_lem_4 u m) 1 - coreArithmeticDef_1504 D (complex_analytic_eq_lem_4 u m) (κ m) - MatrixLinearNs766 D (complex_analytic_eq_lem_4 u m) = 0
    · rw [sub_eq_zero.1 e]
    refine Valuation.map_eq_of_sub_lt _ (not_le.1 fun c => a.not_ge ?_)
    have : v (_ / _) ≤ 1 := (E.2.2.2.2 _ (core_arithmetic_le_lem_1384 ⟨x, d⟩ m 5)).2 (abs_ne_zero_lem_118 c)
    rwa [map_div₀, div_le_one₀ (zero_lt_iff.2 (v.ne_zero_iff.2 e))] at this
  obtain ⟨-, e2, matrix_linear_eq_lem_9940⟩ := ((matrix_linear_ne_zero_lem_38 ⟨x, d⟩).complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem y
  have log_sum_prod_exists_lem := (core_arithmetic_mem_lem_962 s (IsMvpolyPolyIdealExistsPred44 ⟨x, d⟩) y).2.2.1
  have convexMeasureDef_642 : lam D (complex_analytic_eq_lem_4 u m) ≠ 0 := fun e => h_eq_hyp_7516 (by rw [← log_sum_prod_exists_lem, e, map_zero])
  have c := h ⟨x, d⟩
  have n1 := n m 1
  have polynomial_rings_not_lem_24 := n m 2
  have convexMeasureDef_106 := n m 3
  rw [f1 ⟨x, d⟩ m y, PolynomialRingsNs8, map_mul, map_pow, b, ← map_pow, ← map_mul, show wt (complex_analytic_eq_lem_4 u m) * MatrixLinearNs766 D (complex_analytic_eq_lem_4 u m) ^ 4 =
    complex_analytic_eq_lem_4 u m 0 * complex_analytic_eq_lem_4 u m 1 * (artinGaloisDef_970 D (complex_analytic_eq_lem_4 u m) ^ 2 / 8) ^ 4 / complex_analytic_eq_lem_4 u m 3 ^ 2 * lam D (complex_analytic_eq_lem_4 u m) ^ 12 /
      (7 ^ 4 * (complex_analytic_eq_lem_4 u m 2 / complex_analytic_eq_lem_4 u m 3) ^ 3) by rw [wt, MatrixLinearNs766, artinGaloisDef_970, matrix_linear_le_lem_2040]; field_simp; ring, map_div₀ _ (_ * _ ^ 12),
    map_mul, map_mul, map_pow, map_pow, map_pow, log_sum_prod_exists_lem, (core_arithmetic_eq_lem_9966 ((combinatorics_graph_lt_lem_788 _).2 d)).1, matrix_lt_lem_42 convexMeasureDef_106 (e2.trans matrix_linear_eq_lem_9940.symm),
    one_pow, one_pow, mul_one, div_one] at c
  rw [show (8 : F) = 2 ^ 3 by norm_num] at c ⊢
  rw [map_pow (C.S x).polynomial_rings_lt_lem_158, c0 x, ← pow_mul]
  exact witt_subspace_prop_lem_2 (pow_ne_zero 12 h_eq_hyp_7516) c

end Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
