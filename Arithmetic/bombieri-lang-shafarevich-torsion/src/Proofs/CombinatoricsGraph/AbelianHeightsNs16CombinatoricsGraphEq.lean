import Proofs.WittSubspace.AbelianHeightsNs16ArtinGaloisNs46

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

private theorem combinatorics_graph_eq_lem_404 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) :
    swap (H.map (mapRingHom j)) = (swap H).map (mapRingHom j) := by
  induction H using Polynomial.induction_on' with
  | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
  | monomial n f =>
    induction f using Polynomial.induction_on' with
    | add a b ha hb => simp only [Polynomial.map_add, map_add, ha, hb]
    | monomial m r => simp only [map_monomial, coe_mapRingHom, Bivariate.swap_monomial_monomial]

private theorem combinatorics_graph_eq_lem_5452 {L M : Type} [Field L] [Field M] (j : L →+* M) (H : L[X][X]) (v : L) :
    convex_measure_eq_lem_120 (H.map (mapRingHom j)) (j v) = (convex_measure_eq_lem_120 H v).map j := by
  ext n
  simp [convex_measure_eq_lem_120, eval_map]

private theorem fourCycleEndpoints {L : Type} [Field L] (j : L →+* AlgebraicNumbers) (H : L[X][X]) (v : L)
    (h : ∀ y ∈ matrix_linear_nonempty_lem_12 (H.map (mapRingHom j)) (j v), y ∈ j.range) :
    (convex_measure_eq_lem_120 H v).Splits ∧ ∀ r ∈ matrix_linear_nonempty_lem_12 H v, j r ∈ matrix_linear_nonempty_lem_12 (H.map (mapRingHom j)) (j v) := by
  unfold matrix_linear_nonempty_lem_12 at h ⊢
  rw [combinatorics_graph_eq_lem_5452] at h ⊢
  have hs : (convex_measure_eq_lem_120 H v).Splits := (IsAlgClosed.splits _).of_splits_map j fun a ha => h a (Multiset.mem_toFinset.2 ha)
  refine ⟨hs, fun r hr => ?_⟩
  rw [Multiset.mem_toFinset, hs.roots_map_of_injective j.injective]
  exact Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.1 hr)

theorem combinatorics_graph_exists_lem_508 : IsWittSubspaceExistsPred224 := by
  intro G V n
  have main : ∀ V : Finset AlgebraicNumbers, ∃ Y : Finset AlgebraicNumbers, ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbers), (∀ y ∈ Y, y ∈ j.range) →
      ∀ H : L[X][X], H.map (mapRingHom j) = G → ∀ v, j v ∈ V → IsMatrixLinearPropPred40 H n v := by
    induction n with
    | zero => exact fun V => ⟨∅, fun _ _ _ _ H _ v _ => witt_subspace_iff_lem_110 H v⟩
    | succ n ih =>
      intro V
      obtain ⟨Y, hY⟩ := ih (V.biUnion (matrix_linear_nonempty_lem_12 G) ∪ V.biUnion (matrix_linear_nonempty_lem_12 (swap G)))
      refine ⟨Y ∪ (V.biUnion (matrix_linear_nonempty_lem_12 G) ∪ V.biUnion (matrix_linear_nonempty_lem_12 (swap G))), fun L _ j hj H hH v core_arithmetic_eq_lem_15176 => ?_⟩
      have h_lt_hyp_1960 : (swap H).map (mapRingHom j) = swap G := by rw [← combinatorics_graph_eq_lem_404, hH]
      have m₁ : ∀ y ∈ matrix_linear_nonempty_lem_12 G (j v), y ∈ V.biUnion (matrix_linear_nonempty_lem_12 G) ∪ V.biUnion (matrix_linear_nonempty_lem_12 (swap G)) := fun y hy =>
        mem_union_left _ (mem_biUnion.2 ⟨_, core_arithmetic_eq_lem_15176, hy⟩)
      have m₂ : ∀ y ∈ matrix_linear_nonempty_lem_12 (swap G) (j v), y ∈ V.biUnion (matrix_linear_nonempty_lem_12 G) ∪ V.biUnion (matrix_linear_nonempty_lem_12 (swap G)) := fun y hy =>
        mem_union_right _ (mem_biUnion.2 ⟨_, core_arithmetic_eq_lem_15176, hy⟩)
      obtain ⟨a₁, a₂⟩ := fourCycleEndpoints j H v (by rw [hH]; exact fun y hy => hj y (mem_union_right _ (m₁ y hy)))
      obtain ⟨b₁, b₂⟩ := fourCycleEndpoints j (swap H) v (by rw [h_lt_hyp_1960]; exact fun y hy => hj y (mem_union_right _ (m₂ y hy)))
      rw [hH] at a₂
      rw [h_lt_hyp_1960] at b₂
      have := hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH
      exact (witt_subspace_iff_lem_22 H n v).2 ⟨a₁, b₁, fun r hr => this r (m₁ _ (a₂ r hr)), fun r hr => this r (m₂ _ (b₂ r hr))⟩
  obtain ⟨Y, hY⟩ := main V
  refine ⟨Y ∪ G.support.biUnion fun a => (G.coeff a).support.image (G.coeff a).coeff, fun L _ j hj => ?_⟩
  obtain ⟨H, hH⟩ : G ∈ lifts (mapRingHom j) := by
    rw [lifts_iff_coeff_lifts]
    intro a
    have : G.coeff a ∈ lifts j := by
      rw [lifts_iff_coeff_lifts]
      intro b
      by_cases h : (G.coeff a).coeff b = 0
      · exact ⟨0, by rw [h, map_zero]⟩
      · exact hj _ (mem_union_right _ (mem_biUnion.2 ⟨a, mem_support_iff.2 fun h' => h (by rw [h', coeff_zero]),
          mem_image.2 ⟨b, mem_support_iff.2 h, rfl⟩⟩))
    exact this
  exact ⟨H, hH, hY L j (fun y hy => hj y (mem_union_left _ hy)) H hH⟩

theorem sum_eq_lem_20 : CoeffNatDegStruct → ArtinGaloisNs46 → CoreArithmeticNs2740 → WittSubspaceStruct238 → IsWittSubspaceExistsPred224 → SchemesCurvesNs38 := by
  intro val_fld_4142 s1 s2 core_arithmetic_eq_lem_2660 combinatorics_graph_exists_lem_508 K _ _ σ σ' P U X t hD hU hT hS
  have hm := P.prop_fld_212
  by_cases hX : P.m + 1 ≤ X.card
  swap
  · refine ⟨1, 0, 0, 0, fun h => one_ne_zero h.1, ∅, empty_subset _, ?_, fun x hx => absurd hx (notMem_empty x)⟩
    have hM' : 0 < P.M' := lt_of_lt_of_le (by have := P.hQ; have := P.hD; positivity) P.hM'
    have hN : 0 < P.N := lt_of_lt_of_le (by positivity) P.hN
    have : 2 * P.m ≤ 2 * P.m * P.N := Nat.le_mul_of_pos_right _ hN
    omega
  have mk : ∀ Y : Finset AlgebraicNumbers, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (j : L →+* AlgebraicNumbers) (S : ConvexMeasureNs30 K L),
      (∀ y ∈ Y, y ∈ j.range) ∧ S.P = P ∧ S.X = X ∧ S.t = t ∧ (∀ x, j (S.s x) = σ x) ∧ ∀ x, j (S.s' x) = σ' x := by
    intro Y
    obtain ⟨L, _, _, j, s, s', hs, hs', hY, Λ, hΛ⟩ := hT Y
    obtain ⟨A, hA⟩ := hS L s
    obtain ⟨A', hA'⟩ := hS L s'
    have CoreArithmeticNs3418 : (0 : ℝ) < P.Q := by exact_mod_cast P.hQ
    refine ⟨L, inferInstance, inferInstance, j, ⟨P, U * finrank ℚ L, s, s', Λ, A, A', X, t, hD,
      le_mul_of_one_le_left (Nat.cast_nonneg _) hU, ?_, hX, hA, hA'⟩, hY, rfl, rfl, rfl,
      fun x => DFunLike.congr_fun hs x, fun x => DFunLike.congr_fun hs' x⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ CoreArithmeticNs3418] at hΛ
    linarith
  have mvpoly_poly_coeff_mem_lem : ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbers) (H : L[X][X]) (x y : L),
      ev (H.map (mapRingHom j)) (j x, j y) = 0 ↔ ev H (x, y) = 0 := fun L _ j H x y => by
    simp only [ev, map_mapRingHom_evalEval, map_eq_zero]
  have inj : ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbers), Function.Injective (mapRingHom j) := fun L _ j =>
    Polynomial.map_injective j j.injective
  have h_step_hyp_33164 : ∀ (L : Type) [Field L] (j : L →+* AlgebraicNumbers) (H : L[X][X]),
      H.map (mapRingHom j) ∈ box P.m P.m ↔ H ∈ box P.m P.m := fun L _ j H => by
    rw [(val_fld_4142 AlgebraicNumbers P.m P.m 0 0 _ 0).2.2.2.2.2.1, (val_fld_4142 L P.m P.m 0 0 _ 0).2.2.2.2.2.1,
      natDegree_map_eq_of_injective (inj L j)]
    simp only [coeff_map, coe_mapRingHom, natDegree_map]
  obtain ⟨L₁, _, _, j₁, S₁, -, rfl, rfl, rfl, k₁, k₁'⟩ := mk ∅
  obtain ⟨τ, A, hA⟩ := s1 K L₁ S₁
  obtain ⟨CoreArithmeticNs1748, h0, hb, core_arithmetic_eq_lem_15176⟩ := s2 K L₁ S₁ τ A hA
  obtain ⟨Y, hY⟩ := combinatorics_graph_exists_lem_508 (CoreArithmeticNs1748.map (mapRingHom j₁)) (S₁.X.image σ ∪ S₁.X.image σ') (2 * S₁.P.m + 2)
  obtain ⟨L, _, _, j, S, hj, coreArithmeticDef_660, zmodDef_180, measurableDef_2, k, k'⟩ := mk Y
  obtain ⟨H, hH, h_le_hyp_13234⟩ := hY L j hj
  have tr : ∀ x, ev CoreArithmeticNs1748 (S₁.matrix_linear_le_lem_12 x) = 0 → ev H (S.matrix_linear_le_lem_12 x) = 0 := fun x h => by
    refine (mvpoly_poly_coeff_mem_lem L j H _ _).1 ?_
    rw [hH, k, k', ← k₁, ← k₁']
    exact (mvpoly_poly_coeff_mem_lem L₁ j₁ CoreArithmeticNs1748 _ _).2 h
  have hp : S.CombinatoricsGraphNs34 H := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro rfl
      exact (Polynomial.map_ne_zero_iff (inj L₁ j₁)).2 h0 (by rw [← hH, Polynomial.map_zero])
    · rw [coreArithmeticDef_660, ← h_step_hyp_33164 L j, hH, h_step_hyp_33164]; exact hb
    · rw [zmodDef_180, measurableDef_2]; exact fun x hx => ⟨tr _ (core_arithmetic_eq_lem_15176 x hx).1, tr _ (core_arithmetic_eq_lem_15176 x hx).2⟩
    · rw [zmodDef_180, coreArithmeticDef_660]
      exact fun x hx => ⟨h_le_hyp_13234 _ (by rw [k]; exact mem_union_left _ (mem_image_of_mem _ hx)),
        h_le_hyp_13234 _ (by rw [k']; exact mem_union_right _ (mem_image_of_mem _ hx))⟩
  obtain ⟨a, b, c, e, coeff_ne_zero_of_val_lem, X', hX', hc, hr⟩ := core_arithmetic_eq_lem_2660 K L S H hp
  · rw [coreArithmeticDef_660, zmodDef_180] at hc
    rw [zmodDef_180] at hX'
    refine ⟨j a, j b, j c, j e, by simpa only [map_eq_zero] using coeff_ne_zero_of_val_lem, X', hX', hc, fun x hx => ?_⟩
    have := congrArg j (hr x hx)
    simpa only [map_add, map_mul, map_zero, k, k'] using this

end MatrixLinearNs184.AbelianHeightsNs16
