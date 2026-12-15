import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.ComplexAnalytic.KMvpolyPolyStruct30
import Proofs.MatrixLinear.WittSubspaceNs1056PolynomialRingsNe
import Proofs.CoreArithmetic.CoreArithmeticNs2674CoreArithmeticNs1898
set_option autoImplicit false

namespace CanonicalHeights.P
open ArtinGaloisNs790 SchemesCurvesNs286.T CoreArithmeticNs1168.K
theorem matrix_linear_eq_lem_8448 (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (cmp : CanonicalHeights.IsMatrixLinearEqPred1446) (core_arithmetic_eq_lem_14012 : CanonicalHeights.IsAbsExistsPred30) : CanonicalHeights.IsMatrixLinearLePred78 := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := core_arithmetic_eq_lem_14012 g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := core_arithmetic_eq_lem_14012 g G e Λ u B I H y s
  obtain ⟨h_step_hyp_51836, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨h_step_hyp_10258, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (CoreArithmeticNs2674.sym (CoreArithmeticNs2674.matrixMatrixDef_114 H₁) t₁.diff n₁ t₁.convex_measure_exists_lem_240 v₁).prod_eq_lem_2 j
  have f₂ := CoreArithmeticNs2674.sym (CoreArithmeticNs2674.matrixMatrixDef_114 H₂) t₂.diff n₂ t₂.convex_measure_exists_lem_240 v₂
  have α := f₁.sum_iff_lem_44 f₂
  have β := (CoreArithmeticNs2674.sym (CoreArithmeticNs2674.matrixMatrixDef_114 H) t.diff n t.convex_measure_exists_lem_240 v).prod_eq_lem_2 k
  rw [CoreArithmeticNs2674.matrix_linear_prop_of_mvpoly_poly_lem_16 h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.matrix_linear_iff_of_submodule_lem_24
  obtain ⟨⟨C, cp, hC⟩, -⟩ := WittSubspaceNs1056.polynomial_rings_ne_zero_of_matrix_abs_lem B.polynomial_rings_ne_zero_of_matrix_abs_lem.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, analytic_prop_of_diff_on_diff_lem_2 isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.core_arithmetic_eq_lem_19028 z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.convex_measure_exists_lem_240 _ h.2 w
      have p' := β.convex_measure_exists_lem_240 _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * coeff_sum_mem_lem_80 (ht ∘ y₁) a ≤ k * coeff_sum_mem_lem_80 (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.combinatorics_graph_eq_lem_462 a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (sum_iff_lem_44 (prod_eq_lem_2 j (sum_iff_lem_44 (y₁ a) (y₁ (-a)))) (sum_iff_lem_44 (y₂ a) (y₂ (-a)))) - ht (prod_eq_lem_2 k (sum_iff_lem_44 (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (prod_eq_lem_2 j (sum_iff_lem_44 (y₁ a) (y₁ (-a)))) (sum_iff_lem_44 (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (f₂.ne z) r),
      (hk _ I (sum_iff_lem_44 (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (sum_iff_lem_44 (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (n₁ z) r) ((v₁ _ _ m').elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (n z) r) ((v _ _ m').elim fun _ r => CoreArithmeticNs2674.core_arithmetic_ne_zero_lem_86 (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (sum_iff_lem_44 (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine CoreArithmeticNs2674.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end CanonicalHeights.P
