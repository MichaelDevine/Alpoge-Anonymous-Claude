import Proofs.CoreArithmetic.CoreArithmeticNs766CoreArithmetic1026

noncomputable section

open scoped Classical

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open Finset CoreArithmeticNs766

theorem matrix_linear_mem_lem_1968 : IsMatrixLinearEqPred378 := by
  intro prop_fld_480 h_step_hyp_30772 hSp k A B ι _ _ _ Y n CombinatoricsGraphNs1088 Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := hSp k A B ι Y n CombinatoricsGraphNs1088 Γ π D e r q hG
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := hτ
  beta_reduce at hm1 matrix_linear_eq_zero_lem_508
  obtain ⟨CoreArithmeticNs646, MatrixLinearNs996, polynomial_rings_eq_lem_496⟩ := hT.zmod_eq_of_measurable_lem_2
  have hoff : ∀ β ∈ CombinatoricsGraphNs1088, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have artin_galois_eq_lem_782 : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ CombinatoricsGraphNs1088, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have h_exists_hyp_350 : ∀ β, β ∉ D.image π → β ∉ CombinatoricsGraphNs1088 → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have h_step_hyp_1004 : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    val_eq_zero_lem_8 h_step_hyp_30772 hT hf (artin_galois_eq_lem_782 x hx) (by omega)
  have coreArithmeticDef_2740 : ∀ β ∈ CombinatoricsGraphNs1088, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    card_eq_lem_2 h_step_hyp_30772 hT hf (hnd β hβ) (by ring) (by omega)
  have h_ne_zero_hyp_1506 : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ CombinatoricsGraphNs1088
    · exact val_eq_zero_lem_8 h_step_hyp_30772 hT hf (hnd β hβ) (by omega)
    · exact card_eq_lem_2 h_step_hyp_30772 hT hf (h_exists_hyp_350 β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ CombinatoricsGraphNs1088 ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (CombinatoricsGraphNs1088 ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ CombinatoricsGraphNs1088, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have h_step_hyp_37572 : ∀ g, (∀ y ∈ (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g).support, y ∈ S) →
      s (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (matrix_linear_eq_lem_8260 j) g • e x j := fun g hg => by
    have h1 : Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g = ∑ y ∈ S, Finsupp.single y (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ CombinatoricsGraphNs1088, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, h_le_hyp_1842 β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, h_le_hyp_13608 x hx j, Y.matrix_linear_eq_lem_8884]
  have h_step_hyp_41166 : ∀ f, (∀ β ∉ CombinatoricsGraphNs1088, Y.G β 0 f) → (∀ β ∈ CombinatoricsGraphNs1088, Y.G β (-n) f) →
      ∀ y ∈ (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.matrix_linear_eq_lem_8884] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (h_step_hyp_1004 x hx f (h0 _ (hG.off x hx)) (matrix_linear_eq_lem_8260 i) (by unfold matrix_linear_eq_lem_8260; omega))
    · by_cases hβ : β ∈ CombinatoricsGraphNs1088
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (coreArithmeticDef_2740 β hβ f (hn β hβ) (matrix_linear_eq_lem_8260 i) (by unfold matrix_linear_eq_lem_8260; omega))
      · exact absurd (h_ne_zero_hyp_1506 β hb f (h0 β hβ) (matrix_linear_eq_lem_8260 i) (by unfold matrix_linear_eq_lem_8260; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ CombinatoricsGraphNs1088, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have val_fld_2826 := (prop_fld_480 k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.matrix_linear_eq_of_mvpoly_poly_lem_274) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T (q i))) = _
      rw [h_step_hyp_37572 _ (h_step_hyp_41166 _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.core_arithmetic_eq_lem_17920 T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k) := by
    intro β j
    simp only [WittSubspaceNs1120.core_arithmetic_eq_lem_17920, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, WittSubspaceNs1120.matrix_linear_eq_lem_8884,
      ↓reduceIte]
    change Y.m T β (matrix_linear_eq_lem_8260 j) (matrix_linear_eq_lem_8260 j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (prop_fld_480 k A A).2.2.2.2.2 (B × ℕ) S (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 ∘ₗ T ∘ₗ s - Y.core_arithmetic_eq_lem_17920 T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (matrix_linear_eq_lem_8260 i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have convexMeasureDef_912 : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact h_step_hyp_1004 x hx f' hf' (matrix_linear_eq_lem_8260 i) (by unfold matrix_linear_eq_lem_8260; omega)
      · exact h_ne_zero_hyp_1506 β hb f' hf' (matrix_linear_eq_lem_8260 i) (by unfold matrix_linear_eq_lem_8260; omega)
    have h1 := ((h_step_hyp_30772 k A B Y).2.2 T CoreArithmeticNs646 MatrixLinearNs996 polynomial_rings_eq_lem_496).2.2.2 (s v) β i hloc
    change Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T (s v)) (β, i) - Y.core_arithmetic_eq_lem_17920 T v (β, i) = 0
    rw [h1, show Y.core_arithmetic_eq_lem_17920 T (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (s v)) (β, i) - Y.core_arithmetic_eq_lem_17920 T v (β, i) = -Y.core_arithmetic_eq_lem_17920 T (v - Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, WittSubspaceNs1120.core_arithmetic_eq_lem_17920, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := det_eq_lem_132 v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.matrix_linear_eq_lem_8884, smul_eq_mul]
      refine mul_eq_zero_of_right _ (core_arithmetic_eq_zero_lem_148 h_step_hyp_30772 hT (artin_galois_mem_lem_612 β (matrix_linear_eq_lem_8260 j)) fun l hl => ?_)
      rcases lt_or_ge (matrix_linear_eq_lem_8260 i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : matrix_linear_eq_lem_8260 i - l + 1 = 1 := by unfold matrix_linear_eq_lem_8260 at *; omega
        have e2 : l + n * 1 = 0 := by unfold   matrix_linear_eq_lem_8260 at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have h_step_hyp_38258 : matrixLinearDef_904 (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 ∘ₗ T ∘ₗ s - Y.core_arithmetic_eq_lem_17920 T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (matrix_linear_eq_lem_8260 j) (T (e x j)) - α (π x) 1 * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) +
        ∑ β ∈ CombinatoricsGraphNs1088, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T (s _)) _ - Y.core_arithmetic_eq_lem_17920 T _ _ = _
      rw [h_le_hyp_13608 x hx j, Y.matrix_linear_eq_lem_8884, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.matrix_linear_eq_of_mvpoly_poly_lem_274 (T (s _)) _ - Y.core_arithmetic_eq_lem_17920 T _ _ = _
      rw [h_le_hyp_1842 β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.matrix_linear_eq_of_mvpoly_poly_lem_274) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((prop_fld_480 k A A).2.2.2.2.2 (B × ℕ) (CombinatoricsGraphNs1088 ×ˢ range n.toNat)
    (LinearMap.id - Y.matrix_linear_eq_of_mvpoly_poly_lem_274 ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := det_eq_lem_132 v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (matrixLinearDef_904 ((LinearMap.id - s ∘ₗ Y.matrix_linear_eq_of_mvpoly_poly_lem_274) ∘ₗ T) + matrixLinearDef_904 (Y.matrix_linear_eq_of_mvpoly_poly_lem_274 ∘ₗ T ∘ₗ s - Y.core_arithmetic_eq_lem_17920 T)) = _
    rw [val_fld_2826.2, h_step_hyp_38258, matrix_linear_eq_zero_lem_508]
    have h3 : ∑ β ∈ CombinatoricsGraphNs1088, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) =
        -((∑ β ∈ CombinatoricsGraphNs1088, α β 1) * ∑ j ∈ range (n - 1).toNat, ((matrix_linear_eq_lem_8260 j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ CombinatoricsGraphNs1088, α β 1) * det_eq_lem_342 (k := k) hG.pos

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
