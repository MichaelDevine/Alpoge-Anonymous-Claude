import Proofs.Finset.FinsetSum19

noncomputable section

open scoped Classical

namespace aux_sym_5167.AuxNs6291.AuxNs253

open Finset FinsetSumNs4

theorem aux_lem_23426 : auxDef_3126 := by
  intro aux_sym_2575 h_step_27164 hSp k A B ι _ _ _ Y n aux_sym_10849 Γ π D e r q T α N τ hG hT hα hτ
  obtain ⟨s, hs1, aux_sym_4074, h_step_49251, h_step_6837⟩ := hSp k A B ι Y n aux_sym_10849 Γ π D e r q hG
  obtain ⟨m, hm1, aux_sym_3668⟩ := hτ
  beta_reduce at hm1 aux_sym_3668
  obtain ⟨aux_sym_1531, aux_sym_3759, aux_sym_989⟩ := hT.aux_sym_2265
  have hoff : ∀ β ∈ aux_sym_10849, β ∉ D.image π := fun β hβ h => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 h
    exact hG.off x hx hβ
  have aux_sym_1068 : ∀ x ∈ D, ∀ i < 1 - (N : ℤ), α (π x) i = 0 := fun x hx i hi =>
    hα _ _ (by simp only [mem_image_of_mem π hx, ↓reduceIte]; exact hi)
  have hnd : ∀ β ∈ aux_sym_10849, ∀ i < 1, α β i = 0 := fun β hβ i hi =>
    hα _ _ (by simp only [hoff β hβ, hβ, ↓reduceIte]; exact hi)
  have h_step_44133 : ∀ β, β ∉ D.image π → β ∉ aux_sym_10849 → ∀ i < 0, α β i = 0 := fun β hb hβ i hi =>
    hα _ _ (by simp only [hb, hβ, ↓reduceIte]; exact hi)
  have h_step_838 : ∀ x ∈ D, ∀ f, Y.G (π x) 0 f → Y.G (π x) (-N) (T f) := fun x hx f hf =>
    aux_lem_14609 h_step_27164 hT hf (aux_sym_1068 x hx) (by omega)
  have aux_sym_10268 : ∀ β ∈ aux_sym_10849, ∀ f, Y.G β (-n) f → Y.G β (1 - n) (T f) := fun β hβ f hf =>
    aux_lem_198 h_step_27164 hT hf (hnd β hβ) (by ring) (by omega)
  have h_step_41509 : ∀ β ∉ D.image π, ∀ f, Y.G β 0 f → Y.G β 0 (T f) := fun β hb f hf => by
    by_cases hβ : β ∈ aux_sym_10849
    · exact aux_lem_14609 h_step_27164 hT hf (hnd β hβ) (by omega)
    · exact aux_lem_198 h_step_27164 hT hf (h_step_44133 β hb hβ) (by ring) (by omega)
  set S : Finset (B × ℕ) := D.image π ×ˢ range N ∪ aux_sym_10849 ×ˢ range (n - 1).toNat
  have hdisj : Disjoint (D.image π ×ˢ range N) (aux_sym_10849 ×ˢ range (n - 1).toNat) :=
    disjoint_left.2 fun y h1 h2 => hoff y.1 (mem_product.1 h2).1 (mem_product.1 h1).1
  have hsum : ∀ {M : Type} [AddCommMonoid M] (g : B × ℕ → M), ∑ y ∈ S, g y =
      ∑ x ∈ D, ∑ j ∈ range N, g (π x, j) + ∑ β ∈ aux_sym_10849, ∑ j ∈ range (n - 1).toNat, g (β, j) :=
    fun g => by
    rw [sum_union hdisj, sum_product, sum_image hG.inj, sum_product]
  have h_step_33164 : ∀ g, (∀ y ∈ (Y.aux_sym_5331 g).support, y ∈ S) →
      s (Y.aux_sym_5331 g) = ∑ x ∈ D, ∑ j ∈ range N, Y.c (π x) (aux_sym_6568 j) g • e x j := fun g hg => by
    have h1 : Y.aux_sym_5331 g = ∑ y ∈ S, Finsupp.single y (Y.aux_sym_5331 g y) := by
      conv_lhs => rw [← Finsupp.sum_single (Y.aux_sym_5331 g)]
      exact Finsupp.sum_of_support_subset _ hg _ fun _ _ => Finsupp.single_zero _
    rw [h1, map_sum, hsum]
    have h2 : ∑ β ∈ aux_sym_10849, ∑ j ∈ range (n - 1).toNat, s (Finsupp.single (β, j) (Y.aux_sym_5331 g (β, j))) = 0 :=
      sum_eq_zero fun β hβ => sum_eq_zero fun j hj => by
        rw [← Finsupp.smul_single_one, map_smul, h_step_6837 β hβ j (by have := mem_range.1 hj; omega), smul_zero]
    rw [h2, add_zero]
    refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, h_step_49251 x hx j, Y.aux_eq_lem_10422]
  have h_step_36336 : ∀ f, (∀ β ∉ aux_sym_10849, Y.G β 0 f) → (∀ β ∈ aux_sym_10849, Y.G β (-n) f) →
      ∀ y ∈ (Y.aux_sym_5331 (T f)).support, y ∈ S := by
    rintro f h0 hn ⟨β, i⟩ hy
    rw [Finsupp.mem_support_iff, Y.aux_eq_lem_10422] at hy
    by_cases hb : β ∈ D.image π
    · refine mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 ?_⟩)
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
      by_contra hi
      exact hy (h_step_838 x hx f (h0 _ (hG.off x hx)) (aux_sym_6568 i) (by unfold aux_sym_6568; omega))
    · by_cases hβ : β ∈ aux_sym_10849
      · refine mem_union_right _ (mem_product.2 ⟨hβ, mem_range.2 ?_⟩)
        by_contra hi
        exact hy (aux_sym_10268 β hβ f (hn β hβ) (aux_sym_6568 i) (by unfold aux_sym_6568; omega))
      · exact absurd (h_step_41509 β hb f (h0 β hβ) (aux_sym_6568 i) (by unfold aux_sym_6568; omega)) hy
  have hq : ∀ i, q i ∈ Γ ∧ ∀ β ∉ aux_sym_10849, Y.G β 0 (q i) := fun i =>
    (hG.span (q i)).1 (Submodule.subset_span ⟨i, rfl⟩)
  have aux_sym_4735 := (aux_sym_2575 k A A).2.2.2.2.1 r q m ((LinearMap.id - s ∘ₗ Y.aux_sym_5331) ∘ₗ T) hG.free (fun f => hs1 (T f))
    fun i => by
      change T (q i) - s (Y.aux_sym_5331 (T (q i))) = _
      rw [h_step_33164 _ (h_step_36336 _ (hq i).2 (hG.up _ (hq i).1))]
      exact sub_eq_of_eq_add (hm1 i)
  have hdiag : ∀ β j, Y.aux_sym_7739 T (Finsupp.single (β, j) 1) (β, j) = α β 1 * ((aux_sym_6568 j + n : ℤ) : k) := by
    intro β j
    simp only [aux_sym_10109.aux_sym_7739, Finsupp.linearCombination_single, one_smul, Finsupp.filter_apply, aux_sym_10109.aux_eq_lem_10422,
      ↓reduceIte]
    change Y.m T β (aux_sym_6568 j) (aux_sym_6568 j) = _
    rw [hT.entry, sub_self, zero_add, mul_one]
  have hF := (aux_sym_2575 k A A).2.2.2.2.2 (B × ℕ) S (Y.aux_sym_5331 ∘ₗ T ∘ₗ s - Y.aux_sym_7739 T) fun v => by
    rintro ⟨β, i⟩ hy
    by_contra hyS
    apply Finsupp.mem_support_iff.1 hy
    have hloc : ∀ f', Y.G β 0 f' → Y.c β (aux_sym_6568 i) (T f') = 0 := by
      intro f' hf'
      by_cases hb : β ∈ D.image π
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hb
        have aux_sym_11024 : N ≤ i := by
          by_contra h
          exact hyS (mem_union_left _ (mem_product.2 ⟨hb, mem_range.2 (by omega)⟩))
        exact h_step_838 x hx f' hf' (aux_sym_6568 i) (by unfold aux_sym_6568; omega)
      · exact h_step_41509 β hb f' hf' (aux_sym_6568 i) (by unfold aux_sym_6568; omega)
    have h1 := ((h_step_27164 k A B Y).2.2 T aux_sym_1531 aux_sym_3759 aux_sym_989).2.2.2 (s v) β i hloc
    change Y.aux_sym_5331 (T (s v)) (β, i) - Y.aux_sym_7739 T v (β, i) = 0
    rw [h1, show Y.aux_sym_7739 T (Y.aux_sym_5331 (s v)) (β, i) - Y.aux_sym_7739 T v (β, i) = -Y.aux_sym_7739 T (v - Y.aux_sym_5331 (s v)) (β, i) by
      rw [map_sub, Finsupp.sub_apply]; ring, neg_eq_zero, aux_sym_10109.aux_sym_7739, Finsupp.linearCombination_apply,
      Finsupp.sum_apply]
    refine sum_eq_zero fun ⟨β', j⟩ hx => ?_
    obtain ⟨hx1, hx2⟩ := aux_sym_4074 v _ hx
    dsimp only
    rw [Finsupp.smul_apply, Finsupp.filter_apply]
    split_ifs with hbx
    · simp only at hbx hx1 hx2
      subst hbx
      have hi : n ≤ (i : ℤ) + 1 := by
        by_contra h
        exact hyS (mem_union_right _ (mem_product.2 ⟨hx1, mem_range.2 (by omega)⟩))
      rw [Y.aux_eq_lem_10422, smul_eq_mul]
      refine mul_eq_zero_of_right _ (aux_eq_zero_lem_289 h_step_27164 hT (aux_lem_14903 β (aux_sym_6568 j)) fun l hl => ?_)
      rcases lt_or_ge (aux_sym_6568 i - l + 1) 1 with h | h
      · rw [hnd β hx1 _ h, zero_mul]
      · have e1 : aux_sym_6568 i - l + 1 = 1 := by unfold aux_sym_6568 at *; omega
        have e2 : l + n * 1 = 0 := by unfold   aux_sym_6568 at *; omega
        rw [e1, e2, Int.cast_zero, mul_zero]
    · rw [smul_zero]
  have h_step_33782 : traceLinearMapDef_2 (Y.aux_sym_5331 ∘ₗ T ∘ₗ s - Y.aux_sym_7739 T) =
      ∑ x ∈ D, ∑ j ∈ range N, (Y.c (π x) (aux_sym_6568 j) (T (e x j)) - α (π x) 1 * ((aux_sym_6568 j + n : ℤ) : k)) +
        ∑ β ∈ aux_sym_10849, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((aux_sym_6568 j + n : ℤ) : k)) := by
    rw [hF.2, hsum]
    congr 1
    · refine sum_congr rfl fun x hx => sum_congr rfl fun j _ => ?_
      change Y.aux_sym_5331 (T (s _)) _ - Y.aux_sym_7739 T _ _ = _
      rw [h_step_49251 x hx j, Y.aux_eq_lem_10422, hdiag]
    · refine sum_congr rfl fun β hβ => sum_congr rfl fun j hj => ?_
      change Y.aux_sym_5331 (T (s _)) _ - Y.aux_sym_7739 T _ _ = _
      rw [h_step_6837 β hβ j (by have := mem_range.1 hj; omega), map_zero, map_zero, Finsupp.zero_apply, zero_sub,
        hdiag]
  have hle : LinearMap.range (LinearMap.id - s ∘ₗ Y.aux_sym_5331) ≤ Submodule.span k (Set.range q) := by
    rintro _ ⟨f, rfl⟩
    exact hs1 f
  have : FiniteDimensional k (Submodule.span k (Set.range q)) :=
    FiniteDimensional.span_of_finite k (Set.finite_range q)
  refine ⟨s, ⟨Submodule.finiteDimensional_of_le hle, ((aux_sym_2575 k A A).2.2.2.2.2 (B × ℕ) (aux_sym_10849 ×ˢ range n.toNat)
    (LinearMap.id - Y.aux_sym_5331 ∘ₗ s) fun v y hy => ?_).1⟩, ?_⟩
  · obtain ⟨h1, h2⟩ := aux_sym_4074 v y hy
    exact mem_product.2 ⟨h1, mem_range.2 (by omega)⟩
  · change 2 * (traceLinearMapDef_2 ((LinearMap.id - s ∘ₗ Y.aux_sym_5331) ∘ₗ T) + traceLinearMapDef_2 (Y.aux_sym_5331 ∘ₗ T ∘ₗ s - Y.aux_sym_7739 T)) = _
    rw [aux_sym_4735.2, h_step_33782, aux_sym_3668]
    have h3 : ∑ β ∈ aux_sym_10849, ∑ j ∈ range (n - 1).toNat, -(α β 1 * ((aux_sym_6568 j + n : ℤ) : k)) =
        -((∑ β ∈ aux_sym_10849, α β 1) * ∑ j ∈ range (n - 1).toNat, ((aux_sym_6568 j + n : ℤ) : k)) := by
      simp only [sum_neg_distrib, ← mul_sum, ← sum_mul]
    rw [h3]
    linear_combination (-∑ β ∈ aux_sym_10849, α β 1) * aux_sym_9805 (k := k) hG.pos

end aux_sym_5167.AuxNs6291.AuxNs253
