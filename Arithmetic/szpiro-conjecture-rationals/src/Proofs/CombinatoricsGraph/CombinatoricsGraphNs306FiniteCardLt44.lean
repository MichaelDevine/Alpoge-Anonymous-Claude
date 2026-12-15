module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306CoreArithmetic1216
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProd

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs306
open CombinatoricsGraphNs422

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem card_lt_lem_44 {p : A → Prop} {a : A} (h : p a) : 0 < ComplexAnalyticNs196.card_abs_prod_le_lem p := by
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simpa using h⟩)) ?_
  exact Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)

private theorem combinatorics_graph_lt_lem_822 (f : A → α) (a : A) : 0 < ComplexAnalyticNs196.card_abs_prod_le_lem fun u => f u = f a := card_lt_lem_44 (a := a) rfl

private theorem combinatorics_graph_eq_lem_4794 (p : A → Prop) (q : B → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun z : A × B => p z.1 ∧ q z.2) = ComplexAnalyticNs196.card_abs_prod_le_lem p * ComplexAnalyticNs196.card_abs_prod_le_lem q := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [div_mul_div_comm, Fintype.card_prod, ← Nat.cast_mul, ← Nat.cast_mul, ← Finset.card_product]
  congr 3
  ext z
  simp

theorem combinatorics_graph_eq_lem_64 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    ComplexAnalyticNs196.H (fun z : A × B => (f z.1, g z.2)) = ComplexAnalyticNs196.H f + ComplexAnalyticNs196.H g := by
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have matrix_linear_exists_lem_288 : ∀ z : A × B, -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun z' : A × B => (f z'.1, g z'.2) = (f z.1, g z.2)) =
      -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun a => f a = f z.1) + -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun b => g b = g z.2) := fun z => by
    simp only [Prod.mk.injEq]
    rw [combinatorics_graph_eq_lem_4794 (fun a => f a = f z.1) fun b => g b = g z.2,
      Real.log_mul (combinatorics_graph_lt_lem_822 f _).ne' (combinatorics_graph_lt_lem_822 g _).ne', neg_add]
  rw [ComplexAnalyticNs196.log_card_sum_eq_lem_18, ComplexAnalyticNs196.log_card_sum_eq_lem_18 f, ComplexAnalyticNs196.log_card_sum_eq_lem_18 g]
  simp only [matrix_linear_exists_lem_288, Finset.sum_add_distrib, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul, ← Finset.mul_sum]
  field_simp

theorem combinatorics_graph_eq_lem_3400 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a') (e : ComplexAnalyticNs196.H f ≤ ComplexAnalyticNs196.H g)
    {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have hsub : ∀ b, (Finset.univ.filter fun u => f u = f b) ⊆ Finset.univ.filter fun u => g u = g b :=
    fun b u hu => by simpa using h u b (by simpa using hu)
  have hpr : ∀ b, (ComplexAnalyticNs196.card_abs_prod_le_lem fun u => f u = f b) ≤ ComplexAnalyticNs196.card_abs_prod_le_lem fun u => g u = g b := fun b => by
    unfold ComplexAnalyticNs196.card_abs_prod_le_lem
    refine div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) hA.le
    convert Finset.card_le_card (hsub b)
  have hle : ∀ b ∈ Finset.univ, -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun u => g u = g b) ≤ -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun u => f u = f b) :=
    fun b _ => neg_le_neg (Real.log_le_log (combinatorics_graph_lt_lem_822 f b) (hpr b))
  rw [ComplexAnalyticNs196.log_card_sum_eq_lem_18, ComplexAnalyticNs196.log_card_sum_eq_lem_18, div_le_div_iff_of_pos_right hA] at e
  have heq := (Finset.sum_eq_sum_iff_of_le hle).1 (le_antisymm (Finset.sum_le_sum hle) e) a' (Finset.mem_univ _)
  have hcard := Real.log_injOn_pos (combinatorics_graph_lt_lem_822 g a') (combinatorics_graph_lt_lem_822 f a') (neg_injective heq)
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem at hcard
  rw [div_left_inj' hA.ne', Nat.cast_inj] at hcard
  have h_closed_hyp_32 := Finset.eq_of_subset_of_card_le (hsub a') (by convert hcard.le)
  have : a ∈ Finset.univ.filter fun u => f u = f a' := by rw [h_closed_hyp_32]; simpa using hg
  simpa using this

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {Y Y' : ConvexMeasureNs106 N}

theorem combinatorics_graph_eq_lem_6248 (I : Finset N) (ω : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (extend_2 I fun n => ω n) ω :=
  combinatorics_graph_iff_lem_488.2 fun n hn => by simp [extend_2, hn]

theorem combinatorics_graph_eq_lem_270 (I : Finset N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 I Y = ComplexAnalyticNs196.H fun a : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) => Quotient.mk Y (extend_2 I a) := by
  rw [artinGaloisDef_934, ComplexAnalyticNs196.log_card_sum_eq_lem_18, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.nnratCast_dens, ComplexAnalyticNs196.card_abs_prod_le_lem]
  congr 5
  ext b
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
  exact ⟨Y.symm', Y.symm'⟩

theorem combinatorics_graph_eq_zero_lem_470 (I : Finset N) (h : Y ≤ Y') : artinGaloisDef_934 I Y' ≤ artinGaloisDef_934 I Y := by
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270]
  exact ComplexAnalyticNs196.convex_measure_iff_lem_152 fun _ _ e => Quotient.sound (h (Quotient.exact e))

theorem combinatorics_graph_eq_zero_lem_530 (I : Finset N) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 N) = 0 := by
  rw [artinGaloisDef_934]
  exact Finset.expect_eq_zero fun a _ => by simp

theorem combinatorics_graph_eq_lem_1228 (hY : Y.ArtinGaloisNs2186 I) (h : Y ≤ Y') (e : artinGaloisDef_934 I Y ≤ artinGaloisDef_934 I Y') : Y = Y' := by
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270] at e
  refine le_antisymm h fun a b hab => ?_
  have ha := hY (combinatorics_graph_eq_lem_6248 I a)
  have hb := hY (combinatorics_graph_eq_lem_6248 I b)
  have key := combinatorics_graph_eq_lem_3400 (fun _ _ e => Quotient.sound (h (Quotient.exact e))) e
    (a := fun n => a n) (a' := fun n => b n) (Quotient.sound (Y'.trans (h ha) (Y'.trans hab (Y'.symm (h hb)))))
  exact Y.trans (Y.symm ha) (Y.trans (Quotient.exact key) hb)

theorem combinatorics_graph_eq_of_disjoint_lem_6 (hd : Disjoint I I') (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I') :
    artinGaloisDef_934 (I ∪ I') (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (ConvexMeasureTypeclass.size n)) hd
  have left : ∀ z, Y (extend_2 (I ∪ I') (e z)) (extend_2 I z.1) := fun z => hY (combinatorics_graph_iff_lem_488.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_left _ hn
    rw [extend_2, extend_2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_left _ hd hn hn')
  have right : ∀ z, Y' (extend_2 (I ∪ I') (e z)) (extend_2 I' z.2) := fun z => hY' (combinatorics_graph_iff_lem_488.2 fun n hn => by
    have hn' : n ∈ I ∪ I' := Finset.mem_union_right _ hn
    rw [extend_2, extend_2, dite_eq_left hn, dite_eq_left hn']
    exact Equiv.piFinsetUnion_right _ hd hn hn')
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270, ← combinatorics_graph_eq_lem_64, ← ComplexAnalyticNs196.convex_measure_eq_lem_2154 e]
  refine ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun z z' => ?_
  simp only [Prod.mk.injEq, Function.comp_apply, Quotient.eq]
  exact ⟨fun h => ⟨Y.trans (left z) (Y.trans h.1 (Y.symm (left z'))),
      Y'.trans (right z) (Y'.trans h.2 (Y'.symm (right z')))⟩,
    fun h => ⟨Y.trans (Y.symm (left z)) (Y.trans h.1 (left z')),
      Y'.trans (Y'.symm (right z)) (Y'.trans h.2 (right z'))⟩⟩

theorem combinatorics_graph_eq_lem_4932 (h : I ⊆ I') (hY : Y.ArtinGaloisNs2186 I) : artinGaloisDef_934 I' Y = artinGaloisDef_934 I Y := by
  have := combinatorics_graph_eq_of_disjoint_lem_6 (I' := I' \ I) (Y' := ⊤) Finset.disjoint_sdiff hY le_top
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, combinatorics_graph_eq_zero_lem_530, add_zero] at this

end PlacedTensorLiouville.CombinatoricsGraphNs306
