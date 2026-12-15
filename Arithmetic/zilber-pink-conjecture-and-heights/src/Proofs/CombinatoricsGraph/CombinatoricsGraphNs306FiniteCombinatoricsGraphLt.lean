module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs306CoreArithmetic1216Part2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCardAbsProdPart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs306
open CombinatoricsGraphNs422

section Finite
variable {A B α β : Type*} [Fintype A] [Fintype B]

private theorem combinatorics_graph_lt_lem_822 (f : A → α) (a : A) : 0 < ComplexAnalyticNs196.card_abs_prod_le_lem fun u => f u = f a := by
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  exact div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨a, by simp⟩))
    (Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩))

private theorem combinatorics_graph_eq_lem_4794 (p : A → Prop) (q : B → Prop) :
    ComplexAnalyticNs196.card_abs_prod_le_lem (fun z : A × B => p z.1 ∧ q z.2) = ComplexAnalyticNs196.card_abs_prod_le_lem p * ComplexAnalyticNs196.card_abs_prod_le_lem q := by
  classical
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem
  rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, ← Fintype.card_prod,
    ← Finset.card_product]
  congr 3
  ext z
  simp

theorem combinatorics_graph_eq_lem_64 [Nonempty A] [Nonempty B] (f : A → α) (g : B → β) :
    ComplexAnalyticNs196.H (fun z : A × B => (f z.1, g z.2)) = ComplexAnalyticNs196.H f + ComplexAnalyticNs196.H g := by
  classical
  have h_step_hyp_42044 : ComplexAnalyticNs196.card_abs_prod_le_lem (fun _ : A => True) = 1 := by unfold ComplexAnalyticNs196.card_abs_prod_le_lem; simp
  have h_step_hyp_28960 : ComplexAnalyticNs196.card_abs_prod_le_lem (fun _ : B => True) = 1 := by unfold ComplexAnalyticNs196.card_abs_prod_le_lem; simp
  have h1 : ∀ a, ComplexAnalyticNs196.card_abs_prod_le_lem (fun z : A × B => f z.1 = a) = ComplexAnalyticNs196.card_abs_prod_le_lem (f · = a) := fun a => by
    simpa [h_step_hyp_28960] using combinatorics_graph_eq_lem_4794 (f · = a) fun _ : B => True
  have h2 : ∀ b, ComplexAnalyticNs196.card_abs_prod_le_lem (fun z : A × B => g z.2 = b) = ComplexAnalyticNs196.card_abs_prod_le_lem (g · = b) := fun b => by
    simpa [h_step_hyp_42044] using combinatorics_graph_eq_lem_4794 (fun _ : A => True) (g · = b)
  rw [ComplexAnalyticNs196.convex_measure_eq_lem_5490 fun a b => by rw [combinatorics_graph_eq_lem_4794 (f · = a) (g · = b), h1, h2]]
  unfold ComplexAnalyticNs196.H
  simp only [h1, h2]
  congr 2 <;> ext <;> simp

theorem combinatorics_graph_eq_lem_3400 {f : A → α} {g : A → β} (h : ∀ a a', f a = f a' → g a = g a')
    (e : ComplexAnalyticNs196.H f ≤ ComplexAnalyticNs196.H g) {a a' : A} (hg : g a = g a') : f a = f a' := by
  classical
  have hl : ∀ u ∈ Finset.univ,
      -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun v => g v = g u) ≤ -Real.log (ComplexAnalyticNs196.card_abs_prod_le_lem fun v => f v = f u) :=
    fun u _ => neg_le_neg (Real.log_le_log (combinatorics_graph_lt_lem_822 f u) (by
      unfold ComplexAnalyticNs196.card_abs_prod_le_lem
      refine div_le_div_of_nonneg_right
        (Nat.cast_le.2 (Finset.card_le_card fun v core_arithmetic_eq_lem_15176 => ?_)) (by simp)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176 ⊢
      exact h v u core_arithmetic_eq_lem_15176))
  have hc : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  rw [ComplexAnalyticNs196.log_card_sum_eq_lem_18, ComplexAnalyticNs196.log_card_sum_eq_lem_18, div_le_div_iff_of_pos_right hc] at e
  have hp := (Finset.sum_eq_sum_iff_of_le hl).1 (le_antisymm (Finset.sum_le_sum hl) e) a (by simp)
  have hq := Real.log_injOn_pos (combinatorics_graph_lt_lem_822 g a) (combinatorics_graph_lt_lem_822 f a) (neg_inj.1 hp)
  unfold ComplexAnalyticNs196.card_abs_prod_le_lem at hq
  rw [div_left_inj' hc.ne', Nat.cast_inj] at hq
  have hs := Finset.eq_of_subset_of_card_le (fun v core_arithmetic_eq_lem_15176 => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at core_arithmetic_eq_lem_15176 ⊢
    exact h v a core_arithmetic_eq_lem_15176) hq.le
  rw [Finset.ext_iff] at hs
  simpa [eq_comm] using (hs a').2 (by simpa using hg.symm)

end Finite

set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {Y Y' : ConvexMeasureNs106 N}

private theorem ideal_iff_lem_104 {Z : ConvexMeasureNs106 N} {J : Finset N} (IsConvexMeasureExistsPred82 : Z.ArtinGaloisNs2186 J) {x x' y y' : ConvexMeasureStruct2 N}
    (hx : coreArithmeticDef_826 J x x') (hy : coreArithmeticDef_826 J y y') : Z x y ↔ Z x' y' :=
  ⟨fun q => Z.trans' (Z.symm' (IsConvexMeasureExistsPred82 hx)) (Z.trans' q (IsConvexMeasureExistsPred82 hy)),
    fun q => Z.trans' (IsConvexMeasureExistsPred82 hx) (Z.trans' q (Z.symm' (IsConvexMeasureExistsPred82 hy)))⟩

theorem combinatorics_graph_eq_lem_6248 (I : Finset N) (ω : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (extend_2 I fun n => ω n) ω :=
  funext fun n => by simp [extend_2]

theorem combinatorics_graph_eq_lem_270 (I : Finset N) (Y : ConvexMeasureNs106 N) :
    artinGaloisDef_934 I Y =
      ComplexAnalyticNs196.H fun a : (n : I) → Fin (ConvexMeasureTypeclass.size (n : N)) => Quotient.mk Y (extend_2 I a) := by
  classical
  rw [ComplexAnalyticNs196.log_card_sum_eq_lem_18, artinGaloisDef_934, Finset.expect_eq_sum_div_card, Finset.card_univ]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.dens, ComplexAnalyticNs196.card_abs_prod_le_lem]
  push_cast
  congr 5
  ext b
  simp [Quotient.eq, Setoid.comm' Y]

theorem combinatorics_graph_eq_zero_lem_470 (I : Finset N) (h : Y ≤ Y') : artinGaloisDef_934 I Y' ≤ artinGaloisDef_934 I Y := by
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270]
  exact ComplexAnalyticNs196.convex_measure_iff_lem_152 fun a b e => Quotient.eq.2 (h (Quotient.eq.1 e))

theorem combinatorics_graph_eq_zero_lem_530 (I : Finset N) : artinGaloisDef_934 I (⊤ : ConvexMeasureNs106 N) = 0 := by
  simp [artinGaloisDef_934]

theorem combinatorics_graph_eq_lem_1228 (hY : Y.ArtinGaloisNs2186 I) (h : Y ≤ Y') (e : artinGaloisDef_934 I Y ≤ artinGaloisDef_934 I Y') : Y = Y' := by
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270] at e
  refine Setoid.ext fun x y => ⟨fun q => h q, fun q => ?_⟩
  have hx := hY (combinatorics_graph_eq_lem_6248 I x)
  have hy := hY (combinatorics_graph_eq_lem_6248 I y)
  have k := combinatorics_graph_eq_lem_3400 (fun a b q => Quotient.eq.2 (h (Quotient.eq.1 q))) e
    (Quotient.eq.2 (Y'.trans' (h hx) (Y'.trans' q (Y'.symm' (h hy)))))
  exact Y.trans' (Y.symm' hx) (Y.trans' (Quotient.eq.1 k) hy)

theorem combinatorics_graph_eq_of_disjoint_lem_6 (hd : Disjoint I I') (hY : Y.ArtinGaloisNs2186 I) (hY' : Y'.ArtinGaloisNs2186 I') :
    artinGaloisDef_934 (I ∪ I') (Y ⊓ Y') = artinGaloisDef_934 I Y + artinGaloisDef_934 I' Y' := by
  let e := Equiv.piFinsetUnion (fun n : N => Fin (ConvexMeasureTypeclass.size n)) hd
  rw [combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270, combinatorics_graph_eq_lem_270, ← combinatorics_graph_eq_lem_64,
    ← ComplexAnalyticNs196.convex_measure_eq_lem_2154 e fun c => Quotient.mk (Y ⊓ Y') (extend_2 (I ∪ I') c)]
  refine ComplexAnalyticNs196.convex_measure_eq_lem_5230 fun z z' => ?_
  have l : ∀ z, coreArithmeticDef_826 I (extend_2 I z.1) (extend_2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend_2, Equiv.piFinsetUnion_left]
  have r : ∀ z, coreArithmeticDef_826 I' (extend_2 I' z.2) (extend_2 (I ∪ I') (e z)) := fun ⟨a, b⟩ =>
    funext fun n => by simp [e, extend_2, Equiv.piFinsetUnion_right]
  simp only [Function.comp_apply, Prod.mk.injEq, Quotient.eq]
  exact and_congr (ideal_iff_lem_104 hY (l z) (l z')) (ideal_iff_lem_104 hY' (r z) (r z'))

theorem combinatorics_graph_eq_lem_4932 (h : I ⊆ I') (hY : Y.ArtinGaloisNs2186 I) : artinGaloisDef_934 I' Y = artinGaloisDef_934 I Y := by
  have := combinatorics_graph_eq_of_disjoint_lem_6 Finset.disjoint_sdiff hY (le_top : coreArithmeticDef_826 (I' \ I) ≤ ⊤)
  rwa [Finset.union_sdiff_of_subset h, inf_top_eq, combinatorics_graph_eq_zero_lem_530, add_zero] at this

end PlacedTensorLiouville.CombinatoricsGraphNs306
