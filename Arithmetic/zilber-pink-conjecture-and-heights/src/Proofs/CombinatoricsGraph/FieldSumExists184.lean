module
public import Proofs.CoreArithmetic.FieldZmod370
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72ConvexMeasureNe

@[expose] public section

noncomputable section
open scoped BigOperators
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville MatrixLinearNs370

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

namespace CombinatoricsGraphNs674

theorem sum_exists_lem_184 {ι : Type} (s : Finset ι) (A : ι → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ j ∈ s, A j ω) ≤ ∑ j ∈ s, card_abs_prod_le_lem (A j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty]
    exact (ConvexMeasureNs72.abs_eq_zero_lem_78 fun ω ⟨j, hj, _⟩ => by simp at hj).le
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    refine (ConvexMeasureNs72.convex_measure_le_lem_1206 (A := fun ω => ∃ j ∈ insert a s, A j ω) (B := A a)
      (C := fun ω => ∃ j ∈ s, A j ω) ?_).trans (add_le_add le_rfl ih)
    intro ω h1 h2 h3
    obtain ⟨j, hj, hA⟩ := h3
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact h1 hA
    · exact h2 ⟨j, hj, hA⟩

theorem convex_measure_eq_lem_5760 {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X) (j : D) :
    MatrixLinearNs1134 (fun ω => X ω j) :=
  ((convex_measure_iff_lem_316 (E := fun (j : D) (ω : towerBound) => X ω j)).1 hX).1 j

theorem abs_le_lem_2424 (b : Module.Basis D ℤ O) {t : O} {B : ℕ} (h : coreArithmeticDef_548 b t ≤ B) (j : D) :
    |((b.repr t j : ℤ) : ℝ)| ≤ B := by
  have h1 : (b.repr t j).natAbs ≤ B :=
    (Finset.le_sup (f := fun j => (b.repr t j).natAbs) (Finset.mem_univ j)).trans h
  have h2 : |b.repr t j| ≤ (B : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1
  exact_mod_cast h2

theorem combinatorics_graph_eq_of_zmod_lem_144 (b : Module.Basis D ℤ O) {q : ℕ} (x : convexMeasureDef_696 D q) (t : O)
    (h : ∀ j, (((x j + ((b.repr t j : ℤ) : ZMod q)).val : ℕ) : ℤ) = (x j).val + b.repr t j) :
    core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b x t) = core_arithmetic_iff_lem_206 b x + t := by
  have ht : t = ∑ j, b.repr t j • b j := (b.sum_repr t).symm
  conv_rhs => rw [ht]
  simp only [core_arithmetic_iff_lem_206, coreArithmeticDef_818, zmodDef_370, Pi.add_apply, h, add_smul, Finset.sum_add_distrib]

end CombinatoricsGraphNs674

open CombinatoricsGraphNs674 in
theorem card_ne_lem_10 (b : Module.Basis D ℤ O) {q : ℕ} [NeZero q] {X : towerBound → convexMeasureDef_696 D q} (hX : MatrixLinearNs1134 X)
    {t : towerBound → O} (ht : Indep X t) {B : ℕ} (hB : ∀ ω, coreArithmeticDef_548 b (t ω) ≤ B) :
    card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (X ω) (t ω)) ≠ core_arithmetic_iff_lem_206 b (X ω) + t ω) ≤ Fintype.card D * B / q := by
  have h_eq_hyp_636 : ∀ j, card_abs_prod_le_lem (fun ω => (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠
      (X ω j).val + b.repr (t ω) j) ≤ B / q := fun j =>
    ConvexMeasureNs72.convex_measure_ne_lem_50 (X := fun ω => X ω j) (V := fun ω => b.repr (t ω) j) (convex_measure_eq_lem_5760 hX j)
      (ht.mono (fun ω ω' h => congrFun h j) (fun ω ω' h => by rw [h]))
      (fun ω => abs_le_lem_2424 b (hB ω) j)
  calc card_abs_prod_le_lem _ ≤ card_abs_prod_le_lem (fun ω => ∃ j ∈ (Finset.univ : Finset D),
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) := by
        refine ConvexMeasureNs72.convex_measure_iff_lem_124 fun ω hω => ?_
        by_contra hc
        push_neg at hc
        exact hω (combinatorics_graph_eq_of_zmod_lem_144 b (X ω) (t ω) fun j => hc j (Finset.mem_univ j))
    _ ≤ ∑ j ∈ (Finset.univ : Finset D), card_abs_prod_le_lem (fun ω =>
        (((X ω j + ((b.repr (t ω) j : ℤ) : ZMod q)).val : ℕ) : ℤ) ≠ (X ω j).val + b.repr (t ω) j) :=
      sum_exists_lem_184 _ _
    _ ≤ ∑ _j ∈ (Finset.univ : Finset D), ((B : ℝ) / q) := Finset.sum_le_sum fun j _ => h_eq_hyp_636 j
    _ = Fintype.card D * B / q := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]

end AnalyticZeroFree.Field
