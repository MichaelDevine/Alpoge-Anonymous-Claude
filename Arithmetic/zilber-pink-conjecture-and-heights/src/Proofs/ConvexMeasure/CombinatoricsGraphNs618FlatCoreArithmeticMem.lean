module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart50
public import Proofs.CoreArithmetic.CoreArithmeticNs856CoreArithmetic840
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree.Cone.Order
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370.ConvexMeasureNs878

section Flat
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X}

theorem core_arithmetic_mem_lem_690 (h : CoreArithmeticNs488 𝒦) {σ : Type} {s : Finset σ} {u : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  have key : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦 := by
    intro l
    induction l with
    | nil => intro _; exact h.zero
    | cons x l ih =>
      intro hl
      exact h.box _ (hl x (List.mem_cons_self ..)) _ (ih fun i hi => hl i (List.mem_cons_of_mem _ hi))
  exact key s.toList fun i hi => hu i (Finset.mem_toList.1 hi)

theorem combinatorics_graph_eq_lem_1084 (h : CoreArithmeticNs488 𝒦) {g : ℕ → X} (n : ℕ) (hg : ∀ i, i ≤ n → g i ∈ 𝒦) :
    core_arithmetic_prop_lem_1546 (Finset.range (n + 1)) g = g 0 ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range n) fun m => g (m + 1) := by
  induction n with
  | zero => simp [core_arithmetic_prop_lem_1546]
  | succ n ih =>
    have hB : core_arithmetic_prop_lem_1546 (Finset.range n) (fun m => g (m + 1)) ∈ 𝒦 :=
      core_arithmetic_mem_lem_690 h fun i hi => hg _ (by simp at hi; omega)
    have h0 := hg 0 (by omega)
    have hn := hg (n + 1) le_rfl
    rw [Finset.range_add_one, convex_measure_eq_lem_5106 h (by simp) fun i hi => hg i (by simp at hi; omega),
      ih fun i hi => hg i (by omega), Finset.range_add_one,
      convex_measure_eq_lem_5106 h (by simp) fun i hi => hg _ (by simp at hi; omega), ← h.convex_measure_eq_lem_18 hn h0 hB, convex_measure_eq_lem_5090 (g (n + 1)) (g 0),
      h.convex_measure_eq_lem_18 h0 hn hB]

theorem convex_measure_eq_lem_6304 (h : CoreArithmeticNs488 𝒦) {ι κ : Type} [DecidableEq ι] (s : Finset ι) (t : Finset κ)
    {f : ι → κ → X} (hf : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦) :
    (core_arithmetic_prop_lem_1546 s fun i => core_arithmetic_prop_lem_1546 t (f i)) = core_arithmetic_prop_lem_1546 t fun j => core_arithmetic_prop_lem_1546 s fun i => f i j := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [core_arithmetic_prop_lem_1546, Finset.toList_empty, List.map_nil, List.foldr_nil]
    exact (ConvexMeasureNs878.convex_measure_eq_zero_lem_176 fun _ _ => rfl).symm
  | insert a s ha ih =>
    have hf' : ∀ i ∈ s, ∀ j ∈ t, f i j ∈ 𝒦 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ha' := hf a (Finset.mem_insert_self a s)
    rw [convex_measure_eq_lem_5106 h ha fun i hi => core_arithmetic_mem_lem_690 h fun j hj => hf i hi j hj, ih hf',
      ConvexMeasureNs878.convex_measure_eq_lem_5844 h ha' fun j hj => core_arithmetic_mem_lem_690 h fun i hi => hf' i hi j hj]
    exact MatrixLinearNs370.convex_measure_eq_lem_5068 fun j hj => (convex_measure_eq_lem_5106 h ha fun i hi => hf i hi j hj).symm

end Flat

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {n : ℕ}

theorem core_arithmetic_mem_lem_1000 {A B : towerBound → ZMod (p ^ n)} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A B)) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ x, Cone (S.complex_analytic_eq_lem_98 n A) x → x ∈ ℒ) ∧ ∀ x, Cone (S.complex_analytic_eq_lem_98 n B) x → x ∈ ℒ := by
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (MatrixLinearNs1134.matrix_linear_exists_lem_356 h)
  exact ⟨ℒ, h_step_hyp_57356, fun x hx => hmem 0 x hx, fun x hx => hmem 1 x hx⟩

theorem convex_measure_eq_lem_528 {κ : ZMod (p ^ n)} {x x' y y' : ConvexMeasureNs1340 W n} (hx : ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (x E))
    (hx' : ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (x' E)) (hy : ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (y E))
    (hy' : ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (y' E)) (h : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x y) (h' : CoreArithmeticNs2898.PolynomialRingsNs1658 κ x' y') :
    CoreArithmeticNs2898.PolynomialRingsNs1658 κ (fun E => x E ⊞₂ x' E) fun E => y E ⊞₂ y' E := by
  intro E E' hE
  have hK := CoreArithmeticNs2898.combinatorics_graph_eq_of_zmod_lem_14 hE κ
  obtain ⟨ℒ, h_step_hyp_57356, h₁, h₂⟩ := core_arithmetic_mem_lem_1000 S hK
  obtain ⟨ℒ', h_step_hyp_19714, h₁', h₂'⟩ := core_arithmetic_mem_lem_1000 S hE
  have hA := hK.computable_eq_lem_10
  have hB := hE.computable_eq_lem_10
  have hC := hE.snd
  simp only
  rw [ConvexMeasureNs878.CoreArithmeticNs488.convex_measure_eq_lem_4402 h_step_hyp_57356 (h₁ _ (hx _ hA)) (h₁ _ (hx' _ hA)) (h₂ _ (hy _ hC)) (h₂ _ (hy' _ hC)), h E E' hE, h' E E' hE,
    ConvexMeasureNs878.CoreArithmeticNs488.convex_measure_eq_lem_4402 h_step_hyp_19714 (h₁' _ (hx _ hB)) (h₂' _ (hy _ hC)) (h₁' _ (hx' _ hB)) (h₂' _ (hy' _ hC))]

theorem convex_measure_eq_of_zmod_lem_496 {κ : ZMod (p ^ n)} {ι : Type} [DecidableEq ι] (s : Finset ι) {x y : ι → ConvexMeasureNs1340 W n}
    (hx : ∀ i ∈ s, ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (x i E)) (hy : ∀ i ∈ s, ∀ E, MatrixLinearNs1134 E → Cone (S.complex_analytic_eq_lem_98 n E) (y i E))
    (h : ∀ i ∈ s, CoreArithmeticNs2898.PolynomialRingsNs1658 κ (x i) (y i)) :
    CoreArithmeticNs2898.PolynomialRingsNs1658 κ (fun E => core_arithmetic_prop_lem_1546 s fun i => x i E) fun E => core_arithmetic_prop_lem_1546 s fun i => y i E := by
  induction s using Finset.induction_on with
  | empty => intro E E' _; simp [core_arithmetic_prop_lem_1546]
  | insert a s ha ih =>
    have hx₁ := fun i (hi : i ∈ s) => hx i (Finset.mem_insert_of_mem hi)
    have hy₁ := fun i (hi : i ∈ s) => hy i (Finset.mem_insert_of_mem hi)
    refine CoreArithmeticNs2898.PolynomialRingsNs1658.congr (convex_measure_eq_lem_528 S (hx a (Finset.mem_insert_self a s)) (fun E hE => core_arithmetic_mem_lem_690
      (S.abs_prop_lem_10 hE).1 fun i hi => hx₁ i hi E hE) (hy a (Finset.mem_insert_self a s)) (fun E hE => core_arithmetic_mem_lem_690
      (S.abs_prop_lem_10 hE).1 fun i hi => hy₁ i hi E hE) (h a (Finset.mem_insert_self a s))
      (ih hx₁ hy₁ fun i hi => h i (Finset.mem_insert_of_mem hi))) ?_ ?_
    · intro E hE
      exact convex_measure_eq_lem_5106 (S.abs_prop_lem_10 hE).1 ha fun i hi => hx i hi E hE
    · intro E hE
      exact convex_measure_eq_lem_5106 (S.abs_prop_lem_10 hE).1 ha fun i hi => hy i hi E hE

end AnalyticZeroFree.Cone.Order
