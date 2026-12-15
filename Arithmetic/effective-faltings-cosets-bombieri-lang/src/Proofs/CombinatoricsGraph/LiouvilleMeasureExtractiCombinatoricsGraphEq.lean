module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiFlatConvexMeasureEq
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs2722TendstoLogLe
import Proofs.CoreArithmetic.CoreArithmeticNs2722ContEq252

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
open CoreArithmeticNs2722
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem combinatorics_graph_eq_lem_4580 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D core_arithmetic_eq_lem_15176 ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases core_arithmetic_eq_lem_15176 : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using core_arithmetic_eq_lem_15176), h v core_arithmetic_eq_lem_15176]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using core_arithmetic_eq_lem_15176)]

theorem combinatorics_graph_eq_lem_3722 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlaneR2) (q : V) :
    F.val (core_arithmetic_eq_lem_4396 T y) + ((PolynomialRingsNs1990 fun v : (insert q S : Finset V) => y v) - PolynomialRingsNs1990 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2098 {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if core_arithmetic_eq_lem_15176 : v ∈ S then ⟨v, core_arithmetic_eq_lem_15176⟩ else ⟨u, hu⟩
  have hh : ∀ v (core_arithmetic_eq_lem_15176 : v ∈ S), h v = ⟨v, core_arithmetic_eq_lem_15176⟩ := fun v core_arithmetic_eq_lem_15176 => dite_eq_left core_arithmetic_eq_lem_15176
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : ConvexMeasureNs1152 G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := log_card_le_lem_74 F (core_arithmetic_ne_zero_lem_100 h0 h) hG (fun v => y v) (y q)
  have before : F.val (core_arithmetic_eq_lem_4396 T y) ≤ F.val (core_arithmetic_eq_lem_4396 (push h T) fun v : S => y v) := by
    refine F.tensor_liouville_le_of_prod_lem (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine combinatorics_graph_eq_lem_4580 hS fun v core_arithmetic_eq_lem_15176 => ?_
    rw [hh v core_arithmetic_eq_lem_15176]
    exact (Function.update_self ..).symm
  have after : F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_448 (push h T) ⟨u, hu⟩ c') (coreArithmeticDef_2770 (y q) fun v : S => y v)) ≤
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2098 {u} q c T) y) := by
    have hy : (coreArithmeticDef_2770 (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, coreArithmeticDef_448, coreArithmeticDef_2098, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (combinatorics_graph_eq_lem_4580 hS fun v core_arithmetic_eq_lem_15176 => by rw [hh v core_arithmetic_eq_lem_15176]) rfl
  have hg : F.g (coreArithmeticDef_2770 (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.tensor_liouville_eq_lem_158 (by ext b; simp [Option.exists])
  rw [← F.convex_measure_eq_lem_3028, ← F.convex_measure_eq_lem_3028, ← hg]
  linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction
