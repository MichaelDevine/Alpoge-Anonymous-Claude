module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiFlatConvexMeasureEq
public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2722TendstoLogLePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2722ContEq252Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
open Flat (PolynomialRingsNs1990)
open CoreArithmeticNs2722
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem combinatorics_graph_eq_lem_4580 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases core_arithmetic_eq_lem_15176 : v ∈ S <;> simp [core_arithmetic_eq_lem_15176, h]

theorem combinatorics_graph_eq_lem_3722 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → EuclideanPlaneR2) (q : V) :
    F.val (core_arithmetic_eq_lem_4396 T y) + ((PolynomialRingsNs1990 fun v : (insert q S : Finset V) => y v) - PolynomialRingsNs1990 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2098 {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if core_arithmetic_eq_lem_15176 : v ∈ S then ⟨v, core_arithmetic_eq_lem_15176⟩ else ⟨u, hu⟩
  have hh : ∀ v (core_arithmetic_eq_lem_15176 : v ∈ S), h v = ⟨v, core_arithmetic_eq_lem_15176⟩ := fun v core_arithmetic_eq_lem_15176 => by simp [h, core_arithmetic_eq_lem_15176]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := log_card_le_lem_74 F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.tensor_liouville_eq_lem_158 (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.convex_measure_eq_lem_3028, F.convex_measure_eq_lem_3028] at key
  refine (add_le_add (F.tensor_liouville_le_of_prod_lem Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact combinatorics_graph_eq_lem_4580 hS fun v core_arithmetic_eq_lem_15176 => by rw [hh v core_arithmetic_eq_lem_15176]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = coreArithmeticDef_2770 (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (TensorRestricts.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, coreArithmeticDef_448, coreArithmeticDef_2098, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (combinatorics_graph_eq_lem_4580 hS fun v core_arithmetic_eq_lem_15176 => by rw [hh v core_arithmetic_eq_lem_15176]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, coreArithmeticDef_448, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end PlacedTensorLiouville.LiouvilleMeasureExtraction
