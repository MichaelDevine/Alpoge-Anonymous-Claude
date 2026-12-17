module

public import Proofs.Convex.ConvexPolyFilter
public import Proofs.Convex.ConvexMeasureIntegralEq2
import Proofs.Topology.TendstoNhdsFilterLe22
import Proofs.Topology.ContinuousLogFinset2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
open AuxNs4664
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_finset_lem_317 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v}
    (h : ∀ v ∈ S, x v = x' v) : T x = T x' := by
  have key (D : Finset V) : Disjoint D S → T (D.piecewise x' x) = T x := by
    induction D using Finset.induction_on with
    | empty => simp
    | insert a D _ ih =>
      rw [disjoint_insert_left, piecewise_insert]; exact fun hD => (hS a hD.1 _ _).trans (ih hD.2)
  rw [← key Sᶜ disjoint_compl_left]
  congr 1 with v; by_cases aux_sym_6589 : v ∈ S <;> simp [aux_sym_6589, h]

theorem log_finset_le_lem_30 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ)
    (h0 : T ≠ 0) (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S)
    (c : ∀ v, X v → I) (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → AuxNs119) (q : V) :
    F.val (aux_sym_2072 T y) + ((aux_sym_9435 fun v : (insert q S : Finset V) => y v) - aux_sym_9435 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (aux_sym_2072 (finsetDef_320 {u} q c T) y) := by
  obtain ⟨x₀, hx₀⟩ : ∃ x, T x ≠ 0 := by by_contra! e; exact h0 (funext e)
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self q S⟩⟩
  let h : V → S := fun v => if aux_sym_6589 : v ∈ S then ⟨v, aux_sym_6589⟩ else ⟨u, hu⟩
  have hh : ∀ v (aux_sym_6589 : v ∈ S), h v = ⟨v, aux_sym_6589⟩ := fun v aux_sym_6589 => by simp [h, aux_sym_6589]
  have hT' : push h T ≠ 0 := fun e => hx₀ (congrFun e fun _ => x₀)
  have key := log_card_le_lem_31 F hT' (u := ⟨u, hu⟩) (c := fun x => c u (x u))
    (fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g _, fun a => hc g (a u)⟩)
    (fun s : S => y s) (y q)
  rw [F.aux_eq_lem_2826 (y' := fun v : (insert q S : Finset V) => y v)
    (by ext; simp [Option.exists, or_and_right, exists_or]), F.aux_eq_lem_6618, F.aux_eq_lem_6618] at key
  refine (add_le_add (F.le_of_prod_lem_5 Subtype.val T (push h T) (fun _ _ => 1)
    (fun s => Function.update x₀ s) (fun z => by
      rw [prod_const_one, one_mul]; exact eq_of_finset_lem_317 hS fun v aux_sym_6589 => by rw [hh v aux_sym_6589]; simp) y)
    le_rfl).trans (key.trans ?_)
  let k : Option S → V := fun o => o.elim q Subtype.val
  have hk : y ∘ k = optionDef_142 (y q) fun s : S => y s := funext fun o => by cases o <;> rfl
  rw [← hk, ← F.push' k]
  refine F.mono _ _ y (AuxNs451.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun x => ?_) ?_
  · simp only [push, optionDef_22, finsetDef_320, mem_singleton, forall_eq, hh u hu, k, Option.elim]
    exact if_congr Iff.rfl (eq_of_finset_lem_317 hS fun v aux_sym_6589 => by rw [hh v aux_sym_6589]) rfl
  · refine fun e => hx₀ ?_
    simpa [push, optionDef_22, k] using congrFun e fun _ _ => (x₀, c u (x₀ u))

end aux_sym_4249.AuxNs65
