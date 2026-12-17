module

public import Proofs.Convex.ConvexPolyFilter
public import Proofs.Convex.ConvexMeasureIntegralEq
import Proofs.Topology.TendstoNhdsFilterLe5
import Proofs.Topology.ContinuousLogFinset

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
open Flat (aux_sym_9435)
open AuxNs4664
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

omit [∀ v, Fintype (X v)] in
private theorem eq_of_finset_lem_317 {T : (∀ v, X v) → ℚ} {S : Finset V}
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {x x' : ∀ v, X v} (h : ∀ v ∈ S, x v = x' v) :
    T x = T x' := by
  have key : ∀ D : Finset V, Disjoint D S → T (D.piecewise x' x) = T x := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert v D aux_sym_6589 ih =>
      intro hD
      rw [disjoint_insert_left] at hD
      rw [piecewise_insert, hS v hD.1, ih hD.2]
  rw [← key Sᶜ disjoint_compl_left]
  congr 1
  funext v
  by_cases aux_sym_6589 : v ∈ S
  · rw [piecewise_eq_of_notMem _ _ _ (by simpa using aux_sym_6589), h v aux_sym_6589]
  · rw [piecewise_eq_of_mem _ _ _ (by simpa using aux_sym_6589)]

theorem log_finset_le_lem_30 (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [MulAction G I]
    [MulAction.IsPretransitive G I] (ρ : ∀ v, G →* Equiv.Perm (X v)) (T : (∀ v, X v) → ℚ) (h0 : T ≠ 0)
    (hT : ∀ g x, T (fun v => ρ v g (x v)) = T x) (S : Finset V)
    (hS : ∀ v ∉ S, ∀ x a, T (Function.update x v a) = T x) {u : V} (hu : u ∈ S) (c : ∀ v, X v → I)
    (hc : ∀ g x, c u (ρ u g x) = g • c u x) (y : V → AuxNs119) (q : V) :
    F.val (aux_sym_2072 T y) + ((aux_sym_9435 fun v : (insert q S : Finset V) => y v) - aux_sym_9435 fun v : S => y v) *
      Real.log (Fintype.card I) ≤ F.val (aux_sym_2072 (finsetDef_320 {u} q c T) y) := by
  obtain ⟨x₀, -⟩ := Function.ne_iff.1 h0
  have : Nonempty I := ⟨c u (x₀ u)⟩
  have : Nonempty S := ⟨⟨u, hu⟩⟩
  have : Nonempty (insert q S : Finset V) := ⟨⟨q, mem_insert_self ..⟩⟩
  let h : V → S := fun v => if aux_sym_6589 : v ∈ S then ⟨v, aux_sym_6589⟩ else ⟨u, hu⟩
  have hh : ∀ v (aux_sym_6589 : v ∈ S), h v = ⟨v, aux_sym_6589⟩ := fun v aux_sym_6589 => dite_eq_left aux_sym_6589
  let c' : (∀ v, X v) → I := fun x => c u (x u)
  have hG : AuxNs3684 G (push h T) ⟨u, hu⟩ c' :=
    fun g => ⟨fun _ x v => ρ v g (x v), fun z => hT g fun v => z (h v) v, fun x => hc g (x u)⟩
  have core := log_card_le_lem_31 F (aux_ne_zero_lem_129 h0 h) hG (fun v => y v) (y q)
  have before : F.val (aux_sym_2072 T y) ≤ F.val (aux_sym_2072 (push h T) fun v : S => y v) := by
    refine F.le_of_prod_lem_5 (X := fun _ : S => ∀ v, X v) Subtype.val T (push h T) (fun _ _ => 1)
      (fun s a => Function.update x₀ s a) (fun z => ?_) y
    rw [prod_const_one, one_mul]
    refine eq_of_finset_lem_317 hS fun v aux_sym_6589 => ?_
    rw [hh v aux_sym_6589]
    exact (Function.update_self ..).symm
  have after : F.val (aux_sym_2072 (optionDef_22 (push h T) ⟨u, hu⟩ c') (optionDef_142 (y q) fun v : S => y v)) ≤
      F.val (aux_sym_2072 (finsetDef_320 {u} q c T) y) := by
    have hy : (optionDef_142 (y q) fun v : S => y v) = y ∘ fun o : Option S => o.elim q Subtype.val := by
      ext (_ | v) <;> rfl
    rw [hy, ← F.push']
    refine F.aux_sym_81 (AuxNs451.sub' (fun v a => ((a (some (h v))).1 v, (a none).2)) fun z => ?_) y
    simp only [push, optionDef_22, finsetDef_320, mem_singleton, forall_eq, Option.elim, hh u hu, c']
    exact if_congr Iff.rfl (eq_of_finset_lem_317 hS fun v aux_sym_6589 => by rw [hh v aux_sym_6589]) rfl
  have hg : F.g (optionDef_142 (y q) fun v : S => y v) = F.g fun v : (insert q S : Finset V) => y v :=
    F.aux_eq_lem_2826 (by ext b; simp [Option.exists])
  rw [← F.aux_eq_lem_6618, ← F.aux_eq_lem_6618, ← hg]
  linarith

end aux_sym_4249.AuxNs65
