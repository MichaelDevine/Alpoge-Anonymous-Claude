module

public import Proofs.Topology.FilterExpLog11

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
  {U : (∀ v, Z v) → ℚ}

def AuxNs2690 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : AuxNs453 V, AuxNs2333 w.aux_sym_4751 T

namespace AuxNs2690

theorem aux_sym_4751 (z : AuxNs453 V) : AuxNs2690 z.aux_sym_4751 := ⟨z, AuxNs2818.aux_sym_169 _, AuxNs2818.aux_sym_169 _⟩

theorem congr (h : AuxNs2690 S) (e : AuxNs2333 S T) : AuxNs2690 T :=
  let ⟨w, h₁, h₂⟩ := h; ⟨w, h₁.trans e.1, e.2.trans h₂⟩

theorem aux_sym_356 (h : AuxNs2690 T) : T ≠ 0 :=
  let ⟨w, h₁, _⟩ := h; h₁.aux_sym_81.aux_sym_356 w.aux_ne_zero_lem_1179

theorem aux_decl_440 (h : AuxNs2690 T) : Integral T := let ⟨w, _, h₂⟩ := h; h₂.aux_decl_440 w.aux_decl_440

private theorem aux_sym_112 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    AuxNs2690 (aux_decl_529 (X := fun i _ => Fin (n i + 1)) fun i => finset_aux (S i)) := by
  let e := Fintype.equivFin ι
  refine ⟨⟨_, S ∘ e.symm, n ∘ e.symm⟩, AuxNs2333.aux_lem_132
    (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e.symm) fun x => ?_⟩
  exact Fintype.prod_equiv e.symm _ _ fun j => by simp

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type}
    [∀ i v, Fintype (X i v)] {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, AuxNs2690 (T i)) :
    AuxNs2690 (aux_decl_529 T) := by
  choose w hw using h
  refine ((aux_sym_112 (fun p : Σ i, Fin (w i).m => (w p.1).S p.2) fun p => (w p.1).n p.2).congr
    (AuxNs2333.aux_lem_132 (fun _ => Equiv.piCurry fun i j => Fin ((w i).n j + 1)) fun _ => ?_)).congr
    ⟨AuxNs2818.aux_decl_529 fun i => (hw i).1, AuxNs2818.aux_decl_529 fun i => (hw i).2⟩
  exact Fintype.prod_sigma _

protected theorem aux_sym_9569 (h : AuxNs2690 T) (n : ℕ) : AuxNs2690 (aux_sym_9569 n T) :=
  AuxNs2690.aux_decl_529 fun _ => h

protected theorem aux_sym_6806 (hS : AuxNs2690 S) (hT : AuxNs2690 T) : AuxNs2690 (aux_sym_6806 S T) := by
  letI : ∀ b v, Fintype (cond b (X v) (Y v)) := fun b v => by
    cases b <;> dsimp only [cond] <;> infer_instance
  refine (AuxNs2690.aux_decl_529 (X := fun b v => cond b (X v) (Y v))
    (T := fun b => match b with | true => S | false => T) fun b => b.rec hT hS).congr
    ⟨AuxNs2818.sub' (fun _ z => (z true, z false)) fun _ => Fintype.prod_bool _,
      AuxNs2818.sub' (fun v p b => (Bool.rec p.2 p.1 b : cond b (X v) (Y v))) fun _ => by
        simp only [aux_decl_529, Fintype.prod_bool]; rfl⟩

protected theorem finset_aux {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    AuxNs2690 (finset_aux (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine ((AuxNs2690.aux_sym_4751 ⟨1, fun _ => S, fun _ => n⟩).congr
    (aux_lem_29525 (finset_aux (A := Fin (n + 1)) S))).congr
    ⟨of_finset_card_lem_8 S ?_, of_finset_card_lem_8 S ?_⟩ <;> simp [hn]

end AuxNs2690
end aux_sym_4249.AuxNs65
