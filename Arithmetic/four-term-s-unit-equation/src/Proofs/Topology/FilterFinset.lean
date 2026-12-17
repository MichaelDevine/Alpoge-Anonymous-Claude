module

public import Proofs.Topology.FilterExpLog2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ}

private theorem aux_lem_20509 (h : AuxNs2333 S T) (h' : AuxNs2333 T U) : AuxNs2333 S U := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

def AuxNs2690 (T : (∀ v, Y v) → ℚ) : Prop := ∃ w : AuxNs453 V, AuxNs2333 w.aux_sym_4751 T

namespace AuxNs2690

theorem aux_sym_4751 (z : AuxNs453 V) : AuxNs2690 z.aux_sym_4751 := ⟨z, AuxNs2818.aux_sym_169 _, AuxNs2818.aux_sym_169 _⟩

theorem congr (h : AuxNs2690 S) (e : AuxNs2333 S T) : AuxNs2690 T := let ⟨w, hw⟩ := h; ⟨w, aux_lem_20509 hw e⟩

theorem aux_sym_356 (h : AuxNs2690 T) : T ≠ 0 := let ⟨w, hw⟩ := h; hw.1.aux_sym_81.aux_sym_356 w.aux_ne_zero_lem_1179

theorem aux_decl_440 (h : AuxNs2690 T) : Integral T := let ⟨w, hw⟩ := h; hw.2.aux_decl_440 w.aux_decl_440

private theorem aux_sym_112 {ι : Type} [Fintype ι] [DecidableEq ι] (S : ι → Finset V) (n : ι → ℕ) :
    AuxNs2690 (aux_decl_529 (X := fun i _ => Fin (n i + 1)) fun i => finset_aux (S i)) := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨⟨_, fun k => S (e k), fun k => n (e k)⟩,
    AuxNs2333.aux_lem_132 (fun _ => Equiv.piCongrLeft (fun i => Fin (n i + 1)) e) fun x => ?_⟩
  rw [aux_decl_529, ← e.prod_comp]
  simp only [Equiv.piCongrLeft_apply_apply]
  rfl

protected theorem aux_decl_529 {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} [∀ i v, Fintype (X i v)]
    {T : ∀ i, (∀ v, X i v) → ℚ} (h : ∀ i, AuxNs2690 (T i)) : AuxNs2690 (aux_decl_529 T) := by
  choose z hz using h
  refine AuxNs2690.congr ?_ ⟨AuxNs2818.aux_decl_529 fun i => (hz i).1, AuxNs2818.aux_decl_529 fun i => (hz i).2⟩
  refine (aux_sym_112 (fun p : Σ i, Fin (z i).m => (z p.1).S p.2) fun p => (z p.1).n p.2).congr
    (AuxNs2333.aux_lem_132 (fun _ => Equiv.piCurry fun i j => Fin ((z i).n j + 1)) fun x => ?_)
  rw [aux_decl_529, Fintype.prod_sigma]
  rfl

protected theorem aux_sym_9569 (h : AuxNs2690 T) (n : ℕ) : AuxNs2690 (aux_sym_9569 n T) := AuxNs2690.aux_decl_529 (X := fun _ : Fin n => Y) fun _ => h

protected theorem aux_sym_6806 (hS : AuxNs2690 S) (hT : AuxNs2690 T) : AuxNs2690 (aux_sym_6806 S T) := by
  obtain ⟨z, hz⟩ := hS
  obtain ⟨w, hw⟩ := hT
  refine AuxNs2690.congr ?_ ⟨hz.1.aux_sym_6806 hw.1, hz.2.aux_sym_6806 hw.2⟩
  exact (AuxNs2690.aux_decl_529 fun b : Bool => aux_sym_4751 (cond b z w)).congr
    ⟨AuxNs2818.sub' (fun _ x => (x true, x false)) fun x => Fintype.prod_bool _,
      AuxNs2818.sub' (fun _ x b => match b with | true => x.1 | false => x.2) fun x => by
        rw [aux_sym_4249.aux_decl_529, Fintype.prod_bool]
        rfl⟩

protected theorem finset_aux {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (S : Finset V) :
    AuxNs2690 (finset_aux (A := M) S) := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := M))
  refine AuxNs2690.congr (S := finset_aux (A := Fin (n + 1)) S) ?_
    ⟨of_finset_card_lem_8 S (by simp [hn]), of_finset_card_lem_8 S (by simp [hn])⟩
  exact ⟨⟨1, fun _ => S, fun _ => n⟩, aux_lem_29525 _⟩

end AuxNs2690
end aux_sym_4249.AuxNs65
