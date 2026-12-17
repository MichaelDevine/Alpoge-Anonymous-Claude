module
public import Proofs.Computability.Computable65
public import Proofs.Computability.Computable75

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380

section Constants
variable {α : Type} [Primcodable α] {N q d t u : α → ℕ}

private theorem computable_lem_266 (hd : Computable d) : Computable fun a => aux_sym_1329 (d a) :=
  (aux_sym_828 (aux_sym_435 16) (aux_lem_67 (aux_sym_10502 hd (aux_sym_435 1)) (aux_sym_435 2))).of_eq fun _ => rfl

private theorem computable_lem_448 (hN : Computable N) (hd : Computable d) :
    Computable fun a => aux_decl_636 (N a) (d a) :=
  have aux_sym_1538 := aux_sym_10502 hd (aux_sym_435 1)
  (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (aux_sym_435 16) (aux_lem_67 aux_sym_1538 (aux_sym_435 2))) (aux_sym_828 aux_sym_1538 (aux_lem_67 hN (aux_sym_435 2))))
    (aux_sym_828 aux_sym_1538 hN)) (aux_sym_828 (aux_sym_435 2) hN)) hd) (aux_sym_435 3)).of_eq fun _ => rfl

private theorem computable_lem_820 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => aux_decl_705 (N a) (q a) (d a) (t a) (u a) :=
  (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 8) (aux_sym_10502 hN (aux_sym_435 1))) (aux_sym_10502 (computable_lem_418 hN hq hd ht) (aux_sym_435 1)))
    (computable_lem_448 hN hd)).of_eq fun _ => rfl

private theorem computable_lem_672 (hN : Computable N) (hq : Computable q) (hd : Computable d)
    (ht : Computable t) : Computable fun a => aux_decl_594 (N a) (q a) (d a) (t a) (u a) :=
  have hn := computable_lem_30 hN hq ht
  have hg := computable_lem_651 hN hq ht
  have hr := computable_lem_800 hN ht
  (aux_sym_10502 (aux_sym_10502 (aux_sym_828 (computable_lem_266 hd)
    (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_435 2) (aux_sym_828 hn hd)) (aux_sym_828 (aux_sym_828 (aux_sym_10502 hd (aux_sym_435 2)) hg) hn))
      (aux_sym_828 (aux_sym_828 hg hn) hd)) hn) (aux_sym_828 (aux_sym_828 hr hn) hd)) (aux_sym_828 hr hd))) hN) (aux_sym_435 1)).of_eq fun _ => rfl

private theorem computable_lem_91 (hN : Computable N) (hd : Computable d) (hu : Computable u) :
    Computable fun a => aux_decl_693 (N a) (q a) (d a) (t a) (u a) :=
  (aux_sym_10502 (aux_sym_828 (aux_sym_435 2) (computable_lem_847 hN))
    (aux_sym_828 (aux_sym_828 (aux_sym_828 (aux_sym_435 64) (aux_lem_67 (aux_sym_10502 hd (aux_sym_435 1)) (aux_sym_435 3))) (aux_sym_10502 hu (aux_sym_435 1))) hN)).of_eq
    fun _ => rfl

end Constants

theorem aux_lem_32141 : computableDef_136 := by
  have hN : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.1 := Computable.fst
  have hq : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1 := Computable.fst.comp Computable.snd
  have hd : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have ht : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  have hu : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
  exact (aux_sym_828 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (computable_lem_651 hN hq ht) (computable_lem_800 hN ht))
      (aux_sym_828 (computable_lem_418 hN hq hd ht) hd)) hd) (aux_sym_435 4))
    (aux_sym_10502 (aux_sym_10502 (aux_sym_10502 (computable_lem_820 (u := fun p => p.2.2.2.2) hN hq hd ht)
      (computable_lem_672 (u := fun p => p.2.2.2.2) hN hq hd ht))
      (computable_lem_91 (q := fun p => p.2.1) (t := fun p => p.2.2.2.1) hN hd hu)) (aux_sym_435 1))).of_eq
    fun _ => rfl

end aux_sym_5167.AuxNs191.AuxNs380
