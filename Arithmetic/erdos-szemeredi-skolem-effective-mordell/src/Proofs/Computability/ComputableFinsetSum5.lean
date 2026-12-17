module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly70

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

variable {α : Type*} [Primcodable α]

private theorem computable_lem_48 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_lem_722 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_48.to_comp.comp hf hg

private theorem computable_lem_576 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_lem_722.to_comp.comp hf

private theorem computable_finset_mem_lem_6 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => ∑ i ∈ Finset.range (N a), F a i := by
  refine (Computable.nat_rec (h := fun a p => F a p.1 + p.2) hN (.const 0)
    (Primrec.nat_add.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ← ih]; exact Nat.add_comm _ _

private theorem computable_lem_856 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => auxDef_661 (d a) := by
  unfold auxDef_661
  exact computable_lem_787 (computable_lem_807 (.const 2) hd) (computable_lem_529 hd (.const 1))

private theorem computable_lem_40 {N : α → ℕ} (hN : Computable N) :
    Computable fun a => skolemPeriod_2 (N a) := by
  unfold skolemPeriod_2
  exact computable_lem_576 (computable_lem_856 (computable_lem_576 hN))

private theorem computable_lem_292 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => auxDef_9006 (N a) (M a) := by
  unfold auxDef_9006
  exact computable_lem_807 (computable_lem_576 hN) (computable_lem_787 (computable_lem_807
    (computable_lem_787 hN hN) (computable_lem_787 (computable_lem_529 hM (.const 1)) hN)) hN)

private theorem computable_lem_789 {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => auxDef_1790 (N a) (M a) (L a) (R a) := by
  unfold auxDef_1790
  exact computable_lem_807 (computable_lem_807 (computable_lem_807 (computable_lem_787 hN (.const 2))
    (computable_lem_787 (computable_lem_529 hM (.const 1)) hL))
    (computable_lem_787 (computable_lem_807 (.const 2) hL) hN)) hR

private theorem computable_lem_310 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => auxDef_490 (N a) (M a) := by
  unfold auxDef_490
  exact computable_lem_789 hN hM (computable_lem_40 hN)
    (computable_lem_292 hN hM)

private theorem computable_lem_274 {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => finsetSumDef_102 A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computable_finset_mem_lem_6 (computable_lem_529 (computable_lem_576 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold finsetSumDef_102
  exact computable_finset_mem_lem_6 (computable_lem_529 hN (.const 1)) inner

private theorem computable_lem_106 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => finsetSumDef_154 C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computable_finset_mem_lem_6 (computable_lem_529 (computable_lem_576 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold finsetSumDef_154
  exact computable_finset_mem_lem_6 (computable_lem_529 hN (.const 1)) inner

private theorem computable_lem_422 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => auxDef_11828 A C (N a) (M a) := by
  have hR := computable_lem_310 hN hM
  unfold auxDef_11828
  exact computable_lem_529 (computable_lem_529 (computable_lem_807 (computable_lem_274 hA hN)
    (computable_lem_529 (computable_lem_529 (computable_lem_529 (.const 1)
      (computable_lem_807 (computable_lem_40 hN) (computable_lem_529 hM (.const 1))))
      (computable_lem_807 hN hR))
      (computable_lem_807 (computable_lem_106 hC hN) (computable_lem_529 hM (.const 2))))) hR)
    (.const 1)

private theorem computable_lem_860 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => finsetSumDef_49 A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      skolemPeriod_2 p.2 * (auxDef_11828 A C p.2 (M p.1) + 1) :=
    computable_lem_807 (computable_lem_40 .snd)
      (computable_lem_529 (computable_lem_422 hA hC .snd (hM.comp .fst)) (.const 1))
  unfold finsetSumDef_49
  exact computable_lem_529 (computable_finset_mem_lem_6 (computable_lem_529 hN (.const 1)) term) hN

private theorem computable_lem_263 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => auxDef_10030 A C (N a) (M a) := by
  unfold auxDef_10030
  exact computable_lem_529 (computable_lem_860 hA hC hN hM) (computable_lem_40 hN)

theorem aux_lem_32490 : computableDef_131 := by
  intro A C hA hC
  exact ⟨computable_lem_40 Computable.id,
    computable_lem_860 hA hC .fst .snd,
    computable_lem_263 hA hC .fst .snd⟩

end aux_sym_5167.AuxNs191.AuxNs380
