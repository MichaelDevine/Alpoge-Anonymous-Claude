module

public import Proofs.ArtinGalois.Subspace2SkolemZerosPeriodic

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

variable {α : Type*} [Primcodable α]

private theorem linear_recurrence_eq_lem_46 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  linear_recurrence_eq_lem_46.to_comp.comp hf hg

private theorem computable_eq_lem_900 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_abs_eq_lem_10.to_comp.comp hf

private theorem computable_sum_mem_lem_8 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computable_eq_lem_1312 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) hd) (computable_eq_lem_818 hd (.const 1))

private theorem computable_eq_lem_102 {N : α → ℕ} (hN : Computable N) :
    Computable fun a => skolemPeriod (N a) := by
  unfold skolemPeriod
  exact computable_eq_lem_900 (computable_eq_lem_1312 (computable_eq_lem_900 hN))

private theorem computable_eq_lem_476 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => coreArithmeticDef_1886 (N a) (M a) := by
  unfold coreArithmeticDef_1886
  exact computable_eq_lem_1218 (computable_eq_lem_900 hN) (computable_eq_lem_1184 (computable_eq_lem_1218
    (computable_eq_lem_1184 hN hN) (computable_eq_lem_1184 (computable_eq_lem_818 hM (.const 1)) hN)) hN)

private theorem computable_eq_lem_1192 {N M L R : α → ℕ} (hN : Computable N)
    (hM : Computable M) (hL : Computable L) (hR : Computable R) :
    Computable fun a => coreArithmeticDef_390 (N a) (M a) (L a) (R a) := by
  unfold coreArithmeticDef_390
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1184 hN (.const 2))
    (computable_eq_lem_1184 (computable_eq_lem_818 hM (.const 1)) hL))
    (computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) hL) hN)) hR

private theorem computable_eq_lem_504 {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => coreArithmeticDef_156 (N a) (M a) := by
  unfold coreArithmeticDef_156
  exact computable_eq_lem_1192 hN hM (computable_eq_lem_102 hN)
    (computable_eq_lem_476 hN hM)

private theorem computable_eq_lem_448 {A : ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => sumDef_452 A (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), A p.2 (N p.1) d :=
    computable_sum_mem_lem_8 (computable_eq_lem_818 (computable_eq_lem_900 hN') (.const 1))
      (hA.comp (Computable.pair (Computable.snd.comp .fst)
        (Computable.pair (hN'.comp .fst) .snd)))
  unfold sumDef_452
  exact computable_sum_mem_lem_8 (computable_eq_lem_818 hN (.const 1)) inner

private theorem computable_eq_lem_210 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N : α → ℕ}
    (hN : Computable N) : Computable fun a => sumDef_618 C (N a) := by
  have hN' : Computable fun p : α × ℕ => N p.1 := hN.comp .fst
  have inner : Computable fun p : α × ℕ =>
      ∑ d ∈ Finset.range ((N p.1).factorial + 1), C p.2 d :=
    computable_sum_mem_lem_8 (computable_eq_lem_818 (computable_eq_lem_900 hN') (.const 1))
      (hC.comp (Computable.pair (Computable.snd.comp .fst) .snd))
  unfold sumDef_618
  exact computable_sum_mem_lem_8 (computable_eq_lem_818 hN (.const 1)) inner

private theorem computable_eq_lem_652 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => coreArithmeticDef_2426 A C (N a) (M a) := by
  have hR := computable_eq_lem_504 hN hM
  unfold coreArithmeticDef_2426
  exact computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_448 hA hN)
    (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_818 (.const 1)
      (computable_eq_lem_1218 (computable_eq_lem_102 hN) (computable_eq_lem_818 hM (.const 1))))
      (computable_eq_lem_1218 hN hR))
      (computable_eq_lem_1218 (computable_eq_lem_210 hC hN) (computable_eq_lem_818 hM (.const 2))))) hR)
    (.const 1)

private theorem computable_eq_lem_1318 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => sumDef_236 A C (N a) (M a) := by
  have term : Computable fun p : α × ℕ =>
      skolemPeriod p.2 * (coreArithmeticDef_2426 A C p.2 (M p.1) + 1) :=
    computable_eq_lem_1218 (computable_eq_lem_102 .snd)
      (computable_eq_lem_818 (computable_eq_lem_652 hA hC .snd (hM.comp .fst)) (.const 1))
  unfold sumDef_236
  exact computable_eq_lem_818 (computable_sum_mem_lem_8 (computable_eq_lem_818 hN (.const 1)) term) hN

private theorem computable_eq_lem_428 {A : ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {N M : α → ℕ} (hN : Computable N)
    (hM : Computable M) : Computable fun a => coreArithmeticDef_2100 A C (N a) (M a) := by
  unfold coreArithmeticDef_2100
  exact computable_eq_lem_818 (computable_eq_lem_1318 hA hC hN hM) (computable_eq_lem_102 hN)

theorem computable_eq_lem_1292 : IsComputableEqPred102 := by
  intro A C hA hC
  exact ⟨computable_eq_lem_102 Computable.id,
    computable_eq_lem_1318 hA hC .fst .snd,
    computable_eq_lem_428 hA hC .fst .snd⟩

end Arithmetic2.Roth.Subspace2
