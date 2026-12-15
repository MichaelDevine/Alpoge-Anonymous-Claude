module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticLePart2

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

private theorem linear_recurrence_eq_lem_46 : Primrec₂ fun a n : ℕ => a ^ n := by
  have h : Primrec fun p : ℕ × ℕ => (fun x => p.1 * x)^[p.2] 1 :=
    Primrec.nat_iterate Primrec.snd (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun p => ?_
  obtain ⟨a, n⟩ := p
  show (fun x => a * x)^[n] 1 = a ^ n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec (motive := fun _ => ℕ) 1 fun k acc => (k + 1) * acc) :=
    Primrec.nat_rec₁ 1 (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem sum_mem_lem_2076 {α : Type*} [Primcodable α] {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun x n => ∑ i ∈ Finset.range n, f x i := by
  have h := Primrec.nat_rec (f := fun _ : α => 0) (g := fun x p => p.2 + f x p.1) (Primrec.const 0)
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
      (hf.comp Primrec.fst (Primrec.fst.comp Primrec.snd))).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem core_arithmetic_eq_lem_3992 : Primrec coreArithmeticDef_566 := by
  have h_step_hyp_57742 : Primrec coreArithmeticDef_2780 :=
    Primrec.nat_add.comp (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id)
      (Primrec.const 2)) (Primrec.const 100)
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (linear_recurrence_eq_lem_46.comp h_step_hyp_57742 Primrec.id))
    (Primrec.nat_mul.comp (Primrec.const 5)
      (linear_recurrence_eq_lem_46.comp (Primrec.nat_mul.comp (Primrec.const 1200) Primrec.id) Primrec.id))

private theorem core_arithmetic_eq_lem_11168 : Primrec₂ coreArithmeticDef_1494 := by
  have matrix_linear_eq_lem_2406 : Primrec fun p : ℕ × ℕ => p.1 + 2 := Primrec.nat_add.comp Primrec.fst (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 8)
          (linear_recurrence_eq_lem_46.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))))
        (Primrec.nat_mul.comp (Primrec.const 2) (core_arithmetic_eq_lem_3992.comp matrix_linear_eq_lem_2406)))
      (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
    (Primrec.const 1)

private theorem core_arithmetic_eq_lem_20012 : Primrec₂ coreArithmeticDef_1486 := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hj : Primrec fun p : ℕ × ℕ => p.2 + 1 := Primrec.nat_add.comp Primrec.snd (Primrec.const 1)
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Primrec f → Primrec fun p => f p ^ 2 :=
    fun hf => linear_recurrence_eq_lem_46.comp hf (Primrec.const 2)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 128) (hsq hg)) (hsq hj))
        (Primrec.const 1))
      Primrec.fst)
    (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hj)
      (hsq (computable_abs_eq_lem_10.comp (Primrec.nat_add.comp
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 8) hg) hj) (Primrec.const 1)))))

private theorem sum_mem_lem_1074 : Primrec₂ fun a j : ℕ =>
    ∑ g ∈ Finset.range (coreArithmeticDef_1494 a j + 1),
      coreArithmeticDef_1486 g (2 * (j + 1) * coreArithmeticDef_1494 a j ^ (a + 1)) := by
  have h_eq_hyp_4572 : Primrec fun q : (ℕ × ℕ) × ℕ => coreArithmeticDef_1494 q.1.1 q.1.2 :=
    core_arithmetic_eq_lem_11168.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  have hf : Primrec₂ fun (p : ℕ × ℕ) (g : ℕ) =>
      coreArithmeticDef_1486 g (2 * (p.2 + 1) * coreArithmeticDef_1494 p.1 p.2 ^ (p.1 + 1)) :=
    core_arithmetic_eq_lem_20012.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_mul.comp (Primrec.const 2)
          (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)))
        (linear_recurrence_eq_lem_46.comp h_eq_hyp_4572 (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 1))))
  exact (sum_mem_lem_2076 hf).comp Primrec.id
    (Primrec.nat_add.comp (core_arithmetic_eq_lem_11168.comp Primrec.fst Primrec.snd) (Primrec.const 1))

private theorem computable_prop_lem_62 {c : ℕ → ℕ → ℕ} (hc : Computable₂ c) :
    Computable (coreArithmeticDef_1364 c) := by
  have hk : Computable fun k : ℕ => 60 * k := (Primrec.nat_mul.comp (Primrec.const 60) Primrec.id).to_comp
  exact Primrec.nat_add.to_comp.comp
    (linear_recurrence_eq_lem_46.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (linear_recurrence_eq_lem_46.to_comp.comp (Computable.const 4) hk)
        (hc.comp hk (Computable.const 1)))
      (Computable.const 2))
    (Computable.const 1)

theorem computable_eq_lem_518 : IsComputableEqPred6 := by
  intro c hc
  have h_eq_hyp_6100 : Computable fun p : ℕ × ℕ => 8 * (p.2 + 1) * coreArithmeticDef_1364 c (p.1 + 2) ^ (p.1 + 1) :=
    Primrec.nat_mul.to_comp.comp
      (Primrec.nat_mul.comp (Primrec.const 8) (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp
      (linear_recurrence_eq_lem_46.to_comp.comp
        ((computable_prop_lem_62 hc).comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 2)).to_comp)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)).to_comp)
  exact (Primrec.nat_add.to_comp.comp h_eq_hyp_6100 sum_mem_lem_1074.to_comp).to₂

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
