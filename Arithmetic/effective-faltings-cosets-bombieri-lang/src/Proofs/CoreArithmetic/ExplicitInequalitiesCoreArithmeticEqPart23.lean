module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

namespace CoreArithmeticNs582

variable {α : Type*} [Primcodable α]

theorem core_arithmetic_eq_lem_22310 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq
    fun a n => by
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ, ← ih]

theorem linear_recurrence_eq_lem_46 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a ^ g a :=
  core_arithmetic_eq_lem_22310.comp hf hg

theorem core_arithmetic_eq_lem_1806 {m k : α → ℕ} (hm : Primrec m) (hk : Primrec k) :
    Primrec fun a => coreArithmeticDef_1924 (m a) (k a) :=
  linear_recurrence_eq_lem_46 (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hk hm)) hk

theorem core_arithmetic_eq_lem_12560 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => coreArithmeticDef_838 (m a) (k a) (c a) := by
  have hS := core_arithmetic_eq_lem_1806 hm hk
  exact Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.const 1) hS)
    (linear_recurrence_eq_lem_46
      (Primrec.nat_mul.comp (linear_recurrence_eq_lem_46 (Primrec.nat_add.comp hc (Primrec.const 1)) hk)
        (linear_recurrence_eq_lem_46 (Primrec.nat_mul.comp hS (linear_recurrence_eq_lem_46 hk hk))
          (Primrec.nat_add.comp hk (Primrec.const 1))))
      hk)

theorem core_arithmetic_eq_lem_3034 {k : α → ℕ} (hk : Primrec k) :
    Primrec fun a => coreArithmeticDef_410 (k a) :=
  linear_recurrence_eq_lem_46 (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.nat_add.comp hk (Primrec.const 1)) hk)

theorem core_arithmetic_eq_lem_25372 {m k c : α → ℕ} (hm : Primrec m) (hk : Primrec k)
    (hc : Primrec c) : Primrec fun a => coreArithmeticDef_1722 (m a) (k a) (c a) :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 4) (core_arithmetic_eq_lem_12560 hm hk hc))
      (linear_recurrence_eq_lem_46 (core_arithmetic_eq_lem_3034 hk) (Primrec.const 2)))
    (Primrec.nat_mul.comp (Primrec.const 2) (linear_recurrence_eq_lem_46 hk hk))

theorem sum_mem_of_computable_lem_2 {K : ℕ → ℕ} (hK : Computable K) :
    Computable fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, coreArithmeticDef_1722 p.1 k (K (k - 1)) := by
  have hbound : Computable fun r : ℕ × ℕ × ℕ => coreArithmeticDef_1722 r.1 r.2.1 r.2.2 :=
    (core_arithmetic_eq_lem_25372 Primrec.fst (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)).to_comp
  have h_step_hyp_24144 : Computable fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1)) :=
    Computable.pair Computable.fst (Computable.pair Computable.snd
      (hK.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp))
  have h_abs_hyp_36 : Computable fun q : ℕ × ℕ => coreArithmeticDef_1722 q.1 q.2 (K (q.2 - 1)) :=
    Computable.comp (f := fun r : ℕ × ℕ × ℕ => coreArithmeticDef_1722 r.1 r.2.1 r.2.2)
      (g := fun q : ℕ × ℕ => (q.1, q.2, K (q.2 - 1))) hbound h_step_hyp_24144
  have h_step_hyp_18170 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1) :=
    Computable.pair (Computable.fst.comp Computable.fst) (Computable.fst.comp Computable.snd)
  have core_arithmetic_exists_lem_630 : Computable fun x : (ℕ × ℕ) × ℕ × ℕ =>
      x.2.2 + coreArithmeticDef_1722 x.1.1 x.2.1 (K (x.2.1 - 1)) :=
    Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (Computable.comp (f := fun q : ℕ × ℕ => coreArithmeticDef_1722 q.1 q.2 (K (q.2 - 1)))
        (g := fun x : (ℕ × ℕ) × ℕ × ℕ => (x.1.1, x.2.1)) h_abs_hyp_36 h_step_hyp_18170)
  refine (Computable.nat_rec (f := fun p : ℕ × ℕ => p.2) (g := fun _ => 0)
    (h := fun p q => q.2 + coreArithmeticDef_1722 p.1 q.1 (K (q.1 - 1)))
    Computable.snd (Computable.const 0) core_arithmetic_exists_lem_630.to₂).of_eq ?_
  rintro ⟨m, n⟩
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [Finset.sum_range_succ, ← ih]

end CoreArithmeticNs582

open CoreArithmeticNs582 in
theorem core_arithmetic_eq_lem_25170 : CoreArithmeticNs582 := by
  refine ⟨core_arithmetic_eq_lem_25372 Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd), fun K hK => ?_⟩
  have hsum := sum_mem_of_computable_lem_2 hK
  have h_step_hyp_24144 : Computable fun m : ℕ => (m, m + 2) :=
    Computable.pair Computable.id (Primrec.nat_add.comp Primrec.id (Primrec.const 2)).to_comp
  have core_arithmetic_le_lem_6836 : Computable fun m : ℕ =>
      ∑ k ∈ Finset.range (m + 2), coreArithmeticDef_1722 m k (K (k - 1)) :=
    Computable.comp (f := fun p : ℕ × ℕ =>
      ∑ k ∈ Finset.range p.2, coreArithmeticDef_1722 p.1 k (K (k - 1)))
      (g := fun m : ℕ => (m, m + 2)) hsum h_step_hyp_24144
  exact Primrec.nat_add.to_comp.comp (Computable.const 1) core_arithmetic_le_lem_6836

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
