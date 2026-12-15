module
public import Proofs.LinearRecurrence.CorollariesCoprimeLePred20
import Mathlib.Data.Nat.Log

@[expose] public section

namespace Corollaries

private theorem computable_eq_lem_376 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1044 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1264 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem computable_prop_lem_162 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a ↦ max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem sum_mem_lem_1504 (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = Nat.rec (motive := fun _ ↦ ℕ) 0 (fun i s ↦ s + f i) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_mem_lem_16 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun n ↦ ∑ i ∈ Finset.range n, f i := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ q.2 + f q.1 :=
    computable_eq_lem_376 (Computable.snd.comp Computable.snd)
      (hf.comp (Computable.fst.comp Computable.snd))
  exact (Computable.nat_rec Computable.id (Computable.const 0) step).of_eq fun n ↦
    (sum_mem_lem_1504 f n).symm

private theorem witt_subspace_eq_lem_2106 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ ↦ ℕ) 1 (fun i p ↦ (i + 1) * p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem computable_eq_lem_900 : Computable fun n : ℕ ↦ n.factorial := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦ (q.1 + 1) * q.2 :=
    computable_eq_lem_1044 (computable_eq_lem_376 (Computable.fst.comp Computable.snd) (Computable.const 1))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const 1) step).of_eq fun n ↦
    (witt_subspace_eq_lem_2106 n).symm

private theorem core_arithmetic_le_lem_1636 (m : ℕ) :
    Nat.log 2 (m + 1) =
      if 2 ^ (Nat.log 2 m + 1) ≤ m + 1 then Nat.log 2 m + 1 else Nat.log 2 m := by
  set l := Nat.log 2 m with hl
  have hlt : m < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ l ≤ m + 1 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [hl, h]
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ m)
  split_ifs with h
  · apply Nat.log_eq_of_pow_le_of_lt_pow h
    rw [pow_succ 2 (l + 1)]
    omega
  · exact Nat.log_eq_of_pow_le_of_lt_pow hle (by omega)

private theorem core_arithmetic_eq_lem_17822 (n : ℕ) :
    Nat.log 2 n = Nat.rec (motive := fun _ ↦ ℕ) 0
      (fun m l ↦ if 2 ^ (l + 1) ≤ m + 1 then l + 1 else l) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [core_arithmetic_le_lem_1636, ih]

private theorem computable_eq_lem_1324 : Computable fun n : ℕ ↦ Nat.log 2 n := by
  have le : PrimrecPred fun q : ℕ × ℕ ↦ 2 ^ (q.2 + 1) ≤ q.1 + 1 :=
    Primrec.nat_le.comp
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (Primrec.const 2)
        (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  have step : Primrec fun q : ℕ × ℕ ↦ if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    Primrec.ite le (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) Primrec.snd
  have step₂ : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) ↦
      if 2 ^ (q.2 + 1) ≤ q.1 + 1 then q.2 + 1 else q.2 :=
    step.to_comp.comp Computable.snd
  exact (Computable.nat_rec Computable.id (Computable.const 0) step₂).of_eq fun n ↦
    (core_arithmetic_eq_lem_17822 n).symm

private theorem core_arithmetic_prop_of_computable_lem_46 {κ : ℕ → ℕ} (hκ : Computable κ) :
    Computable fun p : ℕ × ℕ ↦ sumDef_268 κ p.2 :=
  (computable_sum_mem_lem_16 hκ).comp (computable_eq_lem_376 Computable.snd (Computable.const 2))

private theorem core_arithmetic_prop_of_computable_lem_34 {κ C : ℕ → ℕ} (hκ : Computable κ)
    (hC : Computable C) : Computable fun p : ℕ × ℕ ↦ sumDef_310 C κ p.1 p.2 :=
  computable_eq_lem_376
    (computable_eq_lem_1044
      (computable_eq_lem_1044 Computable.fst
        ((computable_sum_mem_lem_16 hC).comp (computable_eq_lem_376 Computable.snd (Computable.const 2))))
      (computable_eq_lem_1264 (computable_eq_lem_900.comp Computable.fst)
        (core_arithmetic_prop_of_computable_lem_46 hκ)))
    Computable.fst

private theorem core_arithmetic_prop_of_computable_lem_8 {κ C : ℕ → ℕ} (hκ : Computable κ) (hC : Computable C) :
    Computable fun p : ℕ × ℕ ↦ Nat.log 2 (max (sumDef_310 C κ p.1 p.2) 1) :=
  computable_eq_lem_1324.comp (computable_prop_lem_162 (core_arithmetic_prop_of_computable_lem_34 hκ hC)
    (Computable.const 1))

theorem computable_eq_lem_126 : IsComputableEqPred106 := by
  intro κ C hκ hC
  have hmax : Computable fun p : ℕ × ℕ ↦ max (sumDef_268 κ p.2) 1 :=
    computable_prop_lem_162 (core_arithmetic_prop_of_computable_lem_46 hκ) (Computable.const 1)
  refine ⟨core_arithmetic_prop_of_computable_lem_34 hκ hC, ?_, ?_⟩
  · exact computable_eq_lem_376 (computable_eq_lem_376 hmax (core_arithmetic_prop_of_computable_lem_8 hκ hC)) (Computable.const 1)
  · exact computable_eq_lem_376 (computable_eq_lem_376 (core_arithmetic_prop_of_computable_lem_8 hκ hC) (Computable.const 1))
      (computable_eq_lem_1044 (Computable.const 2) hmax)

end Corollaries
