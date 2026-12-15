module
public import Proofs.WittSubspace.Subspace2AbsStruct102
import Mathlib.Computability.RE
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

open Encodable

section Integers

variable {α : Type} [Primcodable α]

private theorem linear_recurrence_eq_lem_198 (m : ℕ) : encode (Int.ofNat m) = 2 * m := rfl

private theorem linear_recurrence_eq_lem_666 (m : ℕ) : encode (Int.negSucc m) = 2 * m + 1 := rfl

private theorem linear_recurrence_eq_zero_lem_84 (z : ℤ) :
    z.toNat = if encode z % 2 = 0 then encode z / 2 else 0 := by
  rcases z with m | m
  · show m = if 2 * m % 2 = 0 then 2 * m / 2 else 0
    split_ifs <;> omega
  · show 0 = if (2 * m + 1) % 2 = 0 then (2 * m + 1) / 2 else 0
    split_ifs <;> omega

private theorem abs_le_lem_636 (z : ℤ) : z.natAbs = (encode z + 1) / 2 := by
  rcases z with m | m
  · show m = (2 * m + 1) / 2
    omega
  · show m + 1 = (2 * m + 1 + 1) / 2
    omega

private theorem linear_recurrence_le_lem_84 (a b : ℕ) :
    encode ((a : ℤ) - b) = if b ≤ a then 2 * (a - b) else 2 * (b - a) - 1 := by
  split_ifs with h
  · have e : (a : ℤ) - b = Int.ofNat (a - b) := by rw [Int.ofNat_eq_natCast]; omega
    rw [e, linear_recurrence_eq_lem_198]
  · have e : (a : ℤ) - b = Int.negSucc (b - a - 1) := by rw [Int.negSucc_eq]; omega
    rw [e, linear_recurrence_eq_lem_666]
    omega

private theorem linear_recurrence_eq_lem_682 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).toNat :=
  ((Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)) (Primrec.nat_div.comp Primrec.id (Primrec.const 2))
      (Primrec.const 0)).comp (Primrec.encode.comp hf)).of_eq fun a =>
    (linear_recurrence_eq_zero_lem_84 (f a)).symm

private theorem linear_recurrence_eq_lem_612 {f : α → ℤ} (hf : Primrec f) : Primrec fun a => (f a).natAbs :=
  ((Primrec.nat_div.comp (Primrec.succ.comp Primrec.id) (Primrec.const 2)).comp
      (Primrec.encode.comp hf)).of_eq fun a => (abs_le_lem_636 (f a)).symm

private theorem linear_recurrence_eq_lem_314 {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => (f a : ℤ) - g a :=
  Primrec.encode_iff.1 ((Primrec.ite (Primrec.nat_le.comp hg hf)
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hf hg))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp hg hf))
      (Primrec.const 1))).of_eq fun _ => (linear_recurrence_le_lem_84 _ _).symm)

private theorem linear_recurrence_eq_lem_608 (z : ℤ) : z = (z.toNat : ℤ) - ((z.natAbs - z.toNat : ℕ) : ℤ) := by
  omega

private theorem linear_recurrence_eq_lem_60 {f : α → ℕ} (hf : Primrec f) : Primrec fun a => (f a : ℤ) :=
  (linear_recurrence_eq_lem_314 hf (Primrec.const 0)).of_eq fun a => by simp

private theorem linear_recurrence_eq_lem_766 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a := by
  refine (linear_recurrence_eq_lem_314
    (Primrec.nat_add.comp (linear_recurrence_eq_lem_682 hf) (linear_recurrence_eq_lem_682 hg))
    (Primrec.nat_add.comp (Primrec.nat_sub.comp (linear_recurrence_eq_lem_612 hf) (linear_recurrence_eq_lem_682 hf))
      (Primrec.nat_sub.comp (linear_recurrence_eq_lem_612 hg) (linear_recurrence_eq_lem_682 hg)))).of_eq fun a => ?_
  conv_rhs => rw [linear_recurrence_eq_lem_608 (f a), linear_recurrence_eq_lem_608 (g a)]
  push_cast
  ring

private theorem linear_recurrence_eq_lem_220 {f g : α → ℤ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a := by
  have hpf := linear_recurrence_eq_lem_682 hf
  have hpg := linear_recurrence_eq_lem_682 hg
  have submodule_le_lem_172 := Primrec.nat_sub.comp (linear_recurrence_eq_lem_612 hf) hpf
  have hng := Primrec.nat_sub.comp (linear_recurrence_eq_lem_612 hg) hpg
  refine (linear_recurrence_eq_lem_314
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hpg) (Primrec.nat_mul.comp submodule_le_lem_172 hng))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp hpf hng) (Primrec.nat_mul.comp submodule_le_lem_172 hpg))).of_eq
    fun a => ?_
  conv_rhs => rw [linear_recurrence_eq_lem_608 (f a), linear_recurrence_eq_lem_608 (g a)]
  push_cast
  ring

end Integers

section Search

variable {α : Type} [Primcodable α]

private theorem linear_recurrence_prop_of_abs_sum_lem {M : Type} [AddCommMonoid M] [Primcodable M]
    (matrix_linear_le_lem_250 : Primrec fun p : M × M => p.1 + p.2) :
    ∀ {n : ℕ} {f : α → Fin n → M}, (∀ i, Primrec fun a => f a i) → Primrec fun a => ∑ i, f a i
  | 0, f, _ => by simpa using (Primrec.const (0 : M) : Primrec fun _ : α => (0 : M))
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_succ]
    exact matrix_linear_le_lem_250.comp ((hf 0).pair (linear_recurrence_prop_of_abs_sum_lem matrix_linear_le_lem_250 fun i => hf i.succ))

private theorem abs_eq_lem_562 :
    ∀ {n : ℕ} {P : α → Fin n → Prop}, (∀ i, PrimrecPred fun a => P a i) →
      PrimrecPred fun a => ∀ i, P a i
  | 0, P, _ => (Primrec.primrecPred (p := fun _ : α => True) (by simpa using
      (Primrec.const true : Primrec fun _ : α => true))).of_eq fun a => by simp
  | n + 1, P, hP => ((hP 0).and (abs_eq_lem_562 fun i => hP i.succ)).of_eq fun _ =>
      Fin.forall_fin_succ.symm

private theorem linear_recurrence_eq_lem_958 {σ : Type} [Primcodable σ] {n : ℕ} {f : α → Fin n → σ}
    (hf : Primrec f) (i : Fin n) : Primrec fun a => f a i :=
  Primrec.fin_app.comp hf (Primrec.const i)

private theorem prime_eq_zero_lem_18 : PrimrecPred Nat.Prime := by
  have h : PrimrecRel fun m p : ℕ => ¬ p % m = 0 ∨ m = 1 :=
    ((Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd Primrec.fst) (Primrec.const 0)).not).or
      (Primrec.eq.comp Primrec.fst (Primrec.const 1))
  refine ((Primrec.nat_le.comp (Primrec.const 2) Primrec.id).and
    (h.forall_lt.comp Primrec.id Primrec.id)).of_eq fun p => ?_
  rw [Nat.prime_def_lt]
  exact and_congr_right fun _ => forall₂_congr fun m _ => by
    rw [Nat.dvd_iff_mod_eq_zero, imp_iff_not_or]
    exact Iff.rfl

private abbrev linearRecurrenceDef_188 (s L D : ℕ) :=
  (Fin s → ℕ) × (Fin L → Fin s → ℤ) × (Fin L → Fin D → ℤ) × (Fin L → ℤ)

variable {s L D : ℕ}

private def abs_eq_lem_156 (x : linearRecurrenceDef_188 s L D) : ℕ :=
  ∑ i, x.1 i + ∑ r, ∑ i, (x.2.1 r i).natAbs + ∑ r, ∑ d, (x.2.2.1 r d).natAbs +
    ∑ r, (x.2.2.2 r).natAbs

private def linearRecurrenceDef_206 (N k : ℕ) : Fin s → ℕ := fun i => k / (N + 1) ^ (i : ℕ) % (N + 1)

private def linearRecurrenceDef_14 (N k : ℕ) : Fin D → ℤ :=
  fun d => ((k / (2 * N + 1) ^ (d : ℕ) % (2 * N + 1) : ℕ) : ℤ) - N

private def IsPrimeExistsPred32 (y : linearRecurrenceDef_188 s L D × ℕ) : Prop :=
  (∀ i, (y.1.1 i).Prime) ∧ ∃ k ∈ List.range ((y.2 + 1) ^ s),
    ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
      IsCoreArithmeticPropPred70 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (linearRecurrenceDef_206 y.2 k) (linearRecurrenceDef_14 y.2 k')

private theorem linear_recurrence_eq_lem_404 : Primrec (abs_eq_lem_156 (s := s) (L := L) (D := D)) := by
  have hn : Primrec fun p : ℕ × ℕ => p.1 + p.2 := Primrec.nat_add
  have h1 : Primrec fun x : linearRecurrenceDef_188 s L D => x.1 := Primrec.fst
  have h2 : Primrec fun x : linearRecurrenceDef_188 s L D => x.2.1 := Primrec.fst.comp Primrec.snd
  have h3 : Primrec fun x : linearRecurrenceDef_188 s L D => x.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h4 : Primrec fun x : linearRecurrenceDef_188 s L D => x.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (linear_recurrence_prop_of_abs_sum_lem hn fun i => linear_recurrence_eq_lem_958 h1 i)
    (linear_recurrence_prop_of_abs_sum_lem hn fun r => linear_recurrence_prop_of_abs_sum_lem hn fun i =>
      linear_recurrence_eq_lem_612 (linear_recurrence_eq_lem_958 (linear_recurrence_eq_lem_958 h2 r) i)))
    (linear_recurrence_prop_of_abs_sum_lem hn fun r => linear_recurrence_prop_of_abs_sum_lem hn fun d =>
      linear_recurrence_eq_lem_612 (linear_recurrence_eq_lem_958 (linear_recurrence_eq_lem_958 h3 r) d)))
    (linear_recurrence_prop_of_abs_sum_lem hn fun r => linear_recurrence_eq_lem_612 (linear_recurrence_eq_lem_958 h4 r))

private theorem linear_recurrence_eq_lem_946 :
    PrimrecRel fun (k' : ℕ) (y : (linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      IsCoreArithmeticPropPred70 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (linearRecurrenceDef_206 y.1.2 y.2)
        (linearRecurrenceDef_14 y.1.2 k') := by
  have hz : Primrec fun p : ℤ × ℤ => p.1 + p.2 := linear_recurrence_eq_lem_766 Primrec.fst Primrec.snd
  have hx : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hN : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hk : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.2 :=
    Primrec.snd.comp Primrec.snd
  have hq : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.1.1 :=
    Primrec.fst.comp hx
  have hC : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp hx)
  have hC' : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.1.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have hb : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.1.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hx))
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have hbase : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => p.2.1.2 + 1 :=
    Primrec.nat_add.comp hN (Primrec.const 1)
  have h_step_hyp_5336 : Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) => 2 * p.2.1.2 + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) hN) (Primrec.const 1)
  have he : ∀ i : Fin s, Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      linearRecurrenceDef_206 (s := s) p.2.1.2 p.2.2 i := fun i =>
    Primrec.nat_mod.comp (Primrec.nat_div.comp hk (deriv_coeff_nat_deg_le_lem_6.comp hbase (Primrec.const (i : ℕ))))
      hbase
  have hw : ∀ d : Fin D, Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      linearRecurrenceDef_14 (D := D) p.2.1.2 p.1 d := fun d =>
    linear_recurrence_eq_lem_314 (Primrec.nat_mod.comp (Primrec.nat_div.comp Primrec.fst
      (deriv_coeff_nat_deg_le_lem_6.comp h_step_hyp_5336 (Primrec.const (d : ℕ)))) h_step_hyp_5336) hN
  have ht : ∀ (r : Fin L) (i : Fin s), Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ linearRecurrenceDef_206 (s := s) p.2.1.2 p.2.2 i := fun r i =>
    (linear_recurrence_eq_lem_220 (linear_recurrence_eq_lem_958 (linear_recurrence_eq_lem_958 hC r) i)
      (linear_recurrence_eq_lem_60 (deriv_coeff_nat_deg_le_lem_6.comp (linear_recurrence_eq_lem_958 hq i) (he i)))).of_eq fun _ => by
        rw [Nat.cast_pow]
  have ht' : ∀ (r : Fin L) (d : Fin D), Primrec fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      p.2.1.1.2.2.1 r d * linearRecurrenceDef_14 (D := D) p.2.1.2 p.1 d := fun r d =>
    linear_recurrence_eq_lem_220 (linear_recurrence_eq_lem_958 (linear_recurrence_eq_lem_958 hC' r) d) (hw d)
  have artin_galois_le_lem_3434 : ∀ r : Fin L, PrimrecPred fun p : ℕ × ((linearRecurrenceDef_188 s L D × ℕ) × ℕ) =>
      ∑ i, p.2.1.1.2.1 r i * (p.2.1.1.1 i : ℤ) ^ linearRecurrenceDef_206 (s := s) p.2.1.2 p.2.2 i +
        ∑ d, p.2.1.1.2.2.1 r d * linearRecurrenceDef_14 (D := D) p.2.1.2 p.1 d = p.2.1.1.2.2.2 r := fun r =>
    Primrec.eq.comp (linear_recurrence_eq_lem_766 (linear_recurrence_prop_of_abs_sum_lem hz (ht r)) (linear_recurrence_prop_of_abs_sum_lem hz (ht' r)))
      (linear_recurrence_eq_lem_958 hb r)
  exact (abs_eq_lem_562 artin_galois_le_lem_3434).of_eq fun _ => Iff.rfl

private theorem linear_recurrence_prop_lem_138 :
    PrimrecPred (IsPrimeExistsPred32 (s := s) (L := L) (D := D)) := by
  have deriv_coeff_nat_deg_le_lem_6 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  have h1 : PrimrecPred fun y : (linearRecurrenceDef_188 s L D × ℕ) × ℕ =>
      ∃ k' ∈ List.range ((2 * y.1.2 + 1) ^ D),
        IsCoreArithmeticPropPred70 y.1.1.1 y.1.1.2.1 y.1.1.2.2.1 y.1.1.2.2.2 (linearRecurrenceDef_206 y.1.2 y.2)
          (linearRecurrenceDef_14 y.1.2 k') :=
    linear_recurrence_eq_lem_946.exists_mem_list.comp (Primrec.list_range.comp (deriv_coeff_nat_deg_le_lem_6.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
        (Primrec.snd.comp Primrec.fst)) (Primrec.const 1)) (Primrec.const D))) Primrec.id
  have h2 : PrimrecRel fun (k : ℕ) (y : linearRecurrenceDef_188 s L D × ℕ) =>
      ∃ k' ∈ List.range ((2 * y.2 + 1) ^ D),
        IsCoreArithmeticPropPred70 y.1.1 y.1.2.1 y.1.2.2.1 y.1.2.2.2 (linearRecurrenceDef_206 y.2 k) (linearRecurrenceDef_14 y.2 k') :=
    h1.comp (Primrec.snd.pair Primrec.fst)
  have h3 := h2.exists_mem_list.comp (Primrec.list_range.comp (deriv_coeff_nat_deg_le_lem_6.comp
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)) (Primrec.const s))) Primrec.id
  have h4 : PrimrecPred fun y : linearRecurrenceDef_188 s L D × ℕ => ∀ i, (y.1.1 i).Prime :=
    abs_eq_lem_562 fun i =>
      prime_eq_zero_lem_18.comp (linear_recurrence_eq_lem_958 (Primrec.fst.comp Primrec.fst) i)
  exact (h4.and h3).of_eq fun _ => Iff.rfl


private theorem abs_le_lem_868 (x : linearRecurrenceDef_188 s L D) :
    (∀ i, x.1 i ≤ abs_eq_lem_156 x) ∧ (∀ r i, |x.2.1 r i| ≤ abs_eq_lem_156 x) ∧
      (∀ r d, |x.2.2.1 r d| ≤ abs_eq_lem_156 x) ∧ ∀ r, |x.2.2.2 r| ≤ abs_eq_lem_156 x := by
  have h1 : ∀ i, x.1 i ≤ ∑ i, x.1 i := fun i =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : ∀ r i, (x.2.1 r i).natAbs ≤ ∑ r, ∑ i, (x.2.1 r i).natAbs := fun r i =>
    (Finset.single_le_sum (f := fun i => (x.2.1 r i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)).trans (Finset.single_le_sum (f := fun r => ∑ i, (x.2.1 r i).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h3 : ∀ r d, (x.2.2.1 r d).natAbs ≤ ∑ r, ∑ d, (x.2.2.1 r d).natAbs := fun r d =>
    (Finset.single_le_sum (f := fun d => (x.2.2.1 r d).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ d)).trans (Finset.single_le_sum (f := fun r => ∑ d, (x.2.2.1 r d).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r))
  have h4 : ∀ r, (x.2.2.2 r).natAbs ≤ ∑ r, (x.2.2.2 r).natAbs := fun r =>
    Finset.single_le_sum (f := fun r => (x.2.2.2 r).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ r)
  unfold abs_eq_lem_156
  refine ⟨fun i => ?_, fun r i => ?_, fun r d => ?_, fun r => ?_⟩
  · have := h1 i
    omega
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h2 r i).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h3 r d).trans (by omega)
  · rw [Int.abs_eq_natAbs]
    exact_mod_cast (h4 r).trans (by omega)

private theorem prime_iff_lem_20 {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : IsPrimeAbsExistsPred12 B)
    (x : linearRecurrenceDef_188 s L D) :
    IsPrimeExistsPred32 (x, B s L D (abs_eq_lem_156 x)) ↔ (∀ i, (x.1 i).Prime) ∧
      ∃ (n : Fin s → ℕ) (z : Fin D → ℤ), IsCoreArithmeticPropPred70 x.1 x.2.1 x.2.2.1 x.2.2.2 n z := by
  refine and_congr_right fun hq => ⟨?_, ?_⟩
  · rintro ⟨k, -, k', -, h⟩
    exact ⟨_, _, h⟩
  · rintro ⟨n, z, h⟩
    obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608, h_le_hyp_1842⟩ := abs_le_lem_868 x
    obtain ⟨n', z', h', hn', hz'⟩ := hB s L D (abs_eq_lem_156 x) x.1 x.2.1 x.2.2.1 x.2.2.2 hq hs1 det_eq_lem_132
      h_le_hyp_13608 h_le_hyp_1842 n z h
    set N := B s L D (abs_eq_lem_156 x)
    let f : Fin s → Fin (N + 1) := fun i => ⟨n' i, Nat.lt_succ_of_le (hn' i)⟩
    let g : Fin D → Fin (2 * N + 1) := fun d => ⟨(z' d + N).toNat, by
      have := abs_le.1 (hz' d)
      omega⟩
    refine ⟨finFunctionFinEquiv f, List.mem_range.2 (finFunctionFinEquiv f).isLt,
      finFunctionFinEquiv g, List.mem_range.2 (finFunctionFinEquiv g).isLt, ?_⟩
    have e1 : linearRecurrenceDef_206 N (finFunctionFinEquiv f) = n' := funext fun i => by
      rw [linearRecurrenceDef_206, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
    have e2 : linearRecurrenceDef_14 N (finFunctionFinEquiv g) = z' := funext fun d => by
      rw [linearRecurrenceDef_14, ← finFunctionFinEquiv_symm_apply_val, Equiv.symm_apply_apply]
      have := abs_le.1 (hz' d)
      show (((z' d + N).toNat : ℕ) : ℤ) - N = z' d
      omega
    rw [e1, e2]
    exact h'

theorem computable_eq_lem_528 : IsComputableEqPred78 := by
  intro B hB h_step_hyp_47216 s L D
  have hN : Computable fun x : linearRecurrenceDef_188 s L D => B (s, L, D, abs_eq_lem_156 x) :=
    hB.comp ((Computable.const s).pair ((Computable.const L).pair
      ((Computable.const D).pair linear_recurrence_eq_lem_404.to_comp)))
  have hcomp : ComputablePred fun x : linearRecurrenceDef_188 s L D =>
      IsPrimeExistsPred32 (x, B (s, L, D, abs_eq_lem_156 x)) := by
    obtain ⟨inst, h_exists_hyp_268⟩ := linear_recurrence_prop_lem_138 (s := s) (L := L) (D := D)
    exact ⟨fun x => inst _, h_exists_hyp_268.to_comp.comp (Computable.id.pair hN)⟩
  exact hcomp.of_eq fun x => prime_iff_lem_20 (B := fun s L D H => B (s, L, D, H)) h_step_hyp_47216 x

end Search

end Arithmetic2.Roth.Subspace2
