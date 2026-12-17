import Proofs.NumberField.NumberFieldFinrankSubmodule9

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380

def finsetDef_209 (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    auxDef_7348 n d (2 * B k H)

def finsetDef_101 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    auxDef_5638 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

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

private theorem computable_finset_lem_2 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
    (hF : Computable fun p : α × ℕ => F p.1 p.2) :
    Computable fun a => (Finset.range (N a)).sup (F a) := by
  refine (Computable.nat_rec (h := fun a p => max (F a p.1) p.2) hN (.const 0)
    (Primrec.nat_max.to_comp.comp
      (hF.comp (Computable.pair .fst (Computable.fst.comp .snd)))
      (Computable.snd.comp .snd))).of_eq fun a => ?_
  generalize N a = m
  induction m with
  | zero => rfl
  | succ m ih => rw [Finset.range_add_one, Finset.sup_insert, ← ih]

private theorem computable_lem_383 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => auxDef_8740 (d a) := by
  unfold auxDef_8740
  exact computable_lem_807 (computable_lem_807 (.const 4) (computable_lem_787 hd (.const 2)))
    (computable_lem_787 (computable_lem_529 (computable_lem_787 (.const 2)
      (computable_lem_529 hd (.const 2))) (.const 1)) (computable_lem_529 hd (.const 1)))

private theorem computable_lem_45 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => auxDef_11550 (n a) (d a) (h a) := by
  have hL := computable_lem_383 hd
  unfold auxDef_11550
  exact computable_lem_529 (computable_lem_787 (computable_lem_529 (computable_lem_529 (computable_lem_807
    (computable_lem_807 hn hh) hL) (computable_lem_807 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_lem_167 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => auxDef_9929 (n a) (b a) := by
  unfold auxDef_9929
  exact computable_lem_807 (computable_lem_576 hn) (computable_lem_787 (computable_lem_529 hb (.const 1)) hn)

private theorem computable_lem_296 {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => auxDef_7292 (n a) (k a) := by
  unfold auxDef_7292
  exact computable_lem_807 (computable_lem_807 (.const 16)
    (computable_lem_787 (computable_lem_529 hn (.const 1)) (.const 2)))
    (computable_lem_787 hk (.const 4))

private theorem computable_lem_592 {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => auxDef_12223 (n a) (k a) (κ a) := by
  have hR := computable_lem_296 hn hk
  unfold auxDef_12223
  exact computable_lem_529 (computable_lem_807 (computable_lem_807 (.const 4) hκ)
    (computable_lem_787 (computable_lem_529 (computable_lem_807 (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem computable_lem_515 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => auxDef_7611 (s a) (D a) := by
  unfold auxDef_7611
  exact computable_lem_529 (computable_lem_807 (computable_lem_807 (.const 2) hs) hD) (.const 1)

private theorem computable_lem_844 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => auxDef_13713 (s a) (D a) := by
  unfold auxDef_13713
  exact computable_lem_807 (computable_lem_529 (computable_lem_807 hs (computable_lem_529 (computable_lem_529
    (computable_lem_807 (computable_lem_807 (.const 2) hs) hD) (computable_lem_807 (.const 2) hD))
    (.const 1))) (.const 1)) (computable_lem_529 hs (.const 1))

private theorem computable_lem_281 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => auxDef_1522 (s a) (m a) (D a) (h a) := by
  have hT := computable_lem_844 hs hD
  unfold auxDef_1522
  exact computable_lem_807 hm (computable_lem_529 (computable_lem_529 (computable_lem_807
    (computable_lem_787 (computable_lem_529 hm (.const 1)) hT)
    (computable_lem_529 (computable_lem_807 hT (computable_lem_529 (computable_lem_529 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_lem_764 {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => auxDef_6472 (N a) (T a) (h a) := by
  unfold auxDef_6472
  exact computable_lem_807 (computable_lem_807 (computable_lem_576 hN)
    (computable_lem_787 (computable_lem_529 hT (.const 2)) hN))
    (computable_lem_529 (computable_lem_807 hN hh) (.const 1))

private theorem computable_lem_191 {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => auxDef_1116 (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_lem_515 hs hD
  have hN : Computable fun a => (2 * auxDef_7611 (s a) (D a)) ^ s a :=
    computable_lem_787 (computable_lem_807 (.const 2) hB) hs
  have aux_sym_6395 := computable_lem_764 hN (computable_lem_844 hs hD)
    (computable_lem_281 hs hm hD hh)
  unfold auxDef_1116
  exact computable_lem_807 (computable_lem_529 hN (.const 1)) (computable_lem_787 (.const 3)
    (computable_lem_807 (computable_lem_807 (.const 2) hd) aux_sym_6395))

private theorem computable_lem_856 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => auxDef_661 (d a) := by
  unfold auxDef_661
  exact computable_lem_787 (computable_lem_807 (.const 2) hd) (computable_lem_529 hd (.const 1))

private theorem computable_lem_427 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => auxDef_7348 (n a) (d a) (h a) := by
  have hL := computable_lem_856 hd
  have hν : Computable fun a => 2 * h a * auxDef_661 (d a) :=
    computable_lem_807 (computable_lem_807 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * auxDef_661 (d a) + 2 :=
    computable_lem_529 (computable_lem_529 (computable_lem_807 (.const 2) hh) hν) (.const 2)
  have hδ := computable_lem_191 hd hn (computable_lem_807 (.const 2) hn)
    (computable_lem_167 hn (computable_lem_45 hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * auxDef_661 (d a) + 2)) *
      auxDef_1116 (d a) (n a) (2 * n a)
        (auxDef_9929 (n a) (auxDef_11550 (n a) (d a) (2 * h a * auxDef_661 (d a))))
        (2 * h a + 2 * h a * auxDef_661 (d a) + 2) + 1 :=
    computable_lem_529 (computable_lem_807 (computable_lem_807 (computable_lem_807 (.const 4) hn)
      (computable_lem_787 (.const 3) (computable_lem_807 hd hc))) hδ) (.const 1)
  have hR := computable_lem_296 hn hk
  have hW := computable_lem_592 hn hk (computable_lem_787 (.const 3)
    (computable_lem_807 hd (computable_lem_529 (computable_lem_807 (computable_lem_807 hn hR) hν)
      (.const 1))))
  unfold auxDef_7348
  exact computable_lem_807 (computable_lem_807 (.const 2) hL) (computable_lem_529 hW (.const 2))

private theorem computable_lem_503 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => auxDef_5638 (n a) (d a) (h a) := by
  have hL := computable_lem_856 hd
  have hν : Computable fun a => 2 * h a * auxDef_661 (d a) :=
    computable_lem_807 (computable_lem_807 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * auxDef_661 (d a) + 2 :=
    computable_lem_529 (computable_lem_529 (computable_lem_807 (.const 2) hh) hν) (.const 2)
  have hδ := computable_lem_191 hd hn (computable_lem_807 (.const 2) hn)
    (computable_lem_167 hn (computable_lem_45 hn hd hν)) hc
  unfold auxDef_5638
  exact computable_lem_807 (computable_lem_807 (.const 4) hδ) (computable_lem_787 (.const 3) (computable_lem_807 hd hh))

theorem computable_lem_669 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (finsetDef_209 B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_lem_807 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have aux_sym_7472 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => auxDef_7348 p.2 d (2 * B p.1.1 p.1.2) :=
    computable_finset_lem_2 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => auxDef_7348 p.2 d (2 * B p.1.1 p.1.2))
      (computable_lem_529 (computable_lem_576 (Computable.fst.comp .fst)) (.const 1))
      (computable_lem_427 (Computable.snd.comp .fst) .snd hh)
  exact computable_finset_lem_2 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      auxDef_7348 n d (2 * B p.1 p.2))
    (computable_lem_529 .fst (.const 1)) aux_sym_7472

theorem computable_lem_685 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (finsetDef_101 B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_lem_807 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have h_step_12338 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      auxDef_5638 q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    computable_lem_807 (computable_lem_807 (computable_lem_807
      (computable_lem_503 (Computable.snd.comp .fst) .snd hh) hk) hk)
      (computable_lem_787 (.const 3) (computable_lem_807 .snd hh))
  have aux_sym_7472 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => auxDef_5638 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    computable_finset_lem_2 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => auxDef_5638 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (computable_lem_529 (computable_lem_576 (Computable.fst.comp .fst)) (.const 1)) h_step_12338
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        auxDef_5638 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    computable_finset_lem_2 (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        auxDef_5638 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (computable_lem_529 .fst (.const 1)) aux_sym_7472
  exact Primrec.nat_max.to_comp.comp hN (computable_lem_529 hout (.const 1))

end aux_sym_5167.AuxNs191.AuxNs80
