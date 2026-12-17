import Proofs.NumberField.NumberFieldPolyFinrank14

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380

def finsetDef_412 (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    auxDef_918 d n (2 * n)
      (auxDef_9929 n (auxDef_11550 n d (2 * (2 * b) * auxDef_661 d))) k
      (2 * (2 * b) + 2 * (2 * b) * auxDef_661 d + 2)

def auxDef_9004 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (finsetDef_412 k (B k H) + 1)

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

private theorem computable_lem_856 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => auxDef_661 (d a) := by
  unfold auxDef_661
  exact computable_lem_787 (computable_lem_807 (.const 2) hd) (computable_lem_529 hd (.const 1))

private theorem computable_lem_481 {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => auxDef_233 (E a) (h a) (n a) := by
  unfold auxDef_233
  exact computable_lem_807 (computable_lem_529 hE (.const 1))
    (computable_lem_529 (computable_lem_529 hh (computable_lem_807 hE hn)) (.const 1))

private theorem computable_lem_169 {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => auxDef_10904 (n a) (H a) := by
  unfold auxDef_10904
  exact computable_lem_807 (computable_lem_529 hn (.const 1))
    (computable_lem_529 (computable_lem_529 (computable_lem_529 hH
      (computable_lem_807 (computable_lem_529 hn (.const 1)) hn))
      (computable_lem_807 (computable_lem_787 (.const 3) (computable_lem_529 hn (.const 1)))
        (computable_lem_529 hn (.const 1)))) (.const 1))

private theorem computable_lem_458 {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => auxDef_2805 (s a) (D a) (E a) := by
  unfold auxDef_2805
  exact computable_lem_807 (computable_lem_787 (computable_lem_807 (.const 2) (computable_lem_515 hs hD)) hs)
    (computable_lem_807 (computable_lem_529 (computable_lem_844 hs hD) (.const 1)) hE)

private theorem computable_lem_608 {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => auxDef_918 (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computable_lem_458 hs hD hE
  have hH : Computable fun a => auxDef_5457 (s a) (m a) (D a) (E a) (h a) := by
    unfold auxDef_5457
    exact computable_lem_169 hn (computable_lem_764
      (computable_lem_787 (computable_lem_807 (.const 2) (computable_lem_515 hs hD)) hs)
      (computable_lem_844 hs hD)
      (computable_lem_281 hs hm hD (computable_lem_481 hE hh hn)))
  unfold auxDef_918
  exact computable_lem_807 (computable_lem_529 hn (.const 1))
    (computable_lem_787 (.const 3) (computable_lem_807 (computable_lem_807 (.const 2) hd) hH))

private theorem computable_lem_873 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    auxDef_918 q.2 q.1.2 (2 * q.1.2)
      (auxDef_9929 q.1.2 (auxDef_11550 q.1.2 q.2 (2 * (2 * q.1.1.2) * auxDef_661 q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * auxDef_661 q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    computable_lem_807 (.const 2) (computable_lem_807 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => auxDef_661 q.2 := computable_lem_856 hd
  have h_step_6004 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * auxDef_661 q.2 :=
    computable_lem_807 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := computable_lem_807 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      auxDef_9929 q.1.2 (auxDef_11550 q.1.2 q.2 (2 * (2 * q.1.1.2) * auxDef_661 q.2)) :=
    computable_lem_167 hn (computable_lem_45 hn hd h_step_6004)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * auxDef_661 q.2 + 2 :=
    computable_lem_529 (computable_lem_529 hb h_step_6004) (.const 2)
  exact computable_lem_608 hd hn h2n hD hk hh

private theorem computable_lem_165 : Computable₂ finsetDef_412 := by
  have aux_sym_7472 : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      auxDef_918 d q.2 (2 * q.2)
        (auxDef_9929 q.2 (auxDef_11550 q.2 d (2 * (2 * q.1.2) * auxDef_661 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * auxDef_661 d + 2) :=
    computable_finset_lem_2 (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => auxDef_918 d q.2 (2 * q.2)
        (auxDef_9929 q.2 (auxDef_11550 q.2 d (2 * (2 * q.1.2) * auxDef_661 d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * auxDef_661 d + 2))
      (computable_lem_529 (computable_lem_576 (Computable.fst.comp .fst)) (.const 1))
      computable_lem_873
  exact computable_finset_lem_2 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      auxDef_918 d n (2 * n)
        (auxDef_9929 n (auxDef_11550 n d (2 * (2 * p.2) * auxDef_661 d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * auxDef_661 d + 2))
    (computable_lem_529 .fst (.const 1)) aux_sym_7472

theorem computable_lem_605 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (auxDef_9004 B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computable_lem_529 (computable_lem_165.comp .fst hB) (.const 1))

end aux_sym_5167.AuxNs191.AuxNs80
