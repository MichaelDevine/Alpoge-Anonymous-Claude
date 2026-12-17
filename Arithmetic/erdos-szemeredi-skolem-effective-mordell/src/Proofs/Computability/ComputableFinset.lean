module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly57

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

private theorem computable_lem_489 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem computable_lem_494 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem computable_lem_838 {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => auxDef_3594 (d a) (h a) := by
  unfold auxDef_3594
  exact computable_lem_807 (.const 2) (computable_lem_787 (.const 3)
    (computable_lem_807 hd (computable_lem_529 (computable_lem_807 (.const 4) hh) (.const 1))))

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

private theorem computable_lem_291 {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => auxDef_5308 (k a) (H a) := by
  unfold auxDef_5308
  exact computable_lem_807 (computable_lem_807 (.const 8) (computable_lem_787 hk (.const 3)))
    (computable_lem_529 hH (.const 1))

private theorem computable_lem_750 {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => auxDef_9933 (k a) (H a) (d a) := by
  have h₁ := computable_lem_291 hk hH
  have h₂ := computable_lem_856 hd
  unfold auxDef_9933
  exact computable_lem_807 hk (computable_lem_529 (computable_lem_529 h₁ (computable_lem_807 h₂ hH)) (.const 1))

private theorem computable_lem_827 {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => auxDef_10772 (n a) (d a) (h a) := by
  have hL := computable_lem_856 hd
  have hν : Computable fun a => 2 * h a * auxDef_661 (d a) :=
    computable_lem_807 (computable_lem_807 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * auxDef_661 (d a) + 2 :=
    computable_lem_529 (computable_lem_529 (computable_lem_807 (.const 2) hh) hν) (.const 2)
  have hδ := computable_lem_191 hd hn (computable_lem_807 (.const 2) hn)
    (computable_lem_167 hn (computable_lem_45 hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * auxDef_661 (d a) + 2)) *
      auxDef_1116 (d a) (n a) (2 * n a)
        (auxDef_9929 (n a) (auxDef_11550 (n a) (d a) (2 * h a * auxDef_661 (d a))))
        (2 * h a + 2 * h a * auxDef_661 (d a) + 2) + 1 :=
    computable_lem_529 (computable_lem_807 (computable_lem_807 (computable_lem_807 (.const 2) hn)
      (computable_lem_787 (.const 3) (computable_lem_807 hd hc))) hδ) (.const 1)
  have hR := computable_lem_296 hn hk
  have hW := computable_lem_592 hn hk (computable_lem_787 (.const 3)
    (computable_lem_807 hd (computable_lem_529 (computable_lem_807 (computable_lem_807 hn hR) hν)
      (.const 1))))
  unfold auxDef_10772
  exact computable_lem_807 (computable_lem_807 (.const 2) hL) (computable_lem_529 hW (.const 2))

private theorem computable_lem_557 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => finsetDef_235 A (n a) (d a) (h a) (D a) := by
  have hG := computable_lem_838 hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * auxDef_3594 (d a) (h a) * n a * h a)) := by
    refine computable_finset_lem_2 (computable_lem_529 hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => auxDef_3594 (d p.1) (h p.1) := hG.comp .fst
    exact computable_lem_489 hA .snd (.const 0) hd'
      (computable_lem_807 (computable_lem_807 (computable_lem_807 (.const 2) hG') hn') hh')
  unfold finsetDef_235
  exact computable_lem_529 (computable_lem_529 (computable_lem_807 hsup (computable_lem_529 (computable_lem_529
    (.const 1) (computable_lem_807 (computable_lem_807 (.const 2) hn) hh)) hD))
    (computable_lem_807 (computable_lem_807 (.const 2) hG)
      (computable_lem_529 hn (computable_lem_807 (computable_lem_807 (.const 2) hd) hh))))
    (.const 1)

private theorem computable_lem_790
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => finsetDef_235 A p.2 p.1.2
      (auxDef_9933 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have h_step_47210 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact computable_lem_557 hA .snd hd (computable_lem_750 hk' h_step_47210 hd)
    (computable_lem_807 (computable_lem_494 hC hk' hd)
      (computable_lem_529 (.const 1) (computable_lem_807 hk' h_step_47210)))

private theorem computable_lem_520
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => finsetDef_329 A C (k a) (H a) := by
  have aux_sym_6262 : Computable fun p : α × ℕ => auxDef_661 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => finsetDef_235 A n p.2
        (auxDef_9933 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    computable_lem_807 (computable_lem_856 .snd)
      (computable_lem_529 (computable_finset_lem_2 (computable_lem_529 (hk.comp .fst)
        (.const 1)) (computable_lem_790 hA hC hk hH)) (.const 1))
  unfold finsetDef_329
  exact computable_finset_lem_2 (computable_lem_529 (computable_lem_576 hk) (.const 1)) aux_sym_6262

private theorem computable_lem_594
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => finsetDef_59 A C (k a) (H a) := by
  have h_step_12338 : Computable fun p : (α × ℕ) × ℕ => finsetDef_235 A p.2 p.1.2
      (auxDef_9933 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      auxDef_10772 p.2 p.1.2 (auxDef_9933 (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have h_step_47210 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact computable_lem_529 (computable_lem_790 hA hC hk hH)
      (computable_lem_827 .snd hd (computable_lem_750 hk' h_step_47210 hd))
  have aux_sym_6262 : Computable fun p : α × ℕ => auxDef_661 p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => finsetDef_235 A n p.2
        (auxDef_9933 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        auxDef_10772 n p.2 (auxDef_9933 (k p.1) (H p.1) p.2)) + 1) :=
    computable_lem_807 (computable_lem_856 .snd)
      (computable_lem_529 (computable_finset_lem_2 (computable_lem_529 (hk.comp .fst)
        (.const 1)) h_step_12338) (.const 1))
  unfold finsetDef_59
  exact computable_finset_lem_2 (computable_lem_529 (computable_lem_576 hk) (.const 1)) aux_sym_6262

theorem aux_lem_9729 : computableDef_5 := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨computable_lem_520 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    computable_lem_594 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end aux_sym_5167.AuxNs191.AuxNs380
