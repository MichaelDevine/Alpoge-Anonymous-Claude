module
public import Proofs.ArtinGalois.Subspace2FinrankStruct34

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

private theorem computable_eq_lem_716 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computable_eq_lem_746 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {f₁ f₂ f₃ f₄ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂)
    (h₃ : Computable f₃) (h₄ : Computable f₄) :
    Computable fun a => A (f₁ a) (f₂ a) (f₃ a) (f₄ a) :=
  hA.comp (h₁.pair (h₂.pair (h₃.pair h₄)))

private theorem computable_eq_lem_756 {C : ℕ → ℕ → ℕ}
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2)
    {f₁ f₂ : α → ℕ} (h₁ : Computable f₁) (h₂ : Computable f₂) :
    Computable fun a => C (f₁ a) (f₂ a) :=
  hC.comp (h₁.pair h₂)

private theorem computable_eq_lem_1274 {d h : α → ℕ} (hd : Computable d)
    (hh : Computable h) :
    Computable fun a => linearRecurrenceDef_52 (d a) (h a) := by
  unfold linearRecurrenceDef_52
  exact computable_eq_lem_1218 (.const 2) (computable_eq_lem_1184 (.const 3)
    (computable_eq_lem_1218 hd (computable_eq_lem_818 (computable_eq_lem_1218 (.const 4) hh) (.const 1))))

private theorem computable_eq_lem_608 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => linearRecurrenceDef_144 (d a) := by
  unfold linearRecurrenceDef_144
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 4) (computable_eq_lem_1184 hd (.const 2)))
    (computable_eq_lem_1184 (computable_eq_lem_818 (computable_eq_lem_1184 (.const 2)
      (computable_eq_lem_818 hd (.const 2))) (.const 1)) (computable_eq_lem_818 hd (.const 1)))

private theorem computable_eq_lem_110 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => linearRecurrenceDef_194 (n a) (d a) (h a) := by
  have hL := computable_eq_lem_608 hd
  unfold linearRecurrenceDef_194
  exact computable_eq_lem_818 (computable_eq_lem_1184 (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218
    (computable_eq_lem_1218 hn hh) hL) (computable_eq_lem_1218 (.const 2) hn)) (.const 2)) hn)
    (.const 1)

private theorem computable_eq_lem_288 {n b : α → ℕ} (hn : Computable n)
    (hb : Computable b) :
    Computable fun a => linearRecurrenceDef_158 (n a) (b a) := by
  unfold linearRecurrenceDef_158
  exact computable_eq_lem_1218 (computable_eq_lem_900 hn) (computable_eq_lem_1184 (computable_eq_lem_818 hb (.const 1)) hn)

private theorem computable_eq_lem_480 {n k : α → ℕ} (hn : Computable n) (hk : Computable k) :
    Computable fun a => linearRecurrenceDef_128 (n a) (k a) := by
  unfold linearRecurrenceDef_128
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 16)
    (computable_eq_lem_1184 (computable_eq_lem_818 hn (.const 1)) (.const 2)))
    (computable_eq_lem_1184 hk (.const 4))

private theorem computable_eq_lem_926 {n k κ : α → ℕ} (hn : Computable n)
    (hk : Computable k) (hκ : Computable κ) :
    Computable fun a => linearRecurrenceDef_210 (n a) (k a) (κ a) := by
  have hR := computable_eq_lem_480 hn hk
  unfold linearRecurrenceDef_210
  exact computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 4) hκ)
    (computable_eq_lem_1184 (computable_eq_lem_818 (computable_eq_lem_1218 (.const 2) hR) (.const 1)) hn))
    (.const 1)

private theorem computable_eq_lem_796 {s D : α → ℕ} (hs : Computable s) (hD : Computable D) :
    Computable fun a => linearRecurrenceDef_132 (s a) (D a) := by
  unfold linearRecurrenceDef_132
  exact computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hs) hD) (.const 1)

private theorem computable_eq_lem_1288 {s D : α → ℕ} (hs : Computable s)
    (hD : Computable D) :
    Computable fun a => linearRecurrenceDef_234 (s a) (D a) := by
  unfold linearRecurrenceDef_234
  exact computable_eq_lem_1218 (computable_eq_lem_818 (computable_eq_lem_1218 hs (computable_eq_lem_818 (computable_eq_lem_818
    (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hs) hD) (computable_eq_lem_1218 (.const 2) hD))
    (.const 1))) (.const 1)) (computable_eq_lem_818 hs (.const 1))

private theorem computable_eq_lem_462 {s m D h : α → ℕ} (hs : Computable s) (hm : Computable m)
    (hD : Computable D) (hh : Computable h) :
    Computable fun a => polyMatrixDef (s a) (m a) (D a) (h a) := by
  have hT := computable_eq_lem_1288 hs hD
  unfold polyMatrixDef
  exact computable_eq_lem_1218 hm (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218
    (computable_eq_lem_1184 (computable_eq_lem_818 hm (.const 1)) hT)
    (computable_eq_lem_818 (computable_eq_lem_1218 hT (computable_eq_lem_818 (computable_eq_lem_818 hh hD) (.const 1)))
      (.const 1))) hh) (.const 1))

private theorem computable_eq_lem_1142 {N T h : α → ℕ} (hN : Computable N) (hT : Computable T)
    (hh : Computable h) : Computable fun a => linearRecurrenceDef_114 (N a) (T a) (h a) := by
  unfold linearRecurrenceDef_114
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_900 hN)
    (computable_eq_lem_1184 (computable_eq_lem_818 hT (.const 2)) hN))
    (computable_eq_lem_818 (computable_eq_lem_1218 hN hh) (.const 1))

private theorem computable_eq_lem_328 {d s m D h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hh : Computable h) :
    Computable fun a => linearRecurrenceDef_18 (d a) (s a) (m a) (D a) (h a) := by
  have hB := computable_eq_lem_796 hs hD
  have hN : Computable fun a => (2 * linearRecurrenceDef_132 (s a) (D a)) ^ s a :=
    computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) hB) hs
  have diff_det_eq_of_matrix_lem_6 := computable_eq_lem_1142 hN (computable_eq_lem_1288 hs hD)
    (computable_eq_lem_462 hs hm hD hh)
  unfold linearRecurrenceDef_18
  exact computable_eq_lem_1218 (computable_eq_lem_818 hN (.const 1)) (computable_eq_lem_1184 (.const 3)
    (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hd) diff_det_eq_of_matrix_lem_6))

private theorem computable_eq_lem_1312 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) hd) (computable_eq_lem_818 hd (.const 1))

private theorem computable_eq_lem_474 {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun a => linearRecurrenceDef_94 (k a) (H a) := by
  unfold linearRecurrenceDef_94
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 8) (computable_eq_lem_1184 hk (.const 3)))
    (computable_eq_lem_818 hH (.const 1))

private theorem computable_eq_lem_1124 {k H d : α → ℕ} (hk : Computable k) (hH : Computable H)
    (hd : Computable d) : Computable fun a => linearRecurrenceDef_160 (k a) (H a) (d a) := by
  have h₁ := computable_eq_lem_474 hk hH
  have h₂ := computable_eq_lem_1312 hd
  unfold linearRecurrenceDef_160
  exact computable_eq_lem_1218 hk (computable_eq_lem_818 (computable_eq_lem_818 h₁ (computable_eq_lem_1218 h₂ hH)) (.const 1))

private theorem computable_eq_lem_1260 {n d h : α → ℕ} (hn : Computable n) (hd : Computable d)
    (hh : Computable h) : Computable fun a => linearRecurrenceDef_178 (n a) (d a) (h a) := by
  have hL := computable_eq_lem_1312 hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 (.const 2) hh) hν) (.const 2)
  have hδ := computable_eq_lem_328 hd hn (computable_eq_lem_1218 (.const 2) hn)
    (computable_eq_lem_288 hn (computable_eq_lem_110 hn hd hν)) hc
  have hk : Computable fun a => 2 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound (d a) + 2)) *
      linearRecurrenceDef_18 (d a) (n a) (2 * n a)
        (linearRecurrenceDef_158 (n a) (linearRecurrenceDef_194 (n a) (d a) (2 * h a * torsionBound (d a))))
        (2 * h a + 2 * h a * torsionBound (d a) + 2) + 1 :=
    computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hn)
      (computable_eq_lem_1184 (.const 3) (computable_eq_lem_1218 hd hc))) hδ) (.const 1)
  have hR := computable_eq_lem_480 hn hk
  have hW := computable_eq_lem_926 hn hk (computable_eq_lem_1184 (.const 3)
    (computable_eq_lem_1218 hd (computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 hn hR) hν)
      (.const 1))))
  unfold linearRecurrenceDef_178
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hL) (computable_eq_lem_818 hW (.const 2))

private theorem computable_eq_lem_872 {A : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    {n d h D : α → ℕ} (hn : Computable n) (hd : Computable d) (hh : Computable h)
    (hD : Computable D) : Computable fun a => linearRecurrenceDef_124 A (n a) (d a) (h a) (D a) := by
  have hG := computable_eq_lem_1274 hd hh
  have hsup : Computable fun a => (Finset.range (n a + 1)).sup
      (fun n' => A n' 0 (d a) (2 * linearRecurrenceDef_52 (d a) (h a) * n a * h a)) := by
    refine computable_eq_lem_716 (computable_eq_lem_818 hn (.const 1)) ?_
    have hn' : Computable fun p : α × ℕ => n p.1 := hn.comp .fst
    have hd' : Computable fun p : α × ℕ => d p.1 := hd.comp .fst
    have hh' : Computable fun p : α × ℕ => h p.1 := hh.comp .fst
    have hG' : Computable fun p : α × ℕ => linearRecurrenceDef_52 (d p.1) (h p.1) := hG.comp .fst
    exact computable_eq_lem_746 hA .snd (.const 0) hd'
      (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hG') hn') hh')
  unfold linearRecurrenceDef_124
  exact computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 hsup (computable_eq_lem_818 (computable_eq_lem_818
    (.const 1) (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hn) hh)) hD))
    (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hG)
      (computable_eq_lem_818 hn (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hd) hh))))
    (.const 1)

private theorem core_arithmetic_eq_of_computable_lem_102
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) :
    Computable fun p : (α × ℕ) × ℕ => linearRecurrenceDef_124 A p.2 p.1.2
      (linearRecurrenceDef_160 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) := by
  have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
    hk.comp (Computable.fst.comp .fst)
  have h_lt_hyp_1960 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
    hH.comp (Computable.fst.comp .fst)
  have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
  exact computable_eq_lem_872 hA .snd hd (computable_eq_lem_1124 hk' h_lt_hyp_1960 hd)
    (computable_eq_lem_1218 (computable_eq_lem_756 hC hk' hd)
      (computable_eq_lem_818 (.const 1) (computable_eq_lem_1218 hk' h_lt_hyp_1960)))

private theorem computable_eq_lem_804
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => linearRecurrenceDef_170 A C (k a) (H a) := by
  have ncard_abs_lt_of_card_lem : Computable fun p : α × ℕ => torsionBound p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => linearRecurrenceDef_124 A n p.2
        (linearRecurrenceDef_160 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1))) + 1) :=
    computable_eq_lem_1218 (computable_eq_lem_1312 .snd)
      (computable_eq_lem_818 (computable_eq_lem_716 (computable_eq_lem_818 (hk.comp .fst)
        (.const 1)) (core_arithmetic_eq_of_computable_lem_102 hA hC hk hH)) (.const 1))
  unfold linearRecurrenceDef_170
  exact computable_eq_lem_716 (computable_eq_lem_818 (computable_eq_lem_900 hk) (.const 1)) ncard_abs_lt_of_card_lem

private theorem computable_eq_lem_930
    {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) {k H : α → ℕ} (hk : Computable k)
    (hH : Computable H) : Computable fun a => linearRecurrenceDef_22 A C (k a) (H a) := by
  have h_abs_hyp_36 : Computable fun p : (α × ℕ) × ℕ => linearRecurrenceDef_124 A p.2 p.1.2
      (linearRecurrenceDef_160 (k p.1.1) (H p.1.1) p.1.2) (C (k p.1.1) p.1.2 * (1 + k p.1.1 * H p.1.1)) +
      linearRecurrenceDef_178 p.2 p.1.2 (linearRecurrenceDef_160 (k p.1.1) (H p.1.1) p.1.2) := by
    have hk' : Computable fun p : (α × ℕ) × ℕ => k p.1.1 :=
      hk.comp (Computable.fst.comp .fst)
    have h_lt_hyp_1960 : Computable fun p : (α × ℕ) × ℕ => H p.1.1 :=
      hH.comp (Computable.fst.comp .fst)
    have hd : Computable fun p : (α × ℕ) × ℕ => p.1.2 := Computable.snd.comp .fst
    exact computable_eq_lem_818 (core_arithmetic_eq_of_computable_lem_102 hA hC hk hH)
      (computable_eq_lem_1260 .snd hd (computable_eq_lem_1124 hk' h_lt_hyp_1960 hd))
  have ncard_abs_lt_of_card_lem : Computable fun p : α × ℕ => torsionBound p.2 *
      ((Finset.range (k p.1 + 1)).sup (fun n => linearRecurrenceDef_124 A n p.2
        (linearRecurrenceDef_160 (k p.1) (H p.1) p.2) (C (k p.1) p.2 * (1 + k p.1 * H p.1)) +
        linearRecurrenceDef_178 n p.2 (linearRecurrenceDef_160 (k p.1) (H p.1) p.2)) + 1) :=
    computable_eq_lem_1218 (computable_eq_lem_1312 .snd)
      (computable_eq_lem_818 (computable_eq_lem_716 (computable_eq_lem_818 (hk.comp .fst)
        (.const 1)) h_abs_hyp_36) (.const 1))
  unfold linearRecurrenceDef_22
  exact computable_eq_lem_716 (computable_eq_lem_818 (computable_eq_lem_900 hk) (.const 1)) ncard_abs_lt_of_card_lem

theorem core_arithmetic_eq_lem_7578 : IsComputableEqPred4 := by
  intro A C hA hC
  have hA' := hA.of_eq fun q : ℕ × ℕ × ℕ × ℕ =>
    show A q = A (q.1, q.2.1, q.2.2.1, q.2.2.2) from rfl
  have hC' := hC.of_eq fun q : ℕ × ℕ => show C q = C (q.1, q.2) from rfl
  exact ⟨computable_eq_lem_804 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd,
    computable_eq_lem_930 (A := fun n e d t => A (n, e, d, t))
      (C := fun n d => C (n, d)) hA' hC' .fst .snd⟩

end Arithmetic2.Roth.Subspace2
