import Proofs.AbelianHeights.PositivityAbelianHeights464

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2

def coreArithmeticDef_1368 (B : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    abelianHeightsDef_464 n d (2 * B k H)

def coreArithmeticDef_642 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) ((Finset.range (k + 1)).sup (fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    abelianHeightsDef_372 n d (2 * B k H) * k * k * 3 ^ (d * (2 * B k H))) + 1)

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

private theorem computable_eq_lem_664 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => abelianHeightsDef_464 (n a) (d a) (h a) := by
  have hL := computable_eq_lem_1312 hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 (.const 2) hh) hν) (.const 2)
  have hδ := computable_eq_lem_328 hd hn (computable_eq_lem_1218 (.const 2) hn)
    (computable_eq_lem_288 hn (computable_eq_lem_110 hn hd hν)) hc
  have hk : Computable fun a => 4 * n a * 3 ^ (d a * (2 * h a + 2 * h a * torsionBound (d a) + 2)) *
      linearRecurrenceDef_18 (d a) (n a) (2 * n a)
        (linearRecurrenceDef_158 (n a) (linearRecurrenceDef_194 (n a) (d a) (2 * h a * torsionBound (d a))))
        (2 * h a + 2 * h a * torsionBound (d a) + 2) + 1 :=
    computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 4) hn)
      (computable_eq_lem_1184 (.const 3) (computable_eq_lem_1218 hd hc))) hδ) (.const 1)
  have hR := computable_eq_lem_480 hn hk
  have hW := computable_eq_lem_926 hn hk (computable_eq_lem_1184 (.const 3)
    (computable_eq_lem_1218 hd (computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1218 hn hR) hν)
      (.const 1))))
  unfold abelianHeightsDef_464
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hL) (computable_eq_lem_818 hW (.const 2))

private theorem computable_eq_lem_772 {n d h : α → ℕ} (hn : Computable n)
    (hd : Computable d) (hh : Computable h) :
    Computable fun a => abelianHeightsDef_372 (n a) (d a) (h a) := by
  have hL := computable_eq_lem_1312 hd
  have hν : Computable fun a => 2 * h a * torsionBound (d a) :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hh) hL
  have hc : Computable fun a => 2 * h a + 2 * h a * torsionBound (d a) + 2 :=
    computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 (.const 2) hh) hν) (.const 2)
  have hδ := computable_eq_lem_328 hd hn (computable_eq_lem_1218 (.const 2) hn)
    (computable_eq_lem_288 hn (computable_eq_lem_110 hn hd hν)) hc
  unfold abelianHeightsDef_372
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (.const 4) hδ) (computable_eq_lem_1184 (.const 3) (computable_eq_lem_1218 hd hh))

theorem computable_prop_lem_128 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable₂ (coreArithmeticDef_1368 B) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_eq_lem_1218 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have core_arithmetic_prop_lem_2620 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => abelianHeightsDef_464 p.2 d (2 * B p.1.1 p.1.2) :=
    computable_eq_lem_716 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => abelianHeightsDef_464 p.2 d (2 * B p.1.1 p.1.2))
      (computable_eq_lem_818 (computable_eq_lem_900 (Computable.fst.comp .fst)) (.const 1))
      (computable_eq_lem_664 (Computable.snd.comp .fst) .snd hh)
  exact computable_eq_lem_716 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      abelianHeightsDef_464 n d (2 * B p.1 p.2))
    (computable_eq_lem_818 .fst (.const 1)) core_arithmetic_prop_lem_2620

theorem computable_prop_lem_132 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (coreArithmeticDef_642 B N) := by
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * B q.1.1.1 q.1.1.2 :=
    computable_eq_lem_1218 (.const 2) (hB.comp (Computable.fst.comp (Computable.fst.comp .fst))
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have h_abs_hyp_36 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      abelianHeightsDef_372 q.1.2 q.2 (2 * B q.1.1.1 q.1.1.2) * q.1.1.1 * q.1.1.1 *
        3 ^ (q.2 * (2 * B q.1.1.1 q.1.1.2)) :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_1218
      (computable_eq_lem_772 (Computable.snd.comp .fst) .snd hh) hk) hk)
      (computable_eq_lem_1184 (.const 3) (computable_eq_lem_1218 .snd hh))
  have core_arithmetic_prop_lem_2620 : Computable fun p : (ℕ × ℕ) × ℕ => (Finset.range (p.1.1.factorial + 1)).sup
      fun d => abelianHeightsDef_372 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)) :=
    computable_eq_lem_716 (N := fun p : (ℕ × ℕ) × ℕ => p.1.1.factorial + 1)
      (F := fun p d => abelianHeightsDef_372 p.2 d (2 * B p.1.1 p.1.2) * p.1.1 * p.1.1 *
        3 ^ (d * (2 * B p.1.1 p.1.2)))
      (computable_eq_lem_818 (computable_eq_lem_900 (Computable.fst.comp .fst)) (.const 1)) h_abs_hyp_36
  have hout : Computable fun p : ℕ × ℕ => (Finset.range (p.1 + 1)).sup fun n =>
      (Finset.range (p.1.factorial + 1)).sup fun d =>
        abelianHeightsDef_372 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)) :=
    computable_eq_lem_716 (N := fun p : ℕ × ℕ => p.1 + 1)
      (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
        abelianHeightsDef_372 n d (2 * B p.1 p.2) * p.1 * p.1 * 3 ^ (d * (2 * B p.1 p.2)))
      (computable_eq_lem_818 .fst (.const 1)) core_arithmetic_prop_lem_2620
  exact Primrec.nat_max.to_comp.comp hN (computable_eq_lem_818 hout (.const 1))

end Arithmetic2.Roth.Positivity
