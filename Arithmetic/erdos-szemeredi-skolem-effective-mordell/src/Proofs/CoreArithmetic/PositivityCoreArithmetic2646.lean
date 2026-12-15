import Proofs.CoreArithmetic.PositivityCoreArithmetic622

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2

def coreArithmeticDef_2646 (k b : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    IsFinrankCoeffNatDegNePred d n (2 * n)
      (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d (2 * (2 * b) * torsionBound d))) k
      (2 * (2 * b) + 2 * (2 * b) * torsionBound d + 2)

def coreArithmeticDef_1884 (B N : ℕ → ℕ → ℕ) (k H : ℕ) : ℕ :=
  max (N k H) (coreArithmeticDef_2646 k (B k H) + 1)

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

private theorem computable_eq_lem_1312 {d : α → ℕ} (hd : Computable d) :
    Computable fun a => torsionBound (d a) := by
  unfold torsionBound
  exact computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) hd) (computable_eq_lem_818 hd (.const 1))

private theorem computable_eq_lem_738 {E h n : α → ℕ} (hE : Computable E) (hh : Computable h)
    (hn : Computable n) : Computable fun a => IsCoeffNatDegLePred (E a) (h a) (n a) := by
  unfold IsCoeffNatDegLePred
  exact computable_eq_lem_1218 (computable_eq_lem_818 hE (.const 1))
    (computable_eq_lem_818 (computable_eq_lem_818 hh (computable_eq_lem_1218 hE hn)) (.const 1))

private theorem computable_eq_lem_290 {n H : α → ℕ} (hn : Computable n)
    (hH : Computable H) : Computable fun a => IsCoeffNatDegLePred10 (n a) (H a) := by
  unfold IsCoeffNatDegLePred10
  exact computable_eq_lem_1218 (computable_eq_lem_818 hn (.const 1))
    (computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_818 hH
      (computable_eq_lem_1218 (computable_eq_lem_818 hn (.const 1)) hn))
      (computable_eq_lem_1218 (computable_eq_lem_1184 (.const 3) (computable_eq_lem_818 hn (.const 1)))
        (computable_eq_lem_818 hn (.const 1)))) (.const 1))

private theorem computable_eq_lem_708 {s D E : α → ℕ} (hs : Computable s)
    (hD : Computable D) (hE : Computable E) :
    Computable fun a => coreArithmeticDef_622 (s a) (D a) (E a) := by
  unfold coreArithmeticDef_622
  exact computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) (computable_eq_lem_796 hs hD)) hs)
    (computable_eq_lem_1218 (computable_eq_lem_818 (computable_eq_lem_1288 hs hD) (.const 1)) hE)

private theorem computable_eq_lem_956 {d s m D E h : α → ℕ} (hd : Computable d)
    (hs : Computable s) (hm : Computable m) (hD : Computable D) (hE : Computable E)
    (hh : Computable h) :
    Computable fun a => IsFinrankCoeffNatDegNePred (d a) (s a) (m a) (D a) (E a) (h a) := by
  have hn := computable_eq_lem_708 hs hD hE
  have hH : Computable fun a => coreArithmeticDef_1134 (s a) (m a) (D a) (E a) (h a) := by
    unfold coreArithmeticDef_1134
    exact computable_eq_lem_290 hn (computable_eq_lem_1142
      (computable_eq_lem_1184 (computable_eq_lem_1218 (.const 2) (computable_eq_lem_796 hs hD)) hs)
      (computable_eq_lem_1288 hs hD)
      (computable_eq_lem_462 hs hm hD (computable_eq_lem_738 hE hh hn)))
  unfold IsFinrankCoeffNatDegNePred
  exact computable_eq_lem_1218 (computable_eq_lem_818 hn (.const 1))
    (computable_eq_lem_1184 (.const 3) (computable_eq_lem_1218 (computable_eq_lem_1218 (.const 2) hd) hH))

private theorem core_arithmetic_eq_of_computable_lem_120 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
    IsFinrankCoeffNatDegNePred q.2 q.1.2 (2 * q.1.2)
      (linearRecurrenceDef_158 q.1.2 (linearRecurrenceDef_194 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound q.2)))
      q.1.1.1 (2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound q.2 + 2) := by
  have hk : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Computable.fst.comp (Computable.fst.comp .fst)
  have hb : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) :=
    computable_eq_lem_1218 (.const 2) (computable_eq_lem_1218 (.const 2)
      (Computable.snd.comp (Computable.fst.comp .fst)))
  have hn : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.1.2 := Computable.snd.comp .fst
  have hd : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => q.2 := .snd
  have hT : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => torsionBound q.2 := computable_eq_lem_1312 hd
  have h_step_hyp_6868 : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * (2 * q.1.1.2) * torsionBound q.2 :=
    computable_eq_lem_1218 hb hT
  have h2n : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ => 2 * q.1.2 := computable_eq_lem_1218 (.const 2) hn
  have hD : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      linearRecurrenceDef_158 q.1.2 (linearRecurrenceDef_194 q.1.2 q.2 (2 * (2 * q.1.1.2) * torsionBound q.2)) :=
    computable_eq_lem_288 hn (computable_eq_lem_110 hn hd h_step_hyp_6868)
  have hh : Computable fun q : ((ℕ × ℕ) × ℕ) × ℕ =>
      2 * (2 * q.1.1.2) + 2 * (2 * q.1.1.2) * torsionBound q.2 + 2 :=
    computable_eq_lem_818 (computable_eq_lem_818 hb h_step_hyp_6868) (.const 2)
  exact computable_eq_lem_956 hd hn h2n hD hk hh

private theorem computable_eq_lem_284 : Computable₂ coreArithmeticDef_2646 := by
  have core_arithmetic_prop_lem_2620 : Computable fun q : (ℕ × ℕ) × ℕ => (Finset.range (q.1.1.factorial + 1)).sup fun d =>
      IsFinrankCoeffNatDegNePred d q.2 (2 * q.2)
        (linearRecurrenceDef_158 q.2 (linearRecurrenceDef_194 q.2 d (2 * (2 * q.1.2) * torsionBound d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound d + 2) :=
    computable_eq_lem_716 (N := fun q : (ℕ × ℕ) × ℕ => q.1.1.factorial + 1)
      (F := fun q d => IsFinrankCoeffNatDegNePred d q.2 (2 * q.2)
        (linearRecurrenceDef_158 q.2 (linearRecurrenceDef_194 q.2 d (2 * (2 * q.1.2) * torsionBound d))) q.1.1
        (2 * (2 * q.1.2) + 2 * (2 * q.1.2) * torsionBound d + 2))
      (computable_eq_lem_818 (computable_eq_lem_900 (Computable.fst.comp .fst)) (.const 1))
      core_arithmetic_eq_of_computable_lem_120
  exact computable_eq_lem_716 (N := fun p : ℕ × ℕ => p.1 + 1)
    (F := fun p n => (Finset.range (p.1.factorial + 1)).sup fun d =>
      IsFinrankCoeffNatDegNePred d n (2 * n)
        (linearRecurrenceDef_158 n (linearRecurrenceDef_194 n d (2 * (2 * p.2) * torsionBound d))) p.1
        (2 * (2 * p.2) + 2 * (2 * p.2) * torsionBound d + 2))
    (computable_eq_lem_818 .fst (.const 1)) core_arithmetic_prop_lem_2620

theorem computable_prop_lem_116 {B N : ℕ → ℕ → ℕ} (hB : Computable₂ B) (hN : Computable₂ N) :
    Computable₂ (coreArithmeticDef_1884 B N) :=
  Primrec.nat_max.to_comp.comp hN
    (computable_eq_lem_818 (computable_eq_lem_284.comp .fst hB) (.const 1))

end Arithmetic2.Roth.Positivity
