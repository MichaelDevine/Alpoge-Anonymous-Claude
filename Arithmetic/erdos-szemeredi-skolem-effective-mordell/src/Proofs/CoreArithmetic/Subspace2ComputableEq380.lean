module

public import Proofs.WittSubspace.Subspace2AbsStruct102

@[expose] public section

namespace Arithmetic2.Roth.Subspace2

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_abs_eq_lem_10 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem computable_eq_lem_900 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_abs_eq_lem_10.to_comp.comp hf

private theorem computable_eq_lem_140 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => coreArithmeticDef_2310 (f a) (g a) := by
  unfold coreArithmeticDef_2310
  exact computable_eq_lem_1218 (computable_eq_lem_900 hf)
    (computable_eq_lem_1184 (computable_eq_lem_818 hg (Computable.const 1)) hf)

private theorem computable_eq_lem_246 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => coreArithmeticDef_2388 (f a) (g a) := by
  unfold coreArithmeticDef_2388
  exact computable_eq_lem_1218 (computable_eq_lem_1218 (computable_eq_lem_818 hf (Computable.const 1))
    (computable_eq_lem_140 hf hg)) (computable_eq_lem_818 hg (Computable.const 1))

private theorem computable_eq_lem_72 {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => sumDef_110 A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computable_eq_lem_818 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold sumDef_110
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computable_eq_lem_1028 {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => coreArithmeticDef_540 A (s a) (G a) (P a) := by
  unfold coreArithmeticDef_540
  have hs1 := computable_eq_lem_818 hs (Computable.const 1)
  exact computable_eq_lem_1218 (computable_eq_lem_1184 (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 2)
    (computable_eq_lem_1184 hG hs1)) (computable_eq_lem_1184 hP hs1)) (computable_eq_lem_72 hA hs)) hG

private theorem computable_eq_lem_164 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => abs_eq_lem_1468 A (s a) (L a) (H a) := by
  unfold abs_eq_lem_1468
  have hF := computable_eq_lem_140 hL hH
  exact computable_eq_lem_818 (computable_eq_lem_818 hF (computable_eq_lem_900 hF))
    (computable_eq_lem_1218 (computable_eq_lem_818 hs (Computable.const 2))
      (computable_eq_lem_1028 hA hs (computable_eq_lem_246 hL hH)
        (computable_eq_lem_818 hH (Computable.const 1))))

private theorem computable_eq_lem_576 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => coreArithmeticDef_1766 A (s a) (L a) (H a) := by
  unfold coreArithmeticDef_1766
  have h_le_hyp_1782 := computable_eq_lem_818 hH (Computable.const 1)
  exact computable_eq_lem_818 h_le_hyp_1782 (computable_eq_lem_1218 (computable_eq_lem_1218 hs h_le_hyp_1782)
    (computable_eq_lem_1184 h_le_hyp_1782 (computable_eq_lem_164 hA hs hL hH)))

theorem computable_eq_lem_388 : IsComputableEqPred128 := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold matrixDef_480
  have hF := computable_eq_lem_140 hL hH
  exact computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_164 hA hs hL hH) hF)
    (computable_eq_lem_1218 (computable_eq_lem_1218 hL hF) (computable_eq_lem_818 (computable_eq_lem_576 hA hs hL hH)
      (computable_eq_lem_1218 (computable_eq_lem_1218 hD (computable_eq_lem_818 hH (Computable.const 1))) hF)))

end Arithmetic2.Roth.Subspace2
