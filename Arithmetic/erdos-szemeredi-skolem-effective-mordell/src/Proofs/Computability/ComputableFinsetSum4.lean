module

public import Proofs.NumberField.NumberFieldPlaceMvpoly108

@[expose] public section

namespace aux_sym_5167.AuxNs191.AuxNs380

variable {α : Type} [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_lem_722 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [id_eq] at ih ⊢
    rw [Nat.factorial_succ, ← ih]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_576 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_lem_722.to_comp.comp hf

private theorem computable_lem_64 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => aux_decl_894 (f a) (g a) := by
  unfold aux_decl_894
  exact computable_lem_807 (computable_lem_576 hf)
    (computable_lem_787 (computable_lem_529 hg (Computable.const 1)) hf)

private theorem computable_lem_138 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => auxDef_11604 (f a) (g a) := by
  unfold auxDef_11604
  exact computable_lem_807 (computable_lem_807 (computable_lem_529 hf (Computable.const 1))
    (computable_lem_64 hf hg)) (computable_lem_529 hg (Computable.const 1))

private theorem computable_lem_22 {A : ℕ → ℕ} (hA : Computable A) {f : α → ℕ}
    (hf : Computable f) : Computable fun a => finsetSumDef_16 A (f a) := by
  have hrec : Computable fun s : ℕ =>
      Nat.rec (motive := fun _ => ℕ) (A 0) (fun y sum => sum + A (y + 1)) s :=
    Computable.nat_rec Computable.id (Computable.const (A 0))
      (computable_lem_529 (Computable.snd.comp Computable.snd)
        (hA.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine (hrec.comp hf).of_eq fun a => ?_
  unfold finsetSumDef_16
  induction f a with
  | zero => simp
  | succ n ih => simp only at ih ⊢; rw [Finset.sum_range_succ, ← ih]

private theorem computable_lem_660 {A : ℕ → ℕ} (hA : Computable A) {s G P : α → ℕ}
    (hs : Computable s) (hG : Computable G) (hP : Computable P) :
    Computable fun a => auxDef_2431 A (s a) (G a) (P a) := by
  unfold auxDef_2431
  have hs1 := computable_lem_529 hs (Computable.const 1)
  exact computable_lem_807 (computable_lem_787 (computable_lem_807 (computable_lem_807 (Computable.const 2)
    (computable_lem_787 hG hs1)) (computable_lem_787 hP hs1)) (computable_lem_22 hA hs)) hG

private theorem computable_lem_79 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => aux_decl_993 A (s a) (L a) (H a) := by
  unfold aux_decl_993
  have hF := computable_lem_64 hL hH
  exact computable_lem_529 (computable_lem_529 hF (computable_lem_576 hF))
    (computable_lem_807 (computable_lem_529 hs (Computable.const 2))
      (computable_lem_660 hA hs (computable_lem_138 hL hH)
        (computable_lem_529 hH (Computable.const 1))))

private theorem computable_lem_365 {A : ℕ → ℕ} (hA : Computable A) {s L H : α → ℕ}
    (hs : Computable s) (hL : Computable L) (hH : Computable H) :
    Computable fun a => auxDef_8415 A (s a) (L a) (H a) := by
  unfold auxDef_8415
  have h_step_6656 := computable_lem_529 hH (Computable.const 1)
  exact computable_lem_529 h_step_6656 (computable_lem_807 (computable_lem_807 hs h_step_6656)
    (computable_lem_787 h_step_6656 (computable_lem_79 hA hs hL hH)))

theorem aux_lem_9360 : computableDef_157 := by
  intro A hA
  have hs : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hL : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
  have hD : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have hH : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  unfold auxDef_6646
  have hF := computable_lem_64 hL hH
  exact computable_lem_529 (computable_lem_529 (computable_lem_79 hA hs hL hH) hF)
    (computable_lem_807 (computable_lem_807 hL hF) (computable_lem_529 (computable_lem_365 hA hs hL hH)
      (computable_lem_807 (computable_lem_807 hD (computable_lem_529 hH (Computable.const 1))) hF)))

end aux_sym_5167.AuxNs191.AuxNs380
