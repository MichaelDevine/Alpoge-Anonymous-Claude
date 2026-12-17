module

public import Proofs.Polynomial.PolyPrimeComputable4

@[expose] public section

namespace AuxNs3019.AuxNs5030

variable {α : Type} [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_692 {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computable_lem_529 (computable_lem_807 (Computable.const c) hf) (Computable.const e)

private theorem computable_lem_730 {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => auxDef_3375 (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computable_lem_787
      (computable_lem_807 (computable_lem_692 hd 2 1) (computable_lem_807 (computable_lem_692 hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (computable_lem_692 hd 2 1)

private theorem computable_lem_189 {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => auxDef_6334 (d a) (H a) (b a) :=
  show Computable fun a => auxDef_3375 (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computable_lem_529 (computable_lem_730 hd hH)
      (computable_lem_807 (computable_lem_807 (Computable.const 18)
        ((computable_lem_692 hd 1 1).of_eq fun a => by rw [one_mul]))
        ((computable_lem_692 hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_lem_783 {H : α → ℕ} (hH : Computable H) :
    Computable fun a => auxDef_5464 (H a) :=
  show Computable fun a => 2 * H a + 3 from computable_lem_692 hH 2 3

private theorem computable_lem_753 {e : α → ℕ} (he : Computable e) :
    Computable fun a => auxDef_14256 (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    computable_lem_807 (Computable.const 4) ((computable_lem_692 he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computable_lem_642 {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => auxDef_1467 (e a) (b a) :=
  show Computable fun a => 12 * (auxDef_14256 (e a) + 1) * (b a + 1) from
    computable_lem_807 (computable_lem_807 (Computable.const 12)
        ((computable_lem_692 (computable_lem_753 he) 1 1).of_eq fun a => by rw [one_mul]))
      ((computable_lem_692 hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computable_lem_495 {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (aux_sym_5952 : Computable J) (hl : Computable l) :
    Computable fun a => auxDef_1113 (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computable_lem_787
      (computable_lem_807
        (computable_lem_807 ((computable_lem_692 hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computable_lem_787 ((computable_lem_692 (computable_lem_807 aux_sym_5952 hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      aux_sym_5952

private theorem computable_lem_809 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (aux_sym_5952 : Computable J) :
    Computable fun a => auxDef_7391 K (d a) (H a) (J a) := by
  have hS := computable_lem_495 hd hH aux_sym_5952 (computable_lem_783 hH)
  have h_step_46499 : Computable fun a =>
      K (J a * d a) (auxDef_1113 (d a) (H a) (J a) (auxDef_5464 (H a))) 0 :=
    hK.comp (Computable.pair (computable_lem_807 aux_sym_5952 hd) (Computable.pair hS (Computable.const 0)))
  exact computable_lem_529
    (computable_lem_807 (computable_lem_807 hS (computable_lem_787 (Computable.const 2)
      (computable_lem_807 aux_sym_5952 hd))) h_step_46499) hS

private theorem computable_lem_83 {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => auxDef_6739 (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (auxDef_14256 (e a) * auxDef_5464 (H a) + d a * auxDef_1467 (e a) (b a)) +
        auxDef_6334 (d a) (H a) (b a) from
    computable_lem_529
      (computable_lem_807
        (computable_lem_807 (Computable.const 12)
          ((computable_lem_692 hb 1 1).of_eq fun a => by rw [one_mul]))
        (computable_lem_529 (computable_lem_807 (computable_lem_753 he) (computable_lem_783 hH))
          (computable_lem_807 hd (computable_lem_642 he hb))))
      (computable_lem_189 hd hH hb)

private theorem computable_lem_376 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => auxDef_2961 K (d a) (H a) (e a) (b a) :=
  show Computable fun a => auxDef_6739 (d a) (H a) (e a) (b a) ^ (e a + 1) +
      auxDef_1467 (e a) (b a) * auxDef_5464 (H a) +
      9 * auxDef_7391 K (d a) (H a) (auxDef_1467 (e a) (b a)) *
        auxDef_6334 (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computable_lem_529
      (computable_lem_529
        (computable_lem_529
          (computable_lem_787 (computable_lem_83 hd hH he hb)
            ((computable_lem_692 he 1 1).of_eq fun a => by rw [one_mul]))
          (computable_lem_807 (computable_lem_642 he hb) (computable_lem_783 hH)))
        (computable_lem_807
          (computable_lem_807 (Computable.const 9)
            (computable_lem_809 hK hd hH (computable_lem_642 he hb)))
          (computable_lem_787 (computable_lem_189 hd hH hb) (computable_lem_692 he 4 5))))
      (Computable.const 1)

private theorem computable_lem_869 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => auxDef_7861 K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => auxDef_2961 K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * auxDef_6334 (d a) (H a) (b a))) ^ (e a + 1) from
    computable_lem_529 (computable_lem_376 hK hd hH he hb)
      (computable_lem_787
        (computable_lem_807
          (computable_lem_807 (Computable.const 3)
            ((computable_lem_692 hb 1 1).of_eq fun a => by rw [one_mul]))
          (computable_lem_787 (Computable.const 4)
            (computable_lem_807 hk (computable_lem_189 hd hH hb))))
        ((computable_lem_692 he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_lem_228 {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => auxDef_7246 (d a) (H a) :=
  show Computable fun a => auxDef_3375 (d a) (H a) + 2 * d a + 2 from
    computable_lem_529 (computable_lem_529 (computable_lem_730 hd hH)
      (computable_lem_807 (Computable.const 2) hd)) (Computable.const 2)

theorem aux_lem_12006 : computableDef_114 := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computable_lem_869 hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computable_lem_869 hK hd hH hk (Computable.const 0)
      (computable_lem_807 (Computable.const 4) (computable_lem_787 (Computable.const 4)
        (computable_lem_807 hk (computable_lem_228 hd hH))))
  · exact computable_lem_869 hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end AuxNs3019.AuxNs5030
