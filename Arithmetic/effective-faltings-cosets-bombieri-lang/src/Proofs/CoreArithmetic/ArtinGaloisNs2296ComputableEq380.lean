module

public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableCoeffNat

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem core_arithmetic_eq_of_computable_lem_94 {f : α → ℕ} (hf : Computable f) (c e : ℕ) :
    Computable fun a => c * f a + e :=
  computable_eq_lem_818 (computable_eq_lem_1218 (Computable.const c) hf) (Computable.const e)

private theorem computable_eq_lem_1106 {d H : α → ℕ} (hd : Computable d) (hH : Computable H) :
    Computable fun a => coreArithmeticDef_728 (d a) (H a) :=
  show Computable fun a => ((2 * d a + 1) * ((d a + 1) * H a)) ^ (2 * d a + 1) from
    computable_eq_lem_1184
      (computable_eq_lem_1218 (core_arithmetic_eq_of_computable_lem_94 hd 2 1) (computable_eq_lem_1218 (core_arithmetic_eq_of_computable_lem_94 hd 1 1) hH
        |>.of_eq fun a => by rw [one_mul]))
      (core_arithmetic_eq_of_computable_lem_94 hd 2 1)

private theorem computable_eq_lem_324 {d H b : α → ℕ} (hd : Computable d) (hH : Computable H)
    (hb : Computable b) : Computable fun a => coreArithmeticDef_1334 (d a) (H a) (b a) :=
  show Computable fun a => coreArithmeticDef_728 (d a) (H a) + 18 * (d a + 1) * (b a + 1) from
    computable_eq_lem_818 (computable_eq_lem_1106 hd hH)
      (computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 18)
        ((core_arithmetic_eq_of_computable_lem_94 hd 1 1).of_eq fun a => by rw [one_mul]))
        ((core_arithmetic_eq_of_computable_lem_94 hb 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_eq_lem_1170 {H : α → ℕ} (hH : Computable H) :
    Computable fun a => coreArithmeticDef_1138 (H a) :=
  show Computable fun a => 2 * H a + 3 from core_arithmetic_eq_of_computable_lem_94 hH 2 3

private theorem computable_eq_lem_1126 {e : α → ℕ} (he : Computable e) :
    Computable fun a => coreArithmeticDef_2942 (e a) :=
  show Computable fun a => 4 * (e a + 1) from
    computable_eq_lem_1218 (Computable.const 4) ((core_arithmetic_eq_of_computable_lem_94 he 1 1).of_eq fun a => by
      rw [one_mul])

private theorem computable_eq_lem_1000 {e b : α → ℕ} (he : Computable e) (hb : Computable b) :
    Computable fun a => coreArithmeticDef_336 (e a) (b a) :=
  show Computable fun a => 12 * (coreArithmeticDef_2942 (e a) + 1) * (b a + 1) from
    computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 12)
        ((core_arithmetic_eq_of_computable_lem_94 (computable_eq_lem_1126 he) 1 1).of_eq fun a => by rw [one_mul]))
      ((core_arithmetic_eq_of_computable_lem_94 hb 1 1).of_eq fun a => by rw [one_mul])

private theorem computable_eq_lem_758 {d H J l : α → ℕ} (hd : Computable d)
    (hH : Computable H) (matrix_eq_zero_lem_168 : Computable J) (hl : Computable l) :
    Computable fun a => coreArithmeticDef_274 (d a) (H a) (J a) (l a) :=
  show Computable fun a => ((d a + 1) * H a * (J a * l a + 1) ^ d a) ^ J a from
    computable_eq_lem_1184
      (computable_eq_lem_1218
        (computable_eq_lem_1218 ((core_arithmetic_eq_of_computable_lem_94 hd 1 1).of_eq fun a => by rw [one_mul]) hH)
        (computable_eq_lem_1184 ((core_arithmetic_eq_of_computable_lem_94 (computable_eq_lem_1218 matrix_eq_zero_lem_168 hl) 1 1).of_eq fun a => by
          rw [one_mul]) hd))
      matrix_eq_zero_lem_168

private theorem computable_eq_lem_1224 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H J : α → ℕ}
    (hd : Computable d) (hH : Computable H) (matrix_eq_zero_lem_168 : Computable J) :
    Computable fun a => coreArithmeticDef_1550 K (d a) (H a) (J a) := by
  have hS := computable_eq_lem_758 hd hH matrix_eq_zero_lem_168 (computable_eq_lem_1170 hH)
  have h_step_hyp_52528 : Computable fun a =>
      K (J a * d a) (coreArithmeticDef_274 (d a) (H a) (J a) (coreArithmeticDef_1138 (H a))) 0 :=
    hK.comp (Computable.pair (computable_eq_lem_1218 matrix_eq_zero_lem_168 hd) (Computable.pair hS (Computable.const 0)))
  exact computable_eq_lem_818
    (computable_eq_lem_1218 (computable_eq_lem_1218 hS (computable_eq_lem_1184 (Computable.const 2)
      (computable_eq_lem_1218 matrix_eq_zero_lem_168 hd))) h_step_hyp_52528) hS

private theorem computable_eq_lem_170 {d H e b : α → ℕ} (hd : Computable d)
    (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => coreArithmeticDef_1402 (d a) (H a) (e a) (b a) :=
  show Computable fun a => 12 * (b a + 1) *
      (coreArithmeticDef_2942 (e a) * coreArithmeticDef_1138 (H a) + d a * coreArithmeticDef_336 (e a) (b a)) +
        coreArithmeticDef_1334 (d a) (H a) (b a) from
    computable_eq_lem_818
      (computable_eq_lem_1218
        (computable_eq_lem_1218 (Computable.const 12)
          ((core_arithmetic_eq_of_computable_lem_94 hb 1 1).of_eq fun a => by rw [one_mul]))
        (computable_eq_lem_818 (computable_eq_lem_1218 (computable_eq_lem_1126 he) (computable_eq_lem_1170 hH))
          (computable_eq_lem_1218 hd (computable_eq_lem_1000 he hb))))
      (computable_eq_lem_324 hd hH hb)

private theorem computable_eq_lem_598 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (he : Computable e) (hb : Computable b) :
    Computable fun a => coreArithmeticDef_652 K (d a) (H a) (e a) (b a) :=
  show Computable fun a => coreArithmeticDef_1402 (d a) (H a) (e a) (b a) ^ (e a + 1) +
      coreArithmeticDef_336 (e a) (b a) * coreArithmeticDef_1138 (H a) +
      9 * coreArithmeticDef_1550 K (d a) (H a) (coreArithmeticDef_336 (e a) (b a)) *
        coreArithmeticDef_1334 (d a) (H a) (b a) ^ (4 * e a + 5) + 1 from
    computable_eq_lem_818
      (computable_eq_lem_818
        (computable_eq_lem_818
          (computable_eq_lem_1184 (computable_eq_lem_170 hd hH he hb)
            ((core_arithmetic_eq_of_computable_lem_94 he 1 1).of_eq fun a => by rw [one_mul]))
          (computable_eq_lem_1218 (computable_eq_lem_1000 he hb) (computable_eq_lem_1170 hH)))
        (computable_eq_lem_1218
          (computable_eq_lem_1218 (Computable.const 9)
            (computable_eq_lem_1224 hK hd hH (computable_eq_lem_1000 he hb)))
          (computable_eq_lem_1184 (computable_eq_lem_324 hd hH hb) (core_arithmetic_eq_of_computable_lem_94 he 4 5))))
      (Computable.const 1)

private theorem computable_eq_lem_1330 {K : ℕ → ℕ → ℕ → ℕ}
    (hK : Computable fun x : ℕ × ℕ × ℕ => K x.1 x.2.1 x.2.2) {d H k e b : α → ℕ}
    (hd : Computable d) (hH : Computable H) (hk : Computable k) (he : Computable e)
    (hb : Computable b) :
    Computable fun a => coreArithmeticDef_1662 K (d a) (H a) (k a) (e a) (b a) :=
  show Computable fun a => coreArithmeticDef_652 K (d a) (H a) (e a) (b a) +
      (3 * (b a + 1) * 4 ^ (k a * coreArithmeticDef_1334 (d a) (H a) (b a))) ^ (e a + 1) from
    computable_eq_lem_818 (computable_eq_lem_598 hK hd hH he hb)
      (computable_eq_lem_1184
        (computable_eq_lem_1218
          (computable_eq_lem_1218 (Computable.const 3)
            ((core_arithmetic_eq_of_computable_lem_94 hb 1 1).of_eq fun a => by rw [one_mul]))
          (computable_eq_lem_1184 (Computable.const 4)
            (computable_eq_lem_1218 hk (computable_eq_lem_324 hd hH hb))))
        ((core_arithmetic_eq_of_computable_lem_94 he 1 1).of_eq fun a => by rw [one_mul]))

private theorem computable_eq_lem_378 {d H : α → ℕ} (hd : Computable d)
    (hH : Computable H) : Computable fun a => coreArithmeticDef_1528 (d a) (H a) :=
  show Computable fun a => coreArithmeticDef_728 (d a) (H a) + 2 * d a + 2 from
    computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1106 hd hH)
      (computable_eq_lem_1218 (Computable.const 2) hd)) (Computable.const 2)

theorem computable_eq_lem_492 : IsComputableEqPred94 := by
  intro K hK
  refine ⟨?_, ?_, ?_⟩
  · exact computable_eq_lem_1330 hK Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))
  · have hd : Computable fun x : ℕ × ℕ × ℕ => x.1 := Computable.fst
    have hH : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := Computable.fst.comp Computable.snd
    have hk : Computable fun x : ℕ × ℕ × ℕ => x.2.2 := Computable.snd.comp Computable.snd
    exact computable_eq_lem_1330 hK hd hH hk (Computable.const 0)
      (computable_eq_lem_1218 (Computable.const 4) (computable_eq_lem_1184 (Computable.const 4)
        (computable_eq_lem_1218 hk (computable_eq_lem_378 hd hH))))
  · exact computable_eq_lem_1330 hK (Computable.const 1) (Computable.const 1)
      (Computable.const 2) Computable.fst Computable.snd

end Corollaries.ArtinGaloisNs2296
