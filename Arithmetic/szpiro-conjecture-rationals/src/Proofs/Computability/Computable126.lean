module

public import Proofs.Weierstrass.WeierstrassPrimeComplex2

@[expose] public section

namespace AuxNs3019

variable {α : Type} [Primcodable α]

private theorem computable_lem_229 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem aux_eq_lem_9806 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem computable_lem_722 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (aux_eq_lem_9806 n).symm

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_787 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_229.to_comp.comp hf hg

private theorem computable_lem_95 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_lem_576 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_lem_722.to_comp.comp hf

private theorem computable_lem_655 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computable_lem_529 hf (Computable.const 1)

private theorem computable_lem_181 : Computable auxDef_2057 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_lem_787 (computable_lem_807 (Computable.const 2) (computable_lem_655 Computable.id))
      (computable_lem_787 (Computable.const 2) (computable_lem_655 Computable.id))

private theorem computable_lem_350 : Computable₂ auxDef_854 := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computable_lem_655 Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computable_lem_655 Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computable_lem_787 hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    computable_lem_807 (computable_lem_807 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    computable_lem_807 (computable_lem_807 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computable_lem_529
      (computable_lem_529
        (computable_lem_807 (Computable.const 3)
          (computable_lem_529 (computable_lem_655 hA) (hsq hA)))
        (Computable.const 6))
      (computable_lem_807 (Computable.const _) (computable_lem_787 hQ hE))
  exact computable_lem_787 (Computable.const 3) hB

private theorem computable_lem_424 : Computable₂ auxDef_12780 := by
  have hL : Computable fun p : ℕ × ℕ => auxDef_854 auxDef_1982 p.2 :=
    computable_lem_350.comp (Computable.const auxDef_1982) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => auxDef_308 auxDef_2057 p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * auxDef_2057 p.2 from
      computable_lem_807 (Computable.const _) (computable_lem_181.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (auxDef_854 auxDef_1982 p.2 * (6 * (auxDef_1982 + 1) * (p.2 + 1)) ^ p.1)
        (auxDef_308 auxDef_2057 p.2 * (p.2 + 4) ^ p.1) :=
    computable_lem_807 (computable_lem_576 Computable.fst)
      (computable_lem_95
        (computable_lem_807 hL
          (computable_lem_787
            (computable_lem_807 (Computable.const _) (computable_lem_655 Computable.snd))
            Computable.fst))
        (computable_lem_807 hV
          (computable_lem_787 (computable_lem_529 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computable_lem_264 : Computable₂ auxDef_12006 :=
  show Computable fun p : ℕ × ℕ => 3 * auxDef_12780 p.1 p.2 from
    computable_lem_807 (Computable.const 3) computable_lem_424

theorem aux_lem_23115 : computableDef_75 :=
  ⟨computable_lem_350, computable_lem_424, computable_lem_264⟩

end AuxNs3019
