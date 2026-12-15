module

public import Proofs.AbelianHeights.CorollariesAbelianHeights750

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_380 : Primrec₂ fun a n : ℕ => a ^ n := by
  refine (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq ?_
  intro a n
  induction n with
  | zero => rfl
  | succ n ih => simp [pow_succ, ih]

private theorem witt_subspace_eq_lem_2106 (n : ℕ) :
    n.factorial = Nat.rec (motive := fun _ => ℕ) 1 (fun y s => (y + 1) * s) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ih]

private theorem computable_abs_eq_lem_10 : Primrec fun n : ℕ => n.factorial := by
  refine (Primrec.nat_rec₁ 1
    (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd).to₂).of_eq ?_
  intro n
  exact (witt_subspace_eq_lem_2106 n).symm

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_eq_lem_380.to_comp.comp hf hg

private theorem computable_eq_lem_188 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

private theorem computable_eq_lem_900 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_abs_eq_lem_10.to_comp.comp hf

private theorem computable_eq_lem_1020 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => f a + 1 :=
  computable_eq_lem_818 hf (Computable.const 1)

private theorem computable_eq_lem_314 : Computable coreArithmeticDef_444 :=
  show Computable fun n : ℕ => (2 * (n + 1)) ^ 2 ^ (n + 1) from
    computable_eq_lem_1184 (computable_eq_lem_1218 (Computable.const 2) (computable_eq_lem_1020 Computable.id))
      (computable_eq_lem_1184 (Computable.const 2) (computable_eq_lem_1020 Computable.id))

private theorem computable_eq_lem_552 : Computable₂ abelianHeightsDef_56 := by
  have hA : Computable fun p : ℕ × ℕ => p.1 + 1 := computable_eq_lem_1020 Computable.fst
  have hn : Computable fun p : ℕ × ℕ => p.2 + 1 := computable_eq_lem_1020 Computable.snd
  have hsq : ∀ {f : ℕ × ℕ → ℕ}, Computable f → Computable fun p => f p ^ 2 :=
    fun hf => computable_eq_lem_1184 hf (Computable.const 2)
  have hQ : Computable fun p : ℕ × ℕ => 192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2 :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const _) (hsq hA)) (hsq hn)
  have hE : Computable fun p : ℕ × ℕ => 24 * (p.1 + 1) * (p.2 + 1) :=
    computable_eq_lem_1218 (computable_eq_lem_1218 (Computable.const 24) hA) hn
  have hB : Computable fun p : ℕ × ℕ =>
      3 * ((p.1 + 1) + 1 + (p.1 + 1) ^ 2) + 6 +
        3 ^ 25 * (192 * 3 ^ 50 * (p.1 + 1) ^ 2 * (p.2 + 1) ^ 2) ^ (24 * (p.1 + 1) * (p.2 + 1)) :=
    computable_eq_lem_818
      (computable_eq_lem_818
        (computable_eq_lem_1218 (Computable.const 3)
          (computable_eq_lem_818 (computable_eq_lem_1020 hA) (hsq hA)))
        (Computable.const 6))
      (computable_eq_lem_1218 (Computable.const _) (computable_eq_lem_1184 hQ hE))
  exact computable_eq_lem_1184 (Computable.const 3) hB

private theorem computable_eq_lem_656 : Computable₂ abelianHeightsDef_764 := by
  have hL : Computable fun p : ℕ × ℕ => abelianHeightsDef_56 abelianHeightsDef_138 p.2 :=
    computable_eq_lem_552.comp (Computable.const abelianHeightsDef_138) Computable.snd
  have hV : Computable fun p : ℕ × ℕ => abelianHeightsDef_18 coreArithmeticDef_444 p.2 :=
    show Computable fun p : ℕ × ℕ => 320 * 3 ^ 44 * coreArithmeticDef_444 p.2 from
      computable_eq_lem_1218 (Computable.const _) (computable_eq_lem_314.comp Computable.snd)
  have h : Computable fun p : ℕ × ℕ => p.1.factorial *
      max (abelianHeightsDef_56 abelianHeightsDef_138 p.2 * (6 * (abelianHeightsDef_138 + 1) * (p.2 + 1)) ^ p.1)
        (abelianHeightsDef_18 coreArithmeticDef_444 p.2 * (p.2 + 4) ^ p.1) :=
    computable_eq_lem_1218 (computable_eq_lem_900 Computable.fst)
      (computable_eq_lem_188
        (computable_eq_lem_1218 hL
          (computable_eq_lem_1184
            (computable_eq_lem_1218 (Computable.const _) (computable_eq_lem_1020 Computable.snd))
            Computable.fst))
        (computable_eq_lem_1218 hV
          (computable_eq_lem_1184 (computable_eq_lem_818 Computable.snd (Computable.const 4))
            Computable.fst)))
  exact h

private theorem computable_eq_lem_430 : Computable₂ abelianHeightsDef_722 :=
  show Computable fun p : ℕ × ℕ => 3 * abelianHeightsDef_764 p.1 p.2 from
    computable_eq_lem_1218 (Computable.const 3) computable_eq_lem_656

theorem core_arithmetic_eq_lem_17808 : IsComputableEqPred60 :=
  ⟨computable_eq_lem_552, computable_eq_lem_656, computable_eq_lem_430⟩

end Corollaries
