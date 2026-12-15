import Proofs.CoreArithmetic.PositivityRecurrence
import Proofs.LinearRecurrence.Subspace2LinearRecurrence

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2

def coreArithmeticDef_1546 (k B : ℕ) : ℕ := linearRecurrenceDef_52 k.factorial (B + 1)

def coreArithmeticDef_1514 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * coreArithmeticDef_1546 k B * (B + 1))

def coreArithmeticDef_512 (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def coreArithmeticDef_700 (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * coreArithmeticDef_1546 k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def computableDef_42 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  coreArithmeticDef_1514 A k B * (1 + (k + 1) * (B + 1) + coreArithmeticDef_512 C k * (B + 2)) +
    4 * coreArithmeticDef_1546 k B * coreArithmeticDef_700 k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem abelian_heights_eq_lem_2534 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem abelian_heights_eq_lem_1496 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_eq_lem_376 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1044 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1264 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  abelian_heights_eq_lem_2534.to_comp.comp hf hg

private theorem computable_eq_lem_630 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  abelian_heights_eq_lem_1496.to_comp.comp hf

private theorem computable_eq_lem_1222 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computable_eq_lem_1088 {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => coreArithmeticDef_1546 (k a) (B a) := by
  unfold coreArithmeticDef_1546 linearRecurrenceDef_52
  exact computable_eq_lem_1044 (.const 2) (computable_eq_lem_1264 (.const 3)
    (computable_eq_lem_1044 (computable_eq_lem_630 hk) (computable_eq_lem_376
      (computable_eq_lem_1044 (.const 4) (computable_eq_lem_376 hB (.const 1))) (.const 1))))

end Computable

theorem computable_eq_lem_938 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => computableDef_42 A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computable_eq_lem_1088 hk hB'
  have h_step_hyp_52054 : Computable fun p : ℕ × ℕ => coreArithmeticDef_1514 A p.1 (B p.1 p.2) := by
    unfold coreArithmeticDef_1514
    refine computable_eq_lem_1222 (computable_eq_lem_376 hk (.const 1)) ?_
    refine computable_eq_lem_1222 (computable_eq_lem_376 (computable_eq_lem_630 (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computable_eq_lem_1044 (computable_eq_lem_1044 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computable_eq_lem_376 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have h_eq_hyp_7304 : Computable fun p : ℕ × ℕ => coreArithmeticDef_512 C p.1 := by
    unfold coreArithmeticDef_512
    refine computable_eq_lem_1222 (computable_eq_lem_376 (computable_eq_lem_1044 hk (computable_eq_lem_376 hk (.const 2)))
      (.const 1)) ?_
    refine computable_eq_lem_1222 (computable_eq_lem_376 (computable_eq_lem_630 (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computable_eq_lem_1044 hk (computable_eq_lem_376 (computable_eq_lem_630 hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => coreArithmeticDef_700 p.1 (B p.1 p.2) := by
    unfold coreArithmeticDef_700
    exact computable_eq_lem_1044 (computable_eq_lem_1044 (computable_eq_lem_1044 hk (computable_eq_lem_1264
      (computable_eq_lem_1044 (computable_eq_lem_376 hk (.const 1)) (computable_eq_lem_376 hB' (.const 1)))
      (computable_eq_lem_376 (computable_eq_lem_630 hk) (.const 1))))
      (computable_eq_lem_1264 (computable_eq_lem_1044 (.const 4) hG) hE)) (computable_eq_lem_630 hE)
  unfold computableDef_42
  exact computable_eq_lem_376 (computable_eq_lem_376 (computable_eq_lem_376 (computable_eq_lem_1044 h_step_hyp_52054
    (computable_eq_lem_376 (computable_eq_lem_376 (.const 1) (computable_eq_lem_1044 (computable_eq_lem_376 hk (.const 1))
      (computable_eq_lem_376 hB' (.const 1)))) (computable_eq_lem_1044 h_eq_hyp_7304 (computable_eq_lem_376 hB' (.const 2)))))
    (computable_eq_lem_1044 (computable_eq_lem_1044 (.const 4) hG) hP)) hB') (.const 4)

end Arithmetic2.Roth.Positivity
