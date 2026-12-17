import Proofs.Polynomial.PolyComplexEventually7
import Proofs.NumberField.NumberFieldPolyMatrix17

namespace aux_sym_5167.AuxNs191.AuxNs80

open aux_sym_5167.AuxNs191.AuxNs380

def auxDef_7357 (k B : ℕ) : ℕ := auxDef_3594 k.factorial (B + 1)

def finsetDef_231 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  (Finset.range (k + 1)).sup fun n => (Finset.range (k.factorial + 1)).sup fun d =>
    A n k d (2 * auxDef_7357 k B * (B + 1))

def finsetDef_79 (C : ℕ → ℕ → ℕ) (k : ℕ) : ℕ :=
  (Finset.range (k * (k + 2) + 1)).sup fun N => (Finset.range (k.factorial + 1)).sup fun d => C N d

def auxDef_3232 (k B : ℕ) : ℕ :=
  k * ((k + 1) * (B + 1)) ^ (k.factorial + 1) * (4 * auxDef_7357 k B) ^ (k * (k.factorial + 1)) *
    (k * (k.factorial + 1)).factorial

def auxDef_12974 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) (k B : ℕ) : ℕ :=
  finsetDef_231 A k B * (1 + (k + 1) * (B + 1) + finsetDef_79 C k * (B + 2)) +
    4 * auxDef_7357 k B * auxDef_3232 k B + B + 4

section Computable

variable {α : Type*} [Primcodable α]

private theorem computable_lem_704 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := by
  refine (Primrec.nat_rec (f := fun _ : ℕ => 1) (g := fun a p => p.2 * a) (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)).of_eq fun a b => ?_
  induction b with
  | zero => rfl
  | succ b ih => simp only [ih, pow_succ]

private theorem computable_lem_384 : Primrec Nat.factorial := by
  refine (Primrec.nat_rec' (f := id) (g := fun _ : ℕ => 1) (h := fun _ p => (p.1 + 1) * p.2)
    Primrec.id (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.snd.comp Primrec.snd))).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => simp only [id, Nat.factorial_succ] at ih ⊢; rw [ih]

private theorem computable_lem_227 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_673 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_831 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  computable_lem_704.to_comp.comp hf hg

private theorem computable_lem_406 {f : α → ℕ} (hf : Computable f) :
    Computable fun a => (f a).factorial :=
  computable_lem_384.to_comp.comp hf

private theorem computable_finset_lem_3 {N : α → ℕ} {F : α → ℕ → ℕ} (hN : Computable N)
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

private theorem computable_lem_710 {k B : α → ℕ} (hk : Computable k) (hB : Computable B) :
    Computable fun a => auxDef_7357 (k a) (B a) := by
  unfold auxDef_7357 auxDef_3594
  exact computable_lem_673 (.const 2) (computable_lem_831 (.const 3)
    (computable_lem_673 (computable_lem_406 hk) (computable_lem_227
      (computable_lem_673 (.const 4) (computable_lem_227 hB (.const 1))) (.const 1))))

end Computable

theorem computable_lem_599 {A : ℕ → ℕ → ℕ → ℕ → ℕ} {C : ℕ → ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hA : Computable fun q : ℕ × ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hC : Computable fun q : ℕ × ℕ => C q.1 q.2) (hB : Computable₂ B) :
    Computable₂ fun k H => auxDef_12974 A C k (B k H) := by
  have hk : Computable fun p : ℕ × ℕ => p.1 := .fst
  have hB' : Computable fun p : ℕ × ℕ => B p.1 p.2 := hB
  have hG := computable_lem_710 hk hB'
  have h_step_46096 : Computable fun p : ℕ × ℕ => finsetDef_231 A p.1 (B p.1 p.2) := by
    unfold finsetDef_231
    refine computable_finset_lem_3 (computable_lem_227 hk (.const 1)) ?_
    refine computable_finset_lem_3 (computable_lem_227 (computable_lem_406 (hk.comp .fst)) (.const 1)) ?_
    exact hA.comp ((Computable.snd.comp .fst).pair ((hk.comp (Computable.fst.comp .fst)).pair
      (Computable.snd.pair (computable_lem_673 (computable_lem_673 (.const 2)
        (hG.comp (Computable.fst.comp .fst))) (computable_lem_227 (hB'.comp
          (Computable.fst.comp .fst)) (.const 1))))))
  have h_step_41877 : Computable fun p : ℕ × ℕ => finsetDef_79 C p.1 := by
    unfold finsetDef_79
    refine computable_finset_lem_3 (computable_lem_227 (computable_lem_673 hk (computable_lem_227 hk (.const 2)))
      (.const 1)) ?_
    refine computable_finset_lem_3 (computable_lem_227 (computable_lem_406 (hk.comp .fst)) (.const 1)) ?_
    exact hC.comp ((Computable.snd.comp .fst).pair .snd)
  have hE : Computable fun p : ℕ × ℕ => p.1 * (p.1.factorial + 1) :=
    computable_lem_673 hk (computable_lem_227 (computable_lem_406 hk) (.const 1))
  have hP : Computable fun p : ℕ × ℕ => auxDef_3232 p.1 (B p.1 p.2) := by
    unfold auxDef_3232
    exact computable_lem_673 (computable_lem_673 (computable_lem_673 hk (computable_lem_831
      (computable_lem_673 (computable_lem_227 hk (.const 1)) (computable_lem_227 hB' (.const 1)))
      (computable_lem_227 (computable_lem_406 hk) (.const 1))))
      (computable_lem_831 (computable_lem_673 (.const 4) hG) hE)) (computable_lem_406 hE)
  unfold auxDef_12974
  exact computable_lem_227 (computable_lem_227 (computable_lem_227 (computable_lem_673 h_step_46096
    (computable_lem_227 (computable_lem_227 (.const 1) (computable_lem_673 (computable_lem_227 hk (.const 1))
      (computable_lem_227 hB' (.const 1)))) (computable_lem_673 h_step_41877 (computable_lem_227 hB' (.const 2)))))
    (computable_lem_673 (computable_lem_673 (.const 4) hG) hP)) hB') (.const 4)

end aux_sym_5167.AuxNs191.AuxNs80
