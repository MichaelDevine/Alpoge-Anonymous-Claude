import Proofs.NumberField.NumberFieldMvpolyPoly8

namespace aux_sym_5167.AuxNs409

namespace AuxNs5328

theorem computable_lem_529 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

theorem computable_lem_807 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

theorem computable_lem_787 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

theorem computable_lem_95 {α : Type} [Primcodable α] {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => max (f a) (g a) :=
  Primrec.nat_max.to_comp.comp hf hg

theorem aux_eq_lem_3716 (f : ℕ → ℕ) (n j : ℕ) :
    f^[j] n = Nat.rec (motive := fun _ => ℕ) n (fun _ value => f value) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih]

theorem finset_eq_lem_157 (g : ℕ → ℕ) (n : ℕ) :
    (Finset.range (n + 1)).sup g = Nat.rec (motive := fun _ => ℕ) (g 0) (fun k value => max (g (k + 1)) value) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.range_add_one, Finset.sup_insert, ih]

theorem computable_finset_lem {α : Type} [Primcodable α] {g : α → ℕ → ℕ} {n : α → ℕ} (hg : Computable₂ g)
    (hn : Computable n) : Computable fun a => (Finset.range (n a + 1)).sup (g a) := by
  have step : Computable₂ fun (a : α) (q : ℕ × ℕ) => max (g a (q.1 + 1)) q.2 :=
    computable_lem_95 (hg.comp Computable.fst (computable_lem_529 (Computable.fst.comp Computable.snd) (Computable.const 1)))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hn (hg.comp Computable.id (Computable.const 0)) step).of_eq fun a =>
    (finset_eq_lem_157 (g a) (n a)).symm

theorem computable_lem_18 {e : ℕ → ℕ} (he : Computable e) : Computable (aux_sym_6938 e) := by
  have next : Computable fun n => e n + 1 := computable_lem_529 he (Computable.const 1)
  exact (computable_lem_529 Computable.id (computable_lem_787 next next)).of_eq fun n => rfl

theorem computable_lem_434 {e : ℕ → ℕ} (he : Computable e) : Computable₂ (auxDef_12808 e) := by
  have step : Computable₂ fun (_ : ℕ × ℕ) (q : ℕ × ℕ) => aux_sym_6938 e q.2 :=
    (computable_lem_18 he).comp (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.snd Computable.fst step).of_eq fun p =>
    (aux_eq_lem_3716 (aux_sym_6938 e) p.1 p.2).symm

theorem computable_lem_151 : Computable auxDef_4517 := by
  have three : Computable fun n : ℕ => n + 3 := computable_lem_529 Computable.id (Computable.const 3)
  have four : Computable fun n : ℕ => n + 4 := computable_lem_529 Computable.id (Computable.const 4)
  exact (computable_lem_529 (computable_lem_529 (computable_lem_807 three (computable_lem_787 four three)) Computable.id)
    (Computable.const 4)).of_eq fun n => rfl

theorem computable_lem_364 : Computable auxDef_10462 := by
  have two : Computable fun n : ℕ => n + 2 := computable_lem_529 Computable.id (Computable.const 2)
  exact (computable_lem_787 two (computable_lem_807 (Computable.const 2) (computable_lem_787 two (Computable.const 2)))).of_eq
    fun n => rfl

theorem computable_lem_582 : Computable fun n => auxDef_13330 3 (n + 2) := by
  have two : Computable fun n : ℕ => n + 2 := computable_lem_529 Computable.id (Computable.const 2)
  have null : Computable fun n : ℕ => auxDef_743 3 (n + 2) :=
    (computable_lem_529 (computable_lem_807 (Computable.const 3) (computable_lem_787 two (Computable.const (2 ^ 3))))
      (Computable.const 1)).of_eq fun n => rfl
  exact (computable_lem_787 (computable_lem_529 null (Computable.const 1)) (Computable.const (2 * 3))).of_eq fun n => rfl

theorem computable_lem_140 {e : ℕ → ℕ} (he : Computable e) : Computable (AuxNs336 e) := by
  have one : Computable fun n : ℕ => n + 1 := computable_lem_529 Computable.id (Computable.const 1)
  have size : Computable fun n => auxDef_12808 e (auxDef_4517 n) (auxDef_4517 n) :=
    (computable_lem_434 he).comp computable_lem_151 computable_lem_151
  exact (computable_lem_529 (computable_lem_529 (computable_lem_529 (computable_lem_529
    (computable_lem_807 one (computable_lem_364.comp size)) computable_lem_151) (Computable.const 1))
    (computable_lem_807 (Computable.const 8) (computable_lem_787 one (Computable.const 3))))
    (computable_lem_807 computable_lem_582 one)).of_eq fun n => rfl

theorem computable_lem_622 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable₂ (lift e C) := by
  have family : Computable₂ fun (p : ℕ × ℕ) (j : ℕ) => C (auxDef_12808 e (auxDef_4517 p.1) j) p.2 :=
    hC.comp ((computable_lem_434 he).comp (computable_lem_151.comp (Computable.fst.comp Computable.fst))
      Computable.snd) (Computable.snd.comp Computable.fst)
  exact (computable_finset_lem family (computable_lem_151.comp Computable.fst)).of_eq fun p => rfl

end AuxNs5328

open AuxNs5328 in
theorem aux_lem_6039 : AuxNs5328 := fun _ _ he hC => ⟨computable_lem_140 he, computable_lem_622 he hC⟩

end aux_sym_5167.AuxNs409
