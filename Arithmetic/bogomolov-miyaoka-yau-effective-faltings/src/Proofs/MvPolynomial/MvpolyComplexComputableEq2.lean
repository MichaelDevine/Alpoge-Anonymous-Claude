import Proofs.MvPolynomial.MvpolyComplexComputable9

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable AuxNs3870

namespace AuxNs6615

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem eq_of_complex_lem_904 (x y : ℕ → ℂ) : aux_sym_4646 x y 0 = x 0 := eq_of_complex_lem_674 x y 0

theorem eq_of_complex_lem_755 (x y : ℕ → ℂ) : aux_sym_4646 x y 3 = y 1 := eq_of_complex_lem_369 x y 1

theorem aux_eq_lem_13638 : encode true = 1 := rfl

theorem aux_eq_zero_lem_324 : encode false = 0 := rfl

theorem aux_eq_lem_14883 (n : ℕ) : encode n = n := rfl

theorem aux_lem_3520 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (h : ∀ a x, φ a x = ψ a x) : aux_sym_170 ψ :=
  of_complex_lem_615 hφ fun a x => by rw [h]

theorem aux_lem_12694 {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem aux_lem_33268 {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : RingHomComplexComputableStruct)
include D

theorem of_complex_computable_lem_4 {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : aux_sym_170 φ) (hf : Computable f)
    (aux_sym_6589 : Computable v) : aux_sym_170 fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact of_complex_lem_615 (D.comp hφ hf hv') fun a x => by simp

theorem of_complex_lem_887 {φ : β → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) : aux_sym_170 fun b x => φ b fun i => x (i + 1) :=
  of_complex_computable_lem_4 D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem of_complex_lem_684 {φ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) : aux_sym_170 fun (p : α × Unit) x => φ p.1 x :=
  of_complex_computable_lem_4 D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem of_complex_lem_371 {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) : aux_sym_170 fun a x => if b a then φ a x else ψ a x := by
  refine of_complex_lem_615 (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem of_complex_lem_476 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    aux_sym_170 fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine aux_lem_3520 (of_complex_lem_371 D (b := fun p : α × Bool => p.2 = true)
    (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 Computable.snd (Computable.const true))
    (of_complex_computable_lem_4 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (of_complex_computable_lem_4 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem aux_sym_216 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : aux_sym_170 φ)
    (hl : Computable l) (hQ : AuxNs344 Q) :
    AuxNs344 fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (aux_sym_4646 x y) := by
  have aux_sym_6589 : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    aux_sym_9224.aux_sym_7783.aux_lem_591 (aux_sym_9224.aux_sym_7783.aux_eq_lem_7371 Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : AuxNs344 fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    of_complex_lem_615 (D.comp (f := id) hφ Computable.id aux_sym_6589) fun p z => by simp
  have h2 : AuxNs344 fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (aux_sym_4646 x y))
    (of_complex_lem_615 h2 fun a z => ?_)
  rw [eq_of_complex_lem_990]

theorem of_complex_computable_lem_7 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hl : Computable l) (hQ : AuxNs344 Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (aux_sym_4646 x y)) : aux_sym_170 ψ :=
  of_complex_lem_615 (aux_sym_216 D (of_complex_lem_887 D hφ) hl hQ) fun a x => (h a x).symm

theorem eq_zero_of_computable_lem {P : α → AuxNs44} (hP : Computable P) : AuxNs344 fun a z => (P a).val z = 0 :=
  of_complex_lem_615 (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [aeval_eq_lem_17]

theorem aeval_eq_zero_of_mvpoly_lem_29 (aux_sym_7773 : mvpolyCoeffMultisetDef) (P : MvPolynomial ℕ ℤ) : AuxNs344 fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (aux_sym_7773 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem aeval_eq_zero_of_mvpoly_lem_41 (aux_sym_7773 : mvpolyCoeffMultisetDef) (P : MvPolynomial ℕ ℤ) :
    AuxNs344 fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (aux_sym_7773 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end AuxNs6615

end aux_sym_5167.AuxNs5782
