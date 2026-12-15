import Proofs.PolynomialRings.SearchHeightsComputabilityPolynomialRings542

noncomputable section

namespace Arithmetic2.SearchHeights

open MvPolynomial V.SchemeSetting Encodable PolynomialRingsComputabilityNs

namespace PolynomialRingsNs2246

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem linear_recurrence_eq_lem_822 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 0 = x 0 := core_arithmetic_eq_lem_16074 x y 0

theorem linear_recurrence_eq_lem_694 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y 3 = y 1 := core_arithmetic_eq_zero_lem_388 x y 1

theorem linear_recurrence_eq_zero_lem_74 : encode true = 1 := rfl

theorem linear_recurrence_eq_zero_lem_12 : encode false = 0 := rfl

theorem linear_recurrence_eq_lem_902 (n : ℕ) : encode n = n := rfl

theorem core_arithmetic_eq_lem_2612 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (h : ∀ a x, φ a x = ψ a x) : LinearRecurrenceNs8 ψ :=
  polynomial_rings_prop_lem_1352 hφ fun a x => by rw [h]

theorem convex_measure_exists_of_zmod_lem_4 {A B : ℂ} {G : ℂ → ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [true, false], y (encode b) = bif b then A else B) ∧ G (y 1) (y 0)) ↔ G A B := by
  constructor
  · rintro ⟨y, hy, hg⟩
    have h1 : y 1 = A := hy true (by simp)
    have h0 : y 0 = B := hy false (by simp)
    rwa [h1, h0] at hg
  · intro h
    refine ⟨fun k => if k = 1 then A else B, fun b _ => ?_, by simpa using h⟩
    cases b <;> rfl

theorem polynomial_rings_ne_zero_lem_522 {A : ℂ} {G : ℂ → Prop} :
    (∃ y : ℕ → ℂ, (∀ b ∈ [()], y (encode b) = A) ∧ G (y 0)) ↔ G A :=
  ⟨fun ⟨y, hy, hg⟩ => by rwa [show y 0 = A from hy () (List.mem_singleton_self _)] at hg,
    fun h => ⟨fun _ => A, fun _ _ => rfl, h⟩⟩

variable (D : ComputableStruct8)
include D

theorem linear_recurrence_eq_of_computable_lem_32 {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} {v : α × ℕ → ℕ} (hφ : LinearRecurrenceNs8 φ) (hf : Computable f)
    (core_arithmetic_eq_lem_15176 : Computable v) : LinearRecurrenceNs8 fun a x => φ (f a) fun i => x (v (a, i)) := by
  have hv' : Computable fun q : α × ℕ => if q.2 = 0 then 0 else v (q.1, q.2 - 1) + 1 :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.snd (Computable.const 0)) (Computable.const 0) (by fun_prop)
  exact polynomial_rings_prop_lem_1352 (D.comp hφ hf hv') fun a x => by simp

theorem linear_recurrence_eq_lem_940 {φ : β → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) : LinearRecurrenceNs8 fun b x => φ b fun i => x (i + 1) :=
  linear_recurrence_eq_of_computable_lem_32 D (f := id) (v := fun q : β × ℕ => q.2 + 1) hφ Computable.id (by fun_prop)

theorem linear_recurrence_eq_lem_742 {φ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) : LinearRecurrenceNs8 fun (p : α × Unit) x => φ p.1 x :=
  linear_recurrence_eq_of_computable_lem_32 D (f := Prod.fst) (v := Prod.snd) hφ Computable.fst Computable.snd

theorem linear_recurrence_eq_of_computable_lem_30 {φ ψ : α → (ℕ → ℂ) → ℂ} {b : α → Prop} [DecidablePred b] (hb : ComputablePred b)
    (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) : LinearRecurrenceNs8 fun a x => if b a then φ a x else ψ a x := by
  refine polynomial_rings_prop_lem_1352 (D.or (D.and (D.pure hb) hφ) (D.and (D.pure hb.not) hψ)) fun a x => ?_
  by_cases h : b a <;> simp [h]

theorem linear_recurrence_eq_lem_540 {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    LinearRecurrenceNs8 fun (p : α × Bool) x => bif p.2 then φ p.1 x else ψ p.1 x := by
  refine core_arithmetic_eq_lem_2612 (linear_recurrence_eq_of_computable_lem_30 D (b := fun p : α × Bool => p.2 = true)
    (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.snd (Computable.const true))
    (linear_recurrence_eq_of_computable_lem_32 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hφ Computable.fst Computable.snd)
    (linear_recurrence_eq_of_computable_lem_32 D (f := (Prod.fst : α × Bool → α)) (v := Prod.snd) hψ Computable.fst Computable.snd)) fun p x => ?_
  obtain ⟨a, _ | _⟩ := p <;> rfl

theorem matrix_linear_prop_of_matrix_lem {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop} (hφ : LinearRecurrenceNs8 φ)
    (hl : Computable l) (hQ : LinearRecurrenceNs10 Q) :
    LinearRecurrenceNs10 fun a x => ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (coreArithmeticDef_1216 x y) := by
  have core_arithmetic_eq_lem_15176 : Computable fun q : (α × β) × ℕ => if q.2 = 0 then 2 * encode q.1.2 + 1 else 2 * (q.2 - 1) :=
    LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_50 (LinearRecurrenceNs142.LinearRecurrenceNatNs8.computable_eq_lem_590 Computable.snd (Computable.const 0)) (by fun_prop) (by fun_prop)
  have h1 : LinearRecurrenceNs10 fun (p : α × β) z => z (2 * encode p.2 + 1) = φ p fun j => z (2 * j) :=
    polynomial_rings_prop_lem_1352 (D.comp (f := id) hφ Computable.id core_arithmetic_eq_lem_15176) fun p z => by simp
  have h2 : LinearRecurrenceNs10 fun a z => (∀ b ∈ l a, z (2 * encode b + 1) = φ (a, b) fun j => z (2 * j)) ∧ Q a z :=
    D.and (D.all h1 hl) hQ
  refine D.ex (R := fun a x y => (∀ b ∈ l a, y (encode b) = φ (a, b) x) ∧ Q a (coreArithmeticDef_1216 x y))
    (polynomial_rings_prop_lem_1352 h2 fun a z => ?_)
  rw [polynomial_rings_iff_lem_500]

theorem linear_recurrence_prop_of_computable_lem_8 {φ : α × β → (ℕ → ℂ) → ℂ} {l : α → List β} {Q : α → (ℕ → ℂ) → Prop}
    {ψ : α → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hl : Computable l) (hQ : LinearRecurrenceNs10 Q)
    (h : ∀ a x, x 0 = ψ a (fun i => x (i + 1)) ↔
      ∃ y : ℕ → ℂ, (∀ b ∈ l a, y (encode b) = φ (a, b) fun i => x (i + 1)) ∧ Q a (coreArithmeticDef_1216 x y)) : LinearRecurrenceNs8 ψ :=
  polynomial_rings_prop_lem_1352 (matrix_linear_prop_of_matrix_lem D (linear_recurrence_eq_lem_940 D hφ) hl hQ) fun a x => (h a x).symm

theorem linear_recurrence_eq_zero_of_computable_lem {P : α → SearchProcedure} (hP : Computable P) : LinearRecurrenceNs10 fun a z => (P a).val z = 0 :=
  polynomial_rings_prop_lem_1352 (D.zero (p := fun a => (P a).val X) ⟨P, hP, fun _ => rfl⟩).1 fun a z => by rw [mvpoly_poly_eq_lem_386]

theorem linear_recurrence_eq_zero_of_mvpoly_poly_lem_2 (val_fld_4704 : IsMvpolyPolyDerivIffPred) (P : MvPolynomial ℕ ℤ) : LinearRecurrenceNs10 fun (_ : α) z => aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (val_fld_4704 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).1

theorem linear_recurrence_eq_zero_of_mvpoly_poly_lem_4 (val_fld_4704 : IsMvpolyPolyDerivIffPred) (P : MvPolynomial ℕ ℤ) :
    LinearRecurrenceNs10 fun (_ : α) z => ¬ aeval z P = 0 := by
  obtain ⟨r, hr, -⟩ := (val_fld_4704 [] []).2.2.2.2.2.2 P
  exact (D.zero (p := fun _ => P) ⟨fun _ => r, Computable.const r, fun _ => hr⟩).2

end PolynomialRingsNs2246

end Arithmetic2.SearchHeights
