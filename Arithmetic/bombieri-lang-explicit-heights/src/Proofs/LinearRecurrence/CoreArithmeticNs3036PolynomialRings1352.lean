import Proofs.PolynomialRings.SearchHeightsMatrixDetDeriv

noncomputable section

namespace Arithmetic2.SearchHeights.CoreArithmeticNs3036

open V.SchemeSetting

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem polynomial_rings_prop_lem_1352 {R S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) (e : ∀ a x, R a x ↔ S a x) :
    LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem linear_recurrence_prop_lem_36 {R S : α → (ℕ → ℂ) → Prop} (h : SchemesCurvesNs14 R) (e : ∀ a x, R a x ↔ S a x) :
    SchemesCurvesNs14 S :=
  ⟨polynomial_rings_prop_lem_1352 h.1 e, polynomial_rings_prop_lem_1352 h.2 fun a x => not_congr (e a x)⟩

theorem core_arithmetic_eq_lem_2612 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) (e : ∀ a x, φ a x = ψ a x) : LinearRecurrenceNs8 ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem computable_eq_lem_422 {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem linear_recurrence_eq_lem_1002 (dl : ComputableStruct8) {P : α → Prop} (h : PrimrecPred P) :
    SchemesCurvesNs14 fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (computable_eq_lem_422 h), dl.pure (computable_eq_lem_422 h.not)⟩

theorem linear_recurrence_eq_lem_572 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : LinearRecurrenceNs8 φ) (hf : Primrec f) :
    LinearRecurrenceNs8 fun a x => φ (f a) x :=
  IsMatrixLinearExistsPred212.comp h hf.to_comp Computable.snd

theorem polynomial_rings_eq_of_computable_lem_4 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) {n : α → ℕ} (hn : Primrec n) : LinearRecurrenceNs8 fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := IsMatrixLinearExistsPred212.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (IsMatrixLinearExistsPred212.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact core_arithmetic_eq_lem_2612 this fun a x => by simp

theorem linear_recurrence_eq_of_computable_lem_46 (IsMatrixLinearExistsPred212 : ComputableComputableStruct) {T : α → List ℕ} (hT : Primrec T) :
    LinearRecurrenceNs8 fun (p : α × ℕ) x => IsCoreArithmeticExistsPred22 (T p.1) x p.2 :=
  IsMatrixLinearExistsPred212.pick hT.to_comp (IsMatrixLinearExistsPred212.var Computable.snd)

theorem linear_recurrence_eq_lem_788 (cl : MvpolyPolyStruct146) (IsMatrixLinearExistsPred212 : ComputableComputableStruct) {Q : α → SearchProcedure} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : LinearRecurrenceNs8 φ) (hψ : LinearRecurrenceNs8 ψ) :
    SchemesCurvesNs14 fun a x => MatrixLinearNs602 (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := IsMatrixLinearExistsPred212.cons hφ hψ
  have h1 := IsMatrixLinearExistsPred212.eq (IsMatrixLinearExistsPred212.val hQ.to_comp hc) (IsMatrixLinearExistsPred212.int (Computable.const 0))
  have h2 := IsMatrixLinearExistsPred212.not (IsMatrixLinearExistsPred212.eq (IsMatrixLinearExistsPred212.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (IsMatrixLinearExistsPred212.int (Computable.const 0)))
  exact linear_recurrence_prop_lem_36 (IsMatrixLinearExistsPred212.and h1 h2) fun a x => by simp [MatrixLinearNs602]

end Arithmetic2.SearchHeights.CoreArithmeticNs3036
