import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists

noncomputable section

namespace Arithmetic2.EffectiveForm.CoreArithmeticNs1992

open V.SchemeSetting SearchHeights Encodable

variable {α : Type} [Primcodable α]

theorem core_arithmetic_prop_lem_612 {R S : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 R) (e : ∀ a x, S a x ↔ R a x) :
    LinearRecurrenceNs10 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem core_arithmetic_prop_lem_2856 {R S : α → (ℕ → ℂ) → Prop} (h : SchemesCurvesNs14 R) (e : ∀ a x, S a x ↔ R a x) :
    SchemesCurvesNs14 S :=
  ⟨core_arithmetic_prop_lem_612 h.1 e, core_arithmetic_prop_lem_612 h.2 fun a x => not_congr (e a x)⟩

theorem mvpoly_poly_eq_lem_20 (T : PolynomialRingsNs54) {φ : α → (ℕ → ℂ) → ℂ} (h : LinearRecurrenceNs8 φ) : SchemesCurvesNs14 fun a x => φ a x = 0 :=
  core_arithmetic_prop_lem_2856 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem core_arithmetic_eq_of_computable_lem_84 (T : PolynomialRingsNs54) {c : α → SearchProcedure} (hc : Computable c) : LinearRecurrenceNs8 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem core_arithmetic_eq_of_computable_lem_88 (T : PolynomialRingsNs54) {c : α → SearchProcedure} (hc : Computable c) :
    LinearRecurrenceNs8 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem core_arithmetic_exists_lem_254 (z : ℕ → ℂ) : computable_eq_lem_6 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem core_arithmetic_exists_lem_972 (T : PolynomialRingsNs54) {B : α → (ℕ → ℂ) → Prop} (h : LinearRecurrenceNs10 B) :
    LinearRecurrenceNs10 fun a x => ∃ t, B a (computable_eq_lem_6 t x) := by
  have core_arithmetic_eq_lem_15176 : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.val_fld_5320.comp h Computable.id core_arithmetic_eq_lem_15176
  have h2 : LinearRecurrenceNs10 fun a (z : ℕ → ℂ) => B a (computable_eq_lem_6 (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine core_arithmetic_prop_lem_612 h1 fun a z => ?_
    have e : (computable_eq_lem_6 (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact core_arithmetic_prop_lem_612 (T.val_fld_5320.ex (R := fun a x y => B a (computable_eq_lem_6 (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def IsCoreArithmeticExistsPred212 (b : List SearchProcedure × SearchProcedure) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (computable_eq_lem_6 t x) ≠ 0) ∧ ((∀ t, IsLinearRecurrenceExistsPred2 b.1 (computable_eq_lem_6 t x) → b.2.val (computable_eq_lem_6 t x) = 0) ∨
    ∀ t, ¬IsLinearRecurrenceExistsPred2 b.1 (computable_eq_lem_6 t x) → b.2.val (computable_eq_lem_6 t x) = 0)

theorem core_arithmetic_eq_lem_4412 (T : PolynomialRingsNs54) (hC : MvpolyPolyFinrankStruct) :
    LinearRecurrenceNs10 fun (b : List SearchProcedure × SearchProcedure) x => IsCoreArithmeticExistsPred212 b x := by
  have h_coeff_eq_hyp_48 : LinearRecurrenceNs10 fun (b : List SearchProcedure × SearchProcedure) (u : ℕ → ℂ) => IsLinearRecurrenceExistsPred2 b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have coeff_ne_zero_of_val_lem : LinearRecurrenceNs10 fun (b : List SearchProcedure × SearchProcedure) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (mvpoly_poly_eq_lem_20 T (core_arithmetic_eq_of_computable_lem_84 T Computable.snd)).2
  have d1 := core_arithmetic_exists_lem_972 T coeff_ne_zero_of_val_lem
  have d2 := hC _ _ (core_arithmetic_exists_lem_972 T (T.val_fld_5320.and h_coeff_eq_hyp_48 coeff_ne_zero_of_val_lem))
  have d3 := hC _ _ (core_arithmetic_exists_lem_972 T (T.val_fld_5320.and (hC _ _ h_coeff_eq_hyp_48) coeff_ne_zero_of_val_lem))
  refine core_arithmetic_prop_lem_612 (T.val_fld_5320.and d1 (T.val_fld_5320.or d2 d3)) fun b x => ?_
  simp only [IsCoreArithmeticExistsPred212, ne_eq, not_exists, not_and, not_not]

end Arithmetic2.EffectiveForm.CoreArithmeticNs1992
