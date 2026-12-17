import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix40

noncomputable section

namespace aux_sym_5167.aux_sym_7037.AuxNs3396

open V.aux_sym_956 AuxNs5782 Encodable

variable {α : Type} [Primcodable α]

theorem of_complex_lem_131 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) (e : ∀ a x, S a x ↔ R a x) :
    AuxNs344 S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem of_complex_lem_685 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs125 R) (e : ∀ a x, S a x ↔ R a x) :
    AuxNs125 S :=
  ⟨of_complex_lem_131 h.1 e, of_complex_lem_131 h.2 fun a x => not_congr (e a x)⟩

theorem aux_sym_256 (T : AuxNs210) {φ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) : AuxNs125 fun a x => φ a x = 0 :=
  of_complex_lem_685 (T.term.eq h (T.term.int (f := fun _ : α => (0 : ℤ)) (Computable.const 0)))
    fun a x => by simp

theorem of_computable_lem_41 (T : AuxNs210) {c : α → AuxNs44} (hc : Computable c) : aux_sym_170 fun a x => (c a).val x :=
  T.term.val (φ := fun p x => x p.2) hc (T.term.var Computable.snd)

theorem complex_of_computable_lem_4 (T : AuxNs210) {c : α → AuxNs44} (hc : Computable c) :
    aux_sym_170 fun a (z : ℕ → ℂ) => (c a).val fun i => z (i + 1) :=
  T.term.val (φ := fun p z => z (p.2 + 1)) hc (T.term.var (Computable.succ.comp Computable.snd))

theorem eq_of_complex_lem_185 (z : ℕ → ℂ) : aux_decl_83 (z 0) (fun i => z (i + 1)) = z := funext fun i => by cases i <;> rfl

theorem exists_of_complex_lem_33 (T : AuxNs210) {B : α → (ℕ → ℂ) → Prop} (h : AuxNs344 B) :
    AuxNs344 fun a x => ∃ t, B a (aux_decl_83 t x) := by
  have aux_sym_6589 : Computable fun q : α × ℕ => if q.2 = 0 then 1 else 2 * (q.2 - 1) :=
    (Primrec.ite (PrimrecRel.comp Primrec.eq Primrec.snd (Primrec.const 0)) (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))).to_comp
  have h1 := T.fld_2339.comp h Computable.id aux_sym_6589
  have h2 : AuxNs344 fun a (z : ℕ → ℂ) => B a (aux_decl_83 (z (2 * 0 + 1)) fun i => z (2 * i)) := by
    refine of_complex_lem_131 h1 fun a z => ?_
    have e : (aux_decl_83 (z (2 * 0 + 1)) fun i => z (2 * i)) = fun i => z (if i = 0 then 1 else 2 * (i - 1)) := by
      funext i
      cases i with
      | zero => show z (2 * 0 + 1) = _; simp
      | succ n => show z (2 * n) = _; simp
    rw [e]
    exact Iff.rfl
  exact of_complex_lem_131 (T.fld_2339.ex (R := fun a x y => B a (aux_decl_83 (y 0) x)) h2) fun a x =>
    ⟨fun ⟨t, ht⟩ => ⟨fun _ => t, ht⟩, fun ⟨y, hy⟩ => ⟨y 0, hy⟩⟩

@[reducible] def complexListDef_4 (b : List AuxNs44 × AuxNs44) (x : ℕ → ℂ) : Prop :=
  (∃ t, b.2.val (aux_decl_83 t x) ≠ 0) ∧ ((∀ t, auxDef_258 b.1 (aux_decl_83 t x) → b.2.val (aux_decl_83 t x) = 0) ∨
    ∀ t, ¬auxDef_258 b.1 (aux_decl_83 t x) → b.2.val (aux_decl_83 t x) = 0)

theorem list_lem_4 (T : AuxNs210) (hC : auxDef_218) :
    AuxNs344 fun (b : List AuxNs44 × AuxNs44) x => complexListDef_4 b x := by
  have h_step_45126 : AuxNs344 fun (b : List AuxNs44 × AuxNs44) (u : ℕ → ℂ) => auxDef_258 b.1 u :=
    ⟨fun b => b.1, Computable.fst, fun _ _ => Iff.rfl⟩
  have aux_sym_8036 : AuxNs344 fun (b : List AuxNs44 × AuxNs44) (u : ℕ → ℂ) => ¬b.2.val u = 0 :=
    (aux_sym_256 T (of_computable_lem_41 T Computable.snd)).2
  have d1 := exists_of_complex_lem_33 T aux_sym_8036
  have d2 := hC _ _ (exists_of_complex_lem_33 T (T.fld_2339.and h_step_45126 aux_sym_8036))
  have d3 := hC _ _ (exists_of_complex_lem_33 T (T.fld_2339.and (hC _ _ h_step_45126) aux_sym_8036))
  refine of_complex_lem_131 (T.fld_2339.and d1 (T.fld_2339.or d2 d3)) fun b x => ?_
  simp only [complexListDef_4, ne_eq, not_exists, not_and, not_not]

end aux_sym_5167.aux_sym_7037.AuxNs3396
