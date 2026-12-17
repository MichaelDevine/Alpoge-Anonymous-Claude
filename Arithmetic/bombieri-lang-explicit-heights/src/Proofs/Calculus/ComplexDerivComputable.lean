import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation77

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs5169

open V.aux_sym_956

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem of_complex_lem_615 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs344 R) (e : ∀ a x, R a x ↔ S a x) :
    AuxNs344 S := by
  obtain ⟨E, hE, hR⟩ := h
  exact ⟨E, hE, fun a x => (e a x).symm.trans (hR a x)⟩

theorem of_complex_lem_185 {R S : α → (ℕ → ℂ) → Prop} (h : AuxNs125 R) (e : ∀ a x, R a x ↔ S a x) :
    AuxNs125 S :=
  ⟨of_complex_lem_615 h.1 e, of_complex_lem_615 h.2 fun a x => not_congr (e a x)⟩

theorem aux_lem_3520 {φ ψ : α → (ℕ → ℂ) → ℂ} (h : aux_sym_170 φ) (e : ∀ a x, φ a x = ψ a x) : aux_sym_170 ψ := by
  have : φ = ψ := funext fun a => funext fun x => e a x
  exact this ▸ h

theorem aux_lem_10343 {P : α → Prop} (h : PrimrecPred P) : ComputablePred P := by
  obtain ⟨i, h⟩ := h
  exact ⟨i, h.to_comp⟩

theorem complex_lem_384 (dl : RingHomComplexComputableStruct) {P : α → Prop} (h : PrimrecPred P) :
    AuxNs125 fun a (_ : ℕ → ℂ) => P a :=
  ⟨dl.pure (aux_lem_10343 h), dl.pure (aux_lem_10343 h.not)⟩

theorem of_complex_computable_lem_6 (aux_sym_4070 : MatrixDetComputableStruct) {φ : β → (ℕ → ℂ) → ℂ} {f : α → β} (h : aux_sym_170 φ) (hf : Primrec f) :
    aux_sym_170 fun a x => φ (f a) x :=
  aux_sym_4070.comp h hf.to_comp Computable.snd

theorem complex_of_computable_lem_2 (aux_sym_4070 : MatrixDetComputableStruct) {n : α → ℕ} (hn : Primrec n) : aux_sym_170 fun a (_ : ℕ → ℂ) => (n a : ℂ) := by
  have := aux_sym_4070.sum (φ := fun (_ : α × ℕ) (_ : ℕ → ℂ) => ((1 : ℤ) : ℂ)) (aux_sym_4070.int (Computable.const 1))
    (Primrec.list_range.comp hn).to_comp
  exact aux_lem_3520 this fun a x => by simp

theorem of_computable_list_lem_5 (aux_sym_4070 : MatrixDetComputableStruct) {T : α → List ℕ} (hT : Primrec T) :
    aux_sym_170 fun (p : α × ℕ) x => aux_sym_357 (T p.1) x p.2 :=
  aux_sym_4070.pick hT.to_comp (aux_sym_4070.var Computable.snd)

theorem of_complex_computable_lem_8 (cl : MvpolyMatrixDetStruct3) (aux_sym_4070 : MatrixDetComputableStruct) {Q : α → AuxNs44} (hQ : Primrec Q)
    {φ : α → (ℕ → ℂ) → ℂ} {ψ : α × ℕ → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    AuxNs125 fun a x => AuxNs1551 (Q a) (φ a x) fun i => ψ (a, i) x := by
  have hc := aux_sym_4070.cons hφ hψ
  have h1 := aux_sym_4070.eq (aux_sym_4070.val hQ.to_comp hc) (aux_sym_4070.int (Computable.const 0))
  have h2 := aux_sym_4070.not (aux_sym_4070.eq (aux_sym_4070.val (cl.deriv.comp (Computable.const 0) hQ.to_comp) hc)
    (aux_sym_4070.int (Computable.const 0)))
  exact of_complex_lem_185 (aux_sym_4070.and h1 h2) fun a x => by simp [AuxNs1551]

end aux_sym_5167.AuxNs5782.AuxNs5169
