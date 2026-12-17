import Proofs.NumberField.NumberFieldMatrixLog3

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
open aux_sym_4249 NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033 AuxStruct26.Sub

namespace AuxNs603
variable (A : AuxStruct6) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_eq_lem_8166 (e : ι ≃ κ) {S : A.M.Sub ι} (hS : A.B.toAuxStruct53.AuxNs457 S) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) : A.dg.deg T = A.dg.deg S := by
  rw [← A.dg.reindex e S hS]
  have act : ∀ x : ι → A.M.W, aux_sym_47 A.M.W (aux_sym_2775 A.F e) x = fun k => x (e.symm k) :=
    eq_of_matrix_lem_220 e.symm _ (fun k => by simp [aux_sym_2775]) fun k i hi => by
      simp only [aux_sym_2775, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  refine congrArg _ (aux_eq_lem_16641 fun x => (h x).trans ?_)
  constructor
  · exact fun hx => ⟨_, hx, by simp [act]⟩
  · rintro ⟨y, hy, rfl⟩
    simpa [act] using hy

theorem aux_eq_zero_lem_1715 [IsEmpty ι] (S : A.M.Sub ι) : A.dg.deg S = 0 := by
  have eq : ∀ S' : A.M.Sub ι, S' = ⊥ := fun S' => aux_eq_lem_16641 fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S'.1.zero_mem⟩
  have hS : A.B.toAuxStruct53.AuxNs457 S := eq S ▸ AuxStruct26.AuxNs457.bot ι
  have h := A.dg.reindex (Equiv.equivOfIsEmpty (ι ⊕ ι) ι) _ (AuxStruct26.AuxNs457.aux_sym_6126 hS hS)
  rw [eq (AuxStruct26.Sub.map _ _), ← eq S, A.dg.aux_sym_6126 S S hS hS] at h
  linarith

theorem sum_eq_lem_175 (J : Type) [Fintype J] : ∀ S : J → A.M.Sub ι, (∀ j, A.B.toAuxStruct53.AuxNs457 (S j)) →
    A.dg.deg (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j) := by
  refine Fintype.induction_empty_option (P := fun J _ => ∀ S : J → A.M.Sub ι,
    (∀ j, A.B.toAuxStruct53.AuxNs457 (S j)) → A.dg.deg (AuxStruct26.Sub.aux_decl_151 S : A.M.Sub (ι × J)) = ∑ j, A.dg.deg (S j))
    ?_ ?_ ?_ J
  · intro J J' _ e ih S hS
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _ fun j => hS (e j)]
    refine aux_eq_lem_8166 A ((Equiv.refl ι).prodCongr e) (AuxStruct26.AuxNs457.aux_decl_151 fun j => hS (e j)) fun x => ?_
    rw [aux_sym_46, aux_sym_46]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S _ => (aux_eq_zero_lem_1715 A _).trans Finset.sum_empty.symm
  · intro J _ ih S hS
    have hS' : ∀ j, A.B.toAuxStruct53.AuxNs457 (S (some j)) := fun j => hS _
    rw [Fintype.sum_option, ← ih _ hS', ← A.dg.aux_sym_6126 _ _ (hS none) (AuxStruct26.AuxNs457.aux_decl_151 hS')]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine aux_eq_lem_8166 A e (AuxStruct26.AuxNs457.aux_sym_6126 (hS none) (AuxStruct26.AuxNs457.aux_decl_151 hS')) fun x => ?_
    rw [aux_sym_46, aux_iff_lem_1132, aux_sym_46, Option.forall]
    rfl

theorem sum_eq_lem_266 {U : ι → A.M.Sub Unit} (h : ∀ j, A.B.toAuxStruct53.AuxNs457 (U j)) :
    A.dg.deg (aux_sym_10033.aux_sym_3244 U) = ∑ j, A.dg.deg (U j) := by
  rw [← sum_eq_lem_175 A ι U h]
  refine aux_eq_lem_8166 A (Equiv.uniqueProd ι Unit) (AuxStruct26.AuxNs457.aux_decl_151 h) fun x => ?_
  rw [aux_sym_46, aux_sym_10033.aux_iff_lem_857]
  rfl

theorem sum_eq_lem_127 (y : A.M.F) {R : ℕ} (hy : AuxNs2652 y R) :
    A.D y = -∑ j ∈ Finset.range (2 * R), A.aux_sym_377 (y.step ((R : ℝ) - j)) := by
  rw [AuxStruct6.D, hy.integral_lem_8 A.aux_sym_377 A.aux_lem_32774 A.aux_eq_zero_lem_858,
    AuxNs6798.finset_sum_eq_lem_166 R fun a => A.aux_sym_377 (y.step a)]

end AuxNs603

open AuxNs603 in
theorem aux_lem_13374 : AuxNs603 := by
  intro A k E
  rw [AuxNs6798.lam, sum_eq_lem_266 A (U := fun i : AuxNs6798.AuxNs5479 E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ)))
    fun i => (E.fin i.1).2 _, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [sum_eq_lem_127 A (E.z v) (E.int v), neg_neg, Finset.sum_range]
  rfl

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802
