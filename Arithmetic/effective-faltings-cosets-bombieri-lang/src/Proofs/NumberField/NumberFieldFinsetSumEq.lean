module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly41

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs3769
open TopologicalSpace AuxNs4790

theorem finset_sum_eq_lem_62 {α : Type*} {l : α → ℝ} (hl : l.support.Finite)
    (p : α → Prop) :
    ∃ T : Finset α, (∀ w ∈ T, p w) ∧ ∑ᶠ (w : α) (_ : p w), l w = ∑ w ∈ T, l w := by
  classical
  refine ⟨hl.toFinset.filter p, fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  rw [finsum_eq_sum_of_support_subset (s := hl.toFinset.filter p)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp [finsum_eq_if, (Finset.mem_filter.1 hw).2]
  · intro w hw
    rw [Function.mem_support, finsum_eq_if] at hw
    split_ifs at hw with hp
    · simp [hp, hw]
    · exact absurd rfl hw

theorem aux_le_lem_7951 {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) : 0 ≤ w.aux_sym_4393 := by
  cases w with
  | inl v => simp [aux_sym_9762.aux_sym_4393]
  | inr v => exact Real.log_natCast_nonneg _

theorem aux_le_lem_801 (hU : AuxNs965) {k : Type} [Field k] {V : AuxNs4790 k}
    (D : V.AuxNs84) (Z : Closeds V.X) (aux_sym_5944 : Z ≠ ⊤) :
    ∃ Z' : Closeds V.X, Z' ≠ ⊤ ∧ Z ≤ Z' ∧ D.aux_decl_382 ⊆ Z' := by
  obtain ⟨-, hsupp, hunion⟩ := hU k V
  obtain ⟨Z₁, h_step_36164, hs⟩ := hsupp D
  obtain ⟨Z', hZ', hle⟩ :=
    hunion Bool (fun b => if b then Z else Z₁) (by intro b; cases b <;> simpa)
  exact ⟨Z', hZ', by simpa using hle true,
    hs.trans (by simpa using SetLike.coe_subset_coe.2 (hle false))⟩

end aux_sym_5167.AuxNs416.AuxNs3769
