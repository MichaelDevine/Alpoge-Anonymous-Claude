import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6
import Proofs.Measure.MeasurableMeasureSubgroup3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

theorem aux_lem_29682 : auxDef_685 := by
  intro aux_sym_8572 aux_sym_9492 aux_sym_9045 A d n ι _ _ K dep τ h_step_33362 h_step_19888
  obtain ⟨aux_sym_488, aux_sym_5703, -, -, -, -, -, aux_sym_1449, aux_sym_1328, -⟩ := aux_sym_8572.var
  have aux_sym_8186 := aux_sym_9492 K dep τ h_step_33362.num h_step_19888
  have aux_sym_5381 := aux_sym_9045 K h_step_33362.num (aux_sym_6119 K dep)
  obtain ⟨h_step_27968, I₁, -, h_step_5869⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) (aux_decl_53 K dep ∘ Sum.inl)
  obtain ⟨h_step_39115, I₂, hdisj, h_step_45425⟩ := aux_sym_1449 I₁ (aux_decl_53 K dep ∘ Sum.inr)
  have h_step_8158 := aux_sym_1328 h_step_27968 (aux_decl_53 K dep ∘ Sum.inl) 0 0 h_step_39115 (fun _ _ => 0) (aux_decl_53 K dep ∘ Sum.inr)
    (fun _ => 0) I₁ I₂ h_step_45425 hdisj (by intro b x y h; rfl) h_step_5869.1 (aux_sym_5486 h_step_5869)
    (fun _ => le_rfl) (by simp [aux_sym_297])
  have h_step_36678 : AuxNs6477 (Sum.elim h_step_27968 h_step_39115) (aux_decl_53 K dep) 0 := by
    convert h_step_8158 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have h_step_52002 : AuxNs6477 (Sum.elim h_step_27968 h_step_39115 ∘ Sum.inl) (aux_decl_53 K dep ∘ Sum.inl) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Sum.inl, Sum.inl_injective⟩
  have h_step_2228 : AuxNs6477 (Sum.elim h_step_27968 h_step_39115 ∘ aux_sym_363 K dep τ) (aux_decl_53 K dep ∘ aux_sym_363 K dep τ) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨aux_sym_363 K dep τ, aux_sym_8186.aux_sym_11033⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h_step_33362.aux_sym_6667 (Sum.elim h_step_27968 h_step_39115 ∘ Sum.inl) (aux_decl_53 K dep ∘ Sum.inl) (aux_sym_10625 K dep τ)
    (fun x => ⟨(aux_sym_8186.size (.inl x)).1, aux_sym_5703 _ _ _ h_step_52002 x⟩) aux_sym_8186.card.2.1 aux_sym_8186.sum.1
  obtain ⟨yp, h_step_10209, hyp, -⟩ := h_step_33362.aux_sym_6667 (Sum.elim h_step_27968 h_step_39115) (aux_decl_53 K dep) (aux_sym_7430 K dep τ)
    (fun x => ⟨(aux_sym_8186.size x).1, aux_sym_5703 _ _ _ h_step_36678 x⟩) aux_sym_8186.card.1 aux_sym_8186.sum.2.1
  choose Θ hΘ using fun ω => h_step_33362.aux_sym_6667 (Sum.elim h_step_27968 h_step_39115 ∘ aux_sym_363 K dep τ) (aux_decl_53 K dep ∘ aux_sym_363 K dep τ)
    (aux_sym_5344 K dep τ ω) (fun x => ⟨(aux_sym_8186.size _).1, aux_sym_5703 _ _ _ h_step_2228 x⟩) aux_sym_8186.card.2.2 (aux_sym_8186.sum.2.2 ω)
  have ha0 : ∀ x : aux_sym_6119 K dep × Fin n, x.1 ∉ Set.range Sum.inl → aux_decl_275 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim h_step_27968 h_step_39115
    y₀ := y₀
    yp := yp
    Θ := Θ
    aux_sym_9193 := hdisj
    fld_878 := fun x => h_step_5869.1 x
    fld_2982 := fun x => h_step_45425.1 x
    aux_sym_662 := h_step_36678
    fld_1525 := h_step_2228
    aux_sym_4390 := hy₀
    fld_1797 := aux_sym_5381.ext Sum.inl _ _ _ _ _ _ _ Sum.inl_injective (fun _ _ => rfl) ha0 hy₀
    aux_sym_4476 := ⟨h_step_10209, hyp⟩
    fld_2 := fun ω => (hΘ ω).2.1
    fld_2411 := fun ω => aux_sym_5381.ext (aux_sym_363 K dep τ) _ _ _ _ _ _ _ aux_sym_8186.aux_sym_11033 (aux_sym_8186.fld_2426 ω).1
      (aux_sym_8186.fld_2426 ω).2 (hΘ ω).2.1 }⟩

end aux_sym_5167.E.AuxStruct286
