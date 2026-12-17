import Proofs.General.AuxLemmas933
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511
import Proofs.Measure.MeasurableMeasureSubgroup

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 AuxNs1531)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

private theorem of_finset_lem_320 {α β : Type} [Fintype α] [Fintype β] {U : α → auxDef_263} {V : β → auxDef_263} {u : α → ℝ} {v : β → ℝ}
    {I I' : Finset aux_sym_247} (hU : AuxNs6477 U u 0) (aux_sym_1596 : ∀ a, DependsOn (U a) (I : Set aux_sym_247)) (hV : AuxNs1531 V v I')
    (aux_sym_9193 : Disjoint I I') : AuxNs6477 (Sum.elim U V) (Sum.elim u v) 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, aux_sym_1328, -⟩ := aux_sym_5167.E.aux_lem_24737
  simpa using aux_sym_1328 U u 0 0 V (fun _ _ => 0) v (fun _ => 0) I I' hV aux_sym_9193 (fun _ _ _ _ => rfl) aux_sym_1596 hU
    (fun _ => le_rfl) (by simp [aux_sym_4249.aux_sym_1256.aux_sym_297])

theorem aux_lem_29682 : auxDef_685 := by
  intro aux_sym_9492 aux_sym_9976 aux_sym_8396 aux_sym_5050 A n ι _ _ K dep τ h_step_33362 h_step_19888
  obtain ⟨aux_sym_488, -, -, -, -, -, -, aux_sym_1449, -⟩ := aux_sym_5167.E.aux_lem_24737
  have aux_sym_8186 := aux_sym_9492 K dep τ h_step_33362.num h_step_19888
  obtain ⟨aux_sym_8658, I₀, -, h_step_20369⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) (K.aux_decl_311 (aux_decl_53 K dep τ))
  obtain ⟨h_step_27968, I₁, d₁, h_step_5869⟩ := aux_sym_1449 I₀ fun x : aux_sym_404 K dep => K.aux_decl_311 (aux_decl_53 K dep τ) (.inl x, ∅)
  obtain ⟨h_step_39115, I₂, d₂, h_step_45425⟩ := aux_sym_1449 (I₀ ∪ I₁) fun x : AuxStruct196 dep => K.aux_decl_311 (aux_decl_53 K dep τ) (.inr x, ∅)
  have left : ∀ {V : auxDef_263} {I : Finset aux_sym_247} (J : Finset aux_sym_247), DependsOn V (I : Set aux_sym_247) →
      DependsOn V ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := fun _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_left)
  have right : ∀ {V : auxDef_263} (I : Finset aux_sym_247) {J : Finset aux_sym_247}, DependsOn V (J : Set aux_sym_247) →
      DependsOn V ((I ∪ J : Finset aux_sym_247) : Set aux_sym_247) := fun _ _ h => h.mono (Finset.coe_subset.2 Finset.subset_union_right)
  have h_step_8158 := of_finset_lem_320 (of_finset_lem_320 (aux_sym_5486 h_step_20369) h_step_20369.1 h_step_5869 d₁)
    (Sum.rec (fun l => left I₁ (h_step_20369.1 l)) fun x => right I₀ (h_step_5869.1 x)) h_step_45425 d₂
  let e : aux_sym_6119 K dep × K.C → (aux_sym_6119 K dep × K.C ⊕ aux_sym_404 K dep) ⊕ AuxStruct196 dep := fun l =>
    if l.2 = ∅ then Sum.map Sum.inr id l.1 else .inl (.inl l)
  have he : Function.Injective e := Function.LeftInverse.injective
    (g := Sum.elim (Sum.elim id fun x => (.inl x, ∅)) fun x => (.inr x, ∅)) (by
      rintro ⟨x | x, c⟩ <;> by_cases hc : c = ∅ <;> simp [e, hc])
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = Sum.elim (Sum.elim aux_sym_8658 h_step_27968) h_step_39115 ∘ e := ⟨_, rfl⟩
  have h_step_36678 : AuxNs6477 Z (K.aux_decl_311 (aux_decl_53 K dep τ)) 0 := by
    convert aux_sym_488 _ _ _ h_step_8158 ⟨e, he⟩ using 1
    funext ⟨x, c⟩
    rcases x with x | x <;> by_cases hc : c = ∅ <;> simp [e, hc]
  have aux_sym_8429 : ∀ x c, c ≠ ∅ → DependsOn (Z (x, c)) (I₀ : Set aux_sym_247) := fun x c hc => by simpa [aux_sym_5944, e, hc] using h_step_20369.1 (x, c)
  have aux_sym_5730 : ∀ x, DependsOn (Z (.inl x, ∅)) (I₁ : Set aux_sym_247) := fun x => by simpa [aux_sym_5944, e] using h_step_5869.1 x
  have aux_sym_2809 : ∀ x, DependsOn (Z (.inr x, ∅)) (I₂ : Set aux_sym_247) := fun x => by simpa [aux_sym_5944, e] using h_step_45425.1 x
  have h_step_52002 : AuxNs6477 (Z ∘ Prod.map Sum.inl id) (K.aux_decl_311 (aux_decl_53 K dep τ ∘ Sum.inl)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_2228 : AuxNs6477 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (K.aux_decl_311 (aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map (aux_sym_363 K dep τ) id, aux_sym_8186.aux_sym_11033.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := aux_sym_9976 K h_step_33362 (Z ∘ Prod.map Sum.inl id) (aux_decl_53 K dep τ ∘ Sum.inl) (aux_sym_10625 K dep τ)
    h_step_52002 (fun x => (aux_sym_8186.size (.inl x)).1) aux_sym_8186.card.2.1 aux_sym_8186.sum.1
  obtain ⟨yp, h_step_10209, hyp, -⟩ := aux_sym_9976 K h_step_33362 Z (aux_decl_53 K dep τ) (aux_sym_7430 K dep τ) h_step_36678
    (fun x => (aux_sym_8186.size x).1) aux_sym_8186.card.1 aux_sym_8186.sum.2.1
  have h_step_21661 : ∀ α : AuxStruct196 dep, K.AuxNs32 (AuxNs75.int α) ((aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ) α) := fun α => by
    rw [← aux_sym_8186.kind.2 α]
    exact (aux_sym_8186.size _).1
  choose Θ hΘ using fun ω => aux_sym_9976 K h_step_33362 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (aux_decl_53 K dep τ ∘ aux_sym_363 K dep τ)
    (aux_sym_5344 K dep τ ω) h_step_2228 h_step_21661 aux_sym_8186.card.2.2 (aux_sym_8186.sum.2.2 ω)
  have ha0 : ∀ x : aux_sym_6119 K dep × Fin n, x.1 ∉ Set.range Sum.inl → aux_decl_275 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_34729 : K.aux_sym_8586 Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ (K.aux_sym_5656 60) 100 1 :=
    aux_sym_8396 K h_step_33362.num Sum.inl Z _ _ _ _ _ _ h_step_36678.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  obtain ⟨U, h, aux_sym_10934, hU⟩ := aux_sym_5050 K h_step_33362.num Z (aux_decl_53 K dep τ) I₀ (I₁ ∪ I₂) (aux_decl_275 K dep τ) y₀ h_step_36678 aux_sym_8186.card.1
    (Finset.disjoint_union_right.2 ⟨d₁, (Finset.disjoint_union_left.1 d₂).1⟩) aux_sym_8429
    (Sum.rec (fun x => left I₂ (aux_sym_5730 x)) fun x => right I₁ (aux_sym_2809 x)) h_step_34729
  exact ⟨{
    I₀ := I₀
    I := I₀ ∪ I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    aux_sym_9193 := d₂
    fld_878 := fun x c => if hc : c = ∅ then hc ▸ right I₀ (aux_sym_5730 x) else left I₁ (aux_sym_8429 _ c hc)
    fld_2982 := aux_sym_2809
    side := ⟨Finset.subset_union_left, aux_sym_8429, aux_sym_10934⟩
    aux_sym_662 := h_step_36678
    fld_1525 := h_step_2228
    aux_sym_4390 := hy₀
    fld_1797 := h_step_34729
    aux_sym_4476 := ⟨h_step_10209, hyp⟩
    fld_2 := fun ω => (hΘ ω).2.1
    fld_2411 := fun ω => aux_sym_8396 K h_step_33362.num (aux_sym_363 K dep τ) Z _ _ _ _ _ _ h_step_36678.1 aux_sym_8186.aux_sym_11033
      aux_sym_8186.kind.2 (aux_sym_8186.fld_2426 ω).1 (aux_sym_8186.fld_2426 ω).2 (hΘ ω).2.1
    aux_sym_5050 := hU }⟩

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
