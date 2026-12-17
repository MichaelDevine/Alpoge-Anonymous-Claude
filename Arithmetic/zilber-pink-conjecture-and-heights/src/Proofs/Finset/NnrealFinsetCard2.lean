import Proofs.General.AuxLemmas597
import Proofs.General.CardLe3
import Proofs.General.AuxLemmas511
import Proofs.Measure.MeasurableMeasureSubgroup3

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_5167.E (auxDef_263 AuxNs6477 AuxNs1531)
open aux_sym_5167.G (aux_sym_788 AuxStruct196)

private theorem aux_sym_5486 {β : Type} [Fintype β] {V : β → auxDef_263} {w : β → ℝ} {I : Finset aux_sym_247}
    (h : AuxNs1531 V w I) : AuxNs6477 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, eq_zero_of_measure_lem_2])⟩

private theorem aux_le_lem_2852 {A : AuxStruct6} {n : ℕ} {K : aux_sym_190 A n} (hK : K.AuxNs2514) {σ : Type} {z : σ → ℝ}
    (hz : ∀ α, K.aux_sym_10236 ≤ z α) (l : σ × K.C) : K.aux_sym_10236 ≤ K.aux_decl_311 z l := by
  have hI : (l.2.card : ℝ) ≤ K.r := by
    exact_mod_cast (Finset.card_le_univ l.2).trans_eq (Fintype.card_fin _)
  have hoff : 0 ≤ finsetCardDef K.x l.2 :=
    mul_nonneg (mul_nonneg zero_le_two hK.aux_sym_9445.2.2.2.2.2) (sub_nonneg.2 hI)
  exact (hz l.1).trans (le_add_of_nonneg_right hoff)

theorem aux_lem_29682 : auxDef_685 := by
  intro aux_sym_9492 aux_sym_9976 aux_sym_8396 aux_sym_5050 A n ι _ _ K dep τ h_step_33362 h_step_19888
  obtain ⟨aux_sym_488, -, -, -, -, -, -, aux_sym_1449, aux_sym_1328, -⟩ := aux_sym_5167.E.aux_lem_24737
  have aux_sym_8186 := aux_sym_9492 K dep τ h_step_33362.num h_step_19888
  obtain ⟨h_step_27968, I₁, -, h_step_5869⟩ := aux_sym_1449 (∅ : Finset aux_sym_247) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl))
  obtain ⟨h_step_39115, I₂, hdisj, h_step_45425⟩ := aux_sym_1449 I₁ (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr))
  have h_step_8158 := aux_sym_1328 h_step_27968 (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl)) 0 0 h_step_39115 (fun _ _ => 0)
    (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inr)) (fun _ => 0) I₁ I₂ h_step_45425 hdisj (by intro b x y h; rfl) h_step_5869.1
    (aux_sym_5486 h_step_5869) (fun _ => le_rfl) (by simp [aux_sym_4249.aux_sym_1256.aux_sym_297])
  set Z : aux_sym_6119 K dep × K.C → auxDef_263 := Sum.elim h_step_27968 h_step_39115 ∘ Equiv.sumProdDistrib _ _ _ with aux_sym_5944
  have h_step_36678 : AuxNs6477 Z (K.aux_decl_311 (aux_decl_53 K dep)) 0 := by
    have := aux_sym_488 _ _ _ h_step_8158 (Equiv.sumProdDistrib (aux_sym_404 K dep) (AuxStruct196 dep) K.C).toEmbedding
    convert this using 1
    · funext l ω
      rcases l with ⟨x | x, c⟩ <;> simp [aux_sym_5944]
    · funext l
      rcases l with ⟨x | x, c⟩ <;> rfl
    · simp
  have h_step_52002 : AuxNs6477 (Z ∘ Prod.map Sum.inl id) (K.aux_decl_311 (aux_decl_53 K dep ∘ Sum.inl)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
  have h_step_2228 : AuxNs6477 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (K.aux_decl_311 (aux_decl_53 K dep ∘ aux_sym_363 K dep τ)) 0 :=
    aux_sym_488 _ _ _ h_step_36678 ⟨Prod.map (aux_sym_363 K dep τ) id, aux_sym_8186.aux_sym_11033.prodMap Function.injective_id⟩
  obtain ⟨y₀, -, hy₀, -⟩ := aux_sym_9976 K h_step_33362 (Z ∘ Prod.map Sum.inl id) (aux_decl_53 K dep ∘ Sum.inl) (aux_sym_10625 K dep τ)
    h_step_52002 (fun x => (aux_sym_8186.size (.inl x)).1) aux_sym_8186.card.2.1 aux_sym_8186.sum.1
  obtain ⟨yp, h_step_10209, hyp, -⟩ := aux_sym_9976 K h_step_33362 Z (aux_decl_53 K dep) (aux_sym_7430 K dep τ) h_step_36678
    (fun x => (aux_sym_8186.size x).1) aux_sym_8186.card.1 aux_sym_8186.sum.2.1
  have h_step_21661 : ∀ α : AuxStruct196 dep, K.AuxNs32 (AuxNs75.int α) ((aux_decl_53 K dep ∘ aux_sym_363 K dep τ) α) := fun α => by
    rw [← aux_sym_8186.kind.2 α]
    exact (aux_sym_8186.size _).1
  choose Θ hΘ using fun ω => aux_sym_9976 K h_step_33362 (Z ∘ Prod.map (aux_sym_363 K dep τ) id) (aux_decl_53 K dep ∘ aux_sym_363 K dep τ)
    (aux_sym_5344 K dep τ ω) h_step_2228 h_step_21661 aux_sym_8186.card.2.2 (aux_sym_8186.sum.2.2 ω)
  have ha0 : ∀ x : aux_sym_6119 K dep × Fin n, x.1 ∉ Set.range Sum.inl → aux_decl_275 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ h
    · exact absurd ⟨x, rfl⟩ h
    · rfl
  have h_step_34729 : K.aux_sym_8586 Z (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ (K.aux_sym_5656 60) 100 1 :=
    aux_sym_8396 K h_step_33362.num Sum.inl Z _ _ _ _ _ _ h_step_36678.1 Sum.inl_injective (fun _ => rfl)
      (fun _ _ => rfl) ha0 hy₀
  have hcard : Fintype.card (aux_sym_6119 K dep × K.C) ≤ K.Q ^ 15 * 2 ^ K.r := by
    rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ aux_sym_8186.card.1
  obtain ⟨U, h, hU⟩ := aux_sym_5050 K h_step_33362.num Z (K.aux_decl_311 (aux_decl_53 K dep)) (K.aux_sym_6674 _) (aux_decl_275 K dep τ) y₀ h_step_36678
    (aux_le_lem_2852 h_step_33362.num fun x => (aux_sym_8186.size x).2) hcard h_step_34729
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Z
    y₀ := y₀
    yp := yp
    Θ := Θ
    U := U
    h := h
    aux_sym_9193 := hdisj
    fld_878 := fun x c => h_step_5869.1 (x, c)
    fld_2982 := fun x c => h_step_45425.1 (x, c)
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
