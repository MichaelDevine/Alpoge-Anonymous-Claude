import Proofs.MvPolynomial.MvpolyMatrixDet132

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956 Encodable AuxNs3870

namespace AuxNs6615

variable {α β : Type} [Primcodable α] [Primcodable β] (D : RingHomComplexComputableStruct)
include D

theorem eq_of_complex_lem_45 (aux_sym_7773 : mvpolyCoeffMultisetDef) {φ ψ : α → (ℕ → ℂ) → ℂ} (hφ : aux_sym_170 φ) (hψ : aux_sym_170 ψ) :
    AuxNs125 fun a x => φ a x = ψ a x := by
  have h2 := of_complex_lem_476 D hφ hψ
  refine ⟨of_complex_lem_615 (aux_sym_216 D h2 (l := fun _ => [true, false]) (Computable.const _)
      (aeval_eq_zero_of_mvpoly_lem_29 D aux_sym_7773 (X 3 - X 1))) fun a x => ?_,
    of_complex_lem_615 (aux_sym_216 D h2 (l := fun _ => [true, false]) (Computable.const _)
      (aeval_eq_zero_of_mvpoly_lem_41 D aux_sym_7773 (X 3 - X 1))) fun a x => ?_⟩
  · simp only [map_sub, aeval_X, eq_of_complex_lem_755, aux_eq_lem_4154, sub_eq_zero]
    exact aux_lem_12694 (G := fun u v => u = v)
  · simp only [map_sub, aeval_X, eq_of_complex_lem_755, aux_eq_lem_4154, sub_eq_zero]
    exact aux_lem_12694 (G := fun u v => ¬ u = v)

omit D in
theorem of_complex_lem_24 {R : α → (ℕ → ℂ) → Prop} (hR : AuxNs125 R) : AuxNs125 fun a x => ¬ R a x :=
  ⟨hR.2, of_complex_lem_615 hR.1 fun _ _ => not_not.symm⟩

theorem of_complex_lem_197 {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs125 R) (hS : AuxNs125 S) :
    AuxNs125 fun a x => R a x ∧ S a x :=
  ⟨D.and hR.1 hS.1, of_complex_lem_615 (D.or hR.2 hS.2) fun _ _ => not_and_or.symm⟩

theorem of_complex_lem_742 {R S : α → (ℕ → ℂ) → Prop} (hR : AuxNs125 R) (hS : AuxNs125 S) :
    AuxNs125 fun a x => R a x ∨ S a x :=
  ⟨D.or hR.1 hS.1, of_complex_lem_615 (D.and hR.2 hS.2) fun _ _ => not_or.symm⟩

theorem mem_of_complex_computable_lem {R : α × β → (ℕ → ℂ) → Prop} {l : α → List β} (hR : AuxNs125 R) (hl : Computable l) :
    (AuxNs125 fun a x => ∀ b ∈ l a, R (a, b) x) ∧ AuxNs125 fun a x => ∃ b ∈ l a, R (a, b) x :=
  ⟨⟨D.all hR.1 hl, of_complex_lem_615 (D.any hR.2 hl) fun _ _ => by simp⟩,
    ⟨D.any hR.1 hl, of_complex_lem_615 (D.all hR.2 hl) fun _ _ => by simp⟩⟩

theorem lt_of_complex_computable_lem {R : α × ℕ → (ℕ → ℂ) → Prop} {n : α → ℕ} (hR : AuxNs125 R) (hn : Computable n) :
    (AuxNs125 fun a x => ∀ i < n a, R (a, i) x) ∧ AuxNs125 fun a x => ∃ i < n a, R (a, i) x := by
  obtain ⟨h1, h2⟩ := mem_of_complex_computable_lem D hR (aux_sym_9224.aux_sym_7783.aux_lem_230 hn)
  exact ⟨⟨of_complex_lem_615 h1.1 fun _ _ => by simp, of_complex_lem_615 h1.2 fun _ _ => by simp⟩,
    ⟨of_complex_lem_615 h2.1 fun _ _ => by simp, of_complex_lem_615 h2.2 fun _ _ => by simp⟩⟩

theorem exists_of_complex_lem_19 {ι : α → Type} [∀ a, Fintype (ι a)] {e : ∀ a, ι a → β} {R : α × β → (ℕ → ℂ) → Prop}
    (he : aux_sym_688 e) (hR : AuxNs344 R) :
    (AuxNs344 fun a x => ∀ i, R (a, e a i) x) ∧ AuxNs344 fun a x => ∃ i, R (a, e a i) x := by
  obtain ⟨L, hL, h_step_36575⟩ := he
  have hmem : ∀ a b, b ∈ L a ↔ ∃ i, e a i = b := fun a b => by
    rw [← Multiset.mem_coe, h_step_36575]
    simp
  refine ⟨of_complex_lem_615 (D.all hR hL) fun a x => ?_, of_complex_lem_615 (D.any hR hL) fun a x => ?_⟩
  · simp only [hmem, forall_exists_index, forall_apply_eq_imp_iff]
  · simp only [hmem, exists_exists_eq_and]

end AuxNs6615

theorem aux_lem_30081 : AuxNs6615 := fun aux_sym_7773 aux_sym_5538 D =>
  { comp := fun hφ hf aux_sym_6589 => AuxNs6615.of_complex_computable_lem_4 D hφ hf aux_sym_6589
    var := fun hf => AuxNs6615.of_computable_lem_24 D aux_sym_5538 hf
    int := fun hf => AuxNs6615.complex_of_computable_lem_3 D aux_sym_5538 hf
    val := fun hc hφ => AuxNs6615.of_complex_computable_lem D aux_sym_5538 hc hφ
    add := fun hφ hψ => AuxNs6615.of_complex_lem_814 D aux_sym_7773 hφ hψ
    sub := fun hφ hψ => AuxNs6615.of_complex_lem_964 D aux_sym_7773 hφ hψ
    mul := fun hφ hψ => AuxNs6615.aux_lem_1615 D aux_sym_7773 hφ hψ
    div := fun hφ hψ => AuxNs6615.of_complex_lem_523 D aux_sym_7773 hφ hψ
    pow := fun hφ hn => AuxNs6615.of_complex_computable_lem_5 D aux_sym_5538 hφ hn
    ite := fun hb hφ hψ => AuxNs6615.of_complex_lem_371 D hb hφ hψ
    cons := fun hφ hψ => AuxNs6615.of_complex_lem_722 D hφ hψ
    pick := fun hT hψ => AuxNs6615.of_complex_computable_lem_9 D aux_sym_5538 hT hψ
    sum := fun hφ hl => AuxNs6615.sum_of_complex_computable_lem D hφ hl
    prod := fun hφ hl => AuxNs6615.prod_of_complex_computable_lem D hφ hl
    det := fun hn hφ => AuxNs6615.det_of_complex_lem_3 D aux_sym_5538 hn hφ
    aux_sym_5172 := fun he hφ => AuxNs6615.sum_prod_of_complex_lem D he hφ
    eq := fun hφ hψ => AuxNs6615.eq_of_complex_lem_45 D aux_sym_7773 hφ hψ
    not := fun hR => AuxNs6615.of_complex_lem_24 hR
    and := fun hR hS => AuxNs6615.of_complex_lem_197 D hR hS
    or := fun hR hS => AuxNs6615.of_complex_lem_742 D hR hS
    computable_list_fld := fun hR hl => AuxNs6615.mem_of_complex_computable_lem D hR hl
    below := fun hR hn => AuxNs6615.lt_of_complex_computable_lem D hR hn
    fld_1261 := fun he hR => AuxNs6615.exists_of_complex_lem_19 D he hR }

end aux_sym_5167.AuxNs5782
