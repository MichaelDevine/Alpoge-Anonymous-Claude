import Proofs.IntermediateField.IntermediateFieldDetComplex

set_option autoImplicit false
set_option synthInstance.checkSynthOrder false
namespace aux_sym_4729.AuxNs5718
open aux_sym_6671 aux_sym_4729.Y
variable [aux_sym_703] {S : AuxStruct232} {i n l b : ℕ} {α β : Type} [Fintype α] [Fintype β]
instance [aux_sym_5701 S (aux_sym_10453 (Fintype.card α + Fintype.card β)) i] : aux_sym_5701 S (aux_sym_10453 (Fintype.card (α ⊕ β))) i :=
  .aux_sym_9211 (T := aux_sym_10453 (Fintype.card α + Fintype.card β)) fun _ h => Fintype.card_sum.trans_le h
instance [aux_sym_5701 S (aux_sym_10453 (Fintype.card α * Fintype.card β)) i] : aux_sym_5701 S (aux_sym_10453 (Fintype.card (α × β))) i :=
  .aux_sym_9211 (T := aux_sym_10453 (Fintype.card α * Fintype.card β)) fun _ h => (Fintype.card_prod _ _).trans_le h
instance [DecidableEq α] [aux_sym_5701 S (aux_sym_10453 (Fintype.card β ^ Fintype.card α)) i] : aux_sym_5701 S (aux_sym_10453 (Fintype.card (α → β))) i :=
  .aux_sym_9211 (T := aux_sym_10453 (Fintype.card β ^ Fintype.card α)) fun _ h => Fintype.card_fun.trans_le h
omit [Fintype α] [Fintype β] in
theorem of_matrix_lem_159 {M : Matrix α β ℤ} (h : ∀ i j, (M i j).natAbs ≤ b) : aux_sym_6738 (aux_sym_10453 b) (aux_sym_10453 M) 0 := ⟨fun _ e i j => (h i j).trans e⟩
theorem aux_lem_7582 {H : aux_sym_7836.AuxNs4060 n l} (σ : aux_sym_5566.Std H) : aux_sym_6738 (aux_sym_10453 n) (aux_sym_10453 H.wt) 0 := ⟨fun _ e i j => ((aux_sym_5566.aux_sym_2116 σ i).2 j).le.trans e⟩
theorem aux_mem_lem_456 {j : ℕ} {α : Type 1} [AuxNs302 α] {s : Set α} (f : s.Finite) (c : α → ℕ) (b : ∀ a ∈ s, aux_sym_5701 S (aux_sym_10453 a) i)
    [h : ∀ a, aux_sym_5701 (S.aux_decl_400 (aux_sym_10453 a)) (aux_sym_10453 (c a)) j] : aux_sym_2678 S (Nat.add j i) aux_sym_10453 fun z => z ∈ upperBounds (c '' s) :=
  .intro (f.toFinset.sup c) (b := ⟨fun R t => Finset.sup_le fun a m => ((h a).le _ ⟨S.mono t (aux_le_lem_2368 i R),
    (b a (f.mem_toFinset.1 m)).le R t⟩).trans (aux_eq_lem_5506 j i R).ge⟩) fun _ ⟨_, m, e⟩ => e ▸ Finset.le_sup (f.mem_toFinset.2 m)
theorem aux_sym_671 {k : ℕ} {β : Type 1} {F : β → AuxStruct232} {P : β → Prop} (j : ℕ) (o : ∃ c, P c) (h : ∀ R, aux_sym_6058 R → S.p R → ∃ c, (F c).p (A j R) ∧ P c)
    [Le (Nat.add j 2) k] : aux_sym_2678 S k F P :=
  .aux_decl_157 o fun R s => (h _ (aux_lem_17084 R) (S.mono s (aux_le_lem_2368 2 R))).imp fun c h => ⟨(F c).mono h.1 ((aux_sym_4136 j R).trans (aux_lem_29977 Le.le le_rfl)), h.2⟩
omit [aux_sym_703] in
theorem sum_le_lem_24 {H : aux_sym_7836.AuxNs4060 n l} (σ : aux_sym_5566.Std H) (k k') : (∑ a, H.wt a k * H.wt a k').natAbs ≤ n * (n * n) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (n * n) fun a _ => (Int.natAbs_mul _ _).trans_le
    (Nat.mul_le_mul ((aux_sym_5566.aux_sym_2116 σ a).2 k).le ((aux_sym_5566.aux_sym_2116 σ a).2 k').le)).trans_eq (by simp))
end aux_sym_4729.AuxNs5718
