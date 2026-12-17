import Proofs.Valuation.ValuationAlgHomSubringEq2

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

private theorem aux_eq_lem_6693 (hC : AuxNs2638) (P : aux_sym_9762 k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.aux_decl_218 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.aux_sym_61 g⁻¹ else 0) = max 0 (-P.aux_sym_61 g) := by
  have hi : P.aux_sym_61 g⁻¹ = -P.aux_sym_61 g := P.aux_eq_lem_15486 hC.aux_sym_7194 hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.aux_sym_61 g) 0 with h | h | h
  · have h1 : P.aux_decl_218 1 g⁻¹ := (P.aux_iff_lem_967 hg').2 (by omega)
    have h0 : P.aux_decl_218 0 g⁻¹ := P.aux_lem_27824 (by norm_num) h1
    have aux_sym_6589 : P.val g⁻¹ = 0 := (P.aux_iff_lem_8 hC h0).2 h1
    simp only [aux_sym_6589, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.aux_decl_218 0 g⁻¹ := by rw [P.aux_iff_lem_967 hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem sum_eq_lem_32 (hC : AuxNs2638) {g : F} (hg : g ≠ 0) :
    (aux_decl_448 k g).aux_sym_5160 = ∑ᶠ P : aux_sym_9762 k F, max 0 (-P.aux_sym_61 g) := by
  unfold AuxNs84.aux_sym_5160 Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (aux_decl_448 k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [aux_sym_171 hC.fld_2726 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, aux_sym_171 hC.fld_2726 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem aux_lem_4577 (hC : AuxNs2638) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : aux_sym_9762 k F => max 0 (-P.aux_sym_61 g)).Finite := by
  refine (hC.fld_2726 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem sum_eq_lem_688 {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem aux_lem_16007 : auxDef_10838 := by
  intro hC hG hK h_step_14129 L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have aux_sym_7803 : ∀ (w : Valuation F ℝ≥0) (z : F), AuxNs4021 b w z → w z = 1 ∧ AuxNs4021 b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        AuxNs4021 b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have h_step_38659 : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have aux_sym_3753 : ∀ i, V.v i f = 1 := fun i => (aux_sym_7803 _ _ (h_step_38659 i)).1
  obtain ⟨i0⟩ := S.pos
  have aux_sym_706 : f ≠ 0 := by
    have := (aux_sym_7803 _ _ (h_step_38659 i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : auxDef_269 b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (aux_sym_7803 w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (aux_sym_7803 w f h).2.1
  have h_step_1022 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, aux_sym_3753 i, inv_one]
  have key := h_step_14129 L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist h_step_1022
  have hL : ∑ᶠ (x : aux_sym_9762 Ω F) (_ : x.aux_decl_218 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.aux_sym_61 f⁻¹ =
      ∑ᶠ x : aux_sym_9762 Ω F, max 0 (-x.aux_sym_61 f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact aux_eq_lem_6693 hC x aux_sym_706 (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have h_step_23599 : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (aux_sym_3753 i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.aux_sym_2057 i f (le_of_eq (aux_sym_3753 i))).1 h
    rw [aux_sym_3753 i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.aux_sym_10325) (_ : V.aux_sym_8954 f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.aux_sym_61 (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.aux_sym_10325, max 0 (-β.2.aux_sym_61 (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold AuxStruct285.aux_sym_8954 AuxStruct285.ev
    rw [h_step_23599 β.1]
    exact aux_eq_lem_6693 hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [sum_eq_lem_32 hC aux_sym_706, ← hL, key, hR,
    sum_eq_lem_688 _ fun i => aux_lem_4577 hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (sum_eq_lem_32 hC (hg0 i)).symm

end aux_sym_5167.AuxNs6291.AuxNs6813
