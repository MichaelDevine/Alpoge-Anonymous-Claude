import Proofs.IntermediateField.IntermediateFieldValuationAlgHom6
import Proofs.Valuation.ValuationAlgHomSubmonoidNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs2339

open Module
open scoped NNReal Classical

theorem aux_lem_19257 {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra Ω F] {S S' : AuxNs5357 L} {M : AuxStruct121 Ω F S}
    {M' : AuxStruct121 Ω F S'} {e : S.aux_sym_10325 ≃ S'.aux_sym_10325} (h : M.AuxNs394 M' e) : M'.AuxNs394 M e.symm := by
  intro β'
  obtain ⟨β, rfl⟩ := e.surjective β'
  rw [e.symm_apply_apply]
  exact ⟨(h β).1.symm, fun f hf => ⟨((h β).2 f ((h β).1 ▸ hf)).1.symm, ((h β).2 f ((h β).1 ▸ hf)).2.symm⟩⟩

theorem aux_sym_3694 : auxDef_403 := by
  intro G K hS h_step_14710 L Ω F _ _ _ _ _ _ t hB X b
  have hC := G.aux_sym_5632
  have hR := G.fld_761.mean L Ω t hB
  have aux_sym_8482 : ∀ (S : AuxNs5357 L) (M : AuxStruct121 Ω F S), AuxNs4937 b.1 M → ∀ (S' : AuxNs5357 L) (M' : AuxStruct121 Ω F S'), AuxNs4937 b.1 M' →
      ∀ e, M.AuxNs394 M' e → ∀ γ x, M'.Over x (e γ) → M.Over x γ := by
    intro S M hM S' M' hM' e he γ x hx
    by_contra hn
    obtain ⟨δ, hδ⟩ := e.surjective (S'.aux_sym_2786 (e γ))
    obtain ⟨a, a1, a2, a3, aux_sym_6438⟩ := hS L Ω F t hB X b S M hM (M.sp x) γ {δ} (fun h => hn (h ▸ M.aux_sym_9276 x))
      fun h => hn (h ▸ M.aux_sym_5876.mpr (M.aux_sym_9276 x))
    have aux_sym_7411 : a ∈ M'.AuxStruct4 (e γ) := by
      refine ⟨fun y hy => ?_, (he γ).1 ▸ a1 _, by rw [← hδ, (he δ).1]; exact a1 _⟩
      obtain ⟨ε, h1, h2⟩ := h_step_14710 L Ω F t hB X b S M hM S' M' hM' e he y
      refine (a2 ε ?_).1 y h1
      rcases M'.aux_sym_5340 hy h2 with h | h
      · exact .inr (.inr (.inr (e.injective h)))
      · exact .inr (.inl (Finset.mem_singleton.mpr (e.injective (h.trans hδ.symm))))
    have v1 := ((K.fill L Ω F t hB X b S M hM).value _ a (a2 _ (.inr (.inr (.inl rfl))))).2 x (M.aux_sym_9276 x)
    have v2 := ((K.fill L Ω F t hB X b S' M' hM').value _ a aux_sym_7411).2 x hx
    rw [((he γ).2 a (a1 _)).2, aux_sym_6438, map_one] at v2
    rw [a3, map_zero, sub_zero, AuxNs270.eq_of_valuation_nnreal_lem_24 _ v2] at v1
    exact lt_irrefl _ v1
  intro S M hM S' M' hM' e he
  have aux_sym_7136 : ∀ β x, M'.Over x (e β) ↔ M.Over x β := fun β x => ⟨aux_sym_8482 S M hM S' M' hM' e he β x, fun h =>
    aux_sym_8482 S' M' hM' S M hM e.symm (aux_lem_19257 he) (e β) x (by rwa [e.symm_apply_apply])⟩
  intro β
  have op : e (S.aux_sym_2786 β) = S'.aux_sym_2786 (e β) := by
    obtain ⟨x, hx⟩ := (K.fill L Ω F t hB X b S M hM).aux_sym_6565 β
    have h1 := (aux_sym_7136 β x).mpr hx
    rcases M'.aux_sym_5340 h1 ((aux_sym_7136 _ x).mpr (M.aux_sym_5876.mpr hx)) with h | h
    · obtain ⟨δ, hδ⟩ := e.surjective (S'.aux_sym_2786 (e β))
      rcases M.aux_sym_5340 hx ((aux_sym_7136 δ x).mp (hδ ▸ M'.aux_sym_5876.mpr h1)) with h' | h'
      · rw [h, ← hδ, h']
      · rw [← hδ, h']
    · exact h
  refine ⟨aux_sym_7136 β, op, ?_⟩
  have x1 := (K.coord L Ω F t hB X b S M hM β).2.2.1
  have aux_sym_9368 := (K.coord L Ω F t hB X b S' M' hM' (e β)).2.2.1
  rw [(he β).1] at aux_sym_9368
  unfold AuxStruct121.aux_sym_272
  rw [← op, (he (S.aux_sym_2786 β)).1]
  by_cases hβ : β ∈ S.aux_decl_114
  swap
  · rw [S.aux_iff_lem_272.mp hβ, x1, aux_sym_9368]
  have hβ' : e β ∈ S'.aux_decl_114 := S'.aux_iff_lem_1779.mpr fun h => S.aux_iff_lem_1779.mp hβ (e.injective (op.trans h))
  have nz : ∀ {a}, M.v β.1 a = 1 → a ≠ 0 := fun h e => by simp [e] at h
  have hV := hM.toAuxStruct159
  have u1 : M.v β.1 (M'.par (e β) / M.par β) = 1 := by rw [map_div₀, x1, aux_sym_9368, div_one]
  have aux_sym_8753 := (hV.aux_iff_lem_2068 u1.le).mp u1
  have aux_sym_10939 : β.2.aux_sym_61 (M.red β.1 (M'.par (e β) / M.par β)) = 0 := by
    rw [hV.aux_eq_lem_15086 aux_sym_9368.le x1, β.2.aux_eq_lem_10546 hC.aux_sym_7194 ((hV.aux_iff_lem_2068 aux_sym_9368.le).mp aux_sym_9368) ((hV.aux_iff_lem_2068 x1.le).mp x1),
      ← ((he β).2 _ aux_sym_9368.le).1, (hM'.par _).2.1, (hM.par β).2.1, sub_self]
  have aux_sym_7933 := (β.2.aux_iff_lem_31 hC aux_sym_8753 (.inr aux_sym_10939.ge)).mpr aux_sym_10939
  have l1 := β.2.alg_hom_lem_99 hC (a := M.red β.1 (M'.par (e β) / M.par β)) (.inr aux_sym_10939.ge)
  generalize β.2.val (M.red β.1 (M'.par (e β) / M.par β)) = l at aux_sym_7933 l1
  have lb := b.aux_eq_lem_84 (inv_ne_zero aux_sym_7933)
  have one := K.unit L Ω F t hB X b S M hM β (algebraMap L Ω l⁻¹ • (M'.par (e β) / M.par β)) (fun x hx => by
    rw [Algebra.smul_def, x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 ((map_ne_zero _).mpr (inv_ne_zero aux_sym_7933)),
      x.aux_eq_lem_10546 hC.aux_sym_7194 (nz aux_sym_9368) (nz x1), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx,
      (K.clear L Ω F t hB X b S' M' hM' _).2.1 hβ' x ((aux_sym_7136 β x).mpr hx), sub_self])
    (by rw [hV.aux_eq_lem_1998, lb, u1, one_mul]) (by
      have := β.2.aux_sym_1014 hC.aux_sym_7194 (β.2.aux_sym_1816 hC.fld_124 l⁻¹) l1
      rwa [zero_add, mul_sub, ← map_mul, inv_mul_cancel₀ aux_sym_7933, map_one, ← hV.alg_hom_eq_lem_362 lb.le u1.le] at this)
  have w := one.aux_eq_lem_3950
  rw [hV.aux_eq_lem_1998, lb, one_mul, map_div₀, div_eq_one_iff_eq ((map_ne_zero _).mpr (nz x1))] at w
  rw [w]

end aux_sym_5167.AuxNs6291.AuxNs2339
