import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

namespace IntermediateFieldFinrankNs

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
private theorem sum_eq_of_finset_lem_6 (D : AuxNs84 k F) (T : Finset (aux_sym_9762 k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.aux_sym_5160 = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold AuxNs84.aux_sym_5160 Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [AuxNs699 k F] in
private theorem ne_zero_of_alg_hom_lem_8 {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem alg_hom_lt_lem_3 (hX : algHomDef_190) (hM : auxDef_6758) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : aux_sym_9762 k F) :
    ∃ P' : aux_sym_9762 k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.aux_sym_61 s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.aux_eq_lem_15486 hM (ne_zero_of_alg_hom_lem_8 ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem alg_hom_lt_lem_8 (hS : finsetDef_38) (hN : algHomDef_188) (hX : algHomDef_190)
    (hM : auxDef_6758) (hA : auxDef_4433) (hC : algHomDef_173) (P : aux_sym_9762 k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.aux_sym_61 x < 0 ∧
      ∀ P' : aux_sym_9762 k F, P' ≠ P → P'.aux_decl_218 0 x := by
  obtain ⟨t, ht, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', aux_sym_9897, hs⟩ := alg_hom_lt_lem_3 hX hM htc P
  have hs0 := ne_zero_of_alg_hom_lem_8 aux_sym_9897
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.aux_sym_61 s + 1)
    (by simpa using hP'.symm)
  have aux_sym_6822 : P'.aux_decl_218 (P'.aux_sym_61 s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.aux_decl_218 (P'.aux_sym_61 s) f := by
    have := hA k F P' (P'.aux_sym_61 s) (f - s) s (P'.aux_lem_27824 (by omega) aux_sym_6822) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.eq_zero_of_alg_hom_lem_28 hC (hc ▸ P'.aux_lem_27824 (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at aux_sym_6822
    have := P'.aux_sym_7075 hM aux_sym_6822
    rw [neg_neg, P'.aux_iff_lem_967 hs0] at this
    omega
  have hreg : ∀ Q : aux_sym_9762 k F, Q ≠ P → Q.aux_decl_218 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.aux_lem_27824 (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [AuxNs699 k F] in
private theorem intermediate_field_finrank_lem {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end IntermediateFieldFinrankNs

open IntermediateFieldFinrankNs in
theorem aux_lem_29822 : auxDef_11456 := by
  intro hR hD hS aux_sym_5944 hN hX hM hA hC h_step_7053 k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := alg_hom_lt_lem_8 hS hN hX hM hA hC P
  have hx0 := ne_zero_of_alg_hom_lem_8 hxc
  set x' := algebraMap F E x with hx'
  have h_step_26958 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have h_step_13186 := ne_zero_of_alg_hom_lem_8 h_step_26958
  have h_step_2030 : ∀ Q : aux_sym_9762 k E, Q.aux_sym_277 F = P ↔ Q.aux_sym_61 x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [h_step_7053 k F P x, P.aux_iff_lem_967 hx0]
        omega
      have h_step_11321 : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [h_step_7053 k E Q x', Q.aux_iff_lem_967 h_step_13186] at h_step_11321
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra aux_sym_8036
      have h1 := ((Q.aux_sym_277 F).aux_iff_lem_967 hx0).mp (hxr _ aux_sym_8036)
      have h2 : (0 : ℤ) ≤ (Q.aux_sym_5212 F : ℤ) * (Q.aux_sym_277 F).aux_sym_61 x := by positivity
      omega
  have hfin : {Q : aux_sym_9762 k E | Q.aux_sym_61 x' < 0}.Finite :=
    (aux_sym_5944 k E x' h_step_13186).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [h_step_2030], ?_⟩
  obtain ⟨-, h_step_51916⟩ := hD k F x hxc
  obtain ⟨-, h_step_30953⟩ := hD k E x' h_step_26958
  have h_step_38071 : (aux_decl_448 k x).aux_sym_5160 = -P.aux_sym_61 x := by
    rw [sum_eq_of_finset_lem_6 _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, aux_sym_171 aux_sym_5944 hx0]
      omega
    · rw [aux_sym_171 aux_sym_5944 hx0] at hQ
      by_contra aux_sym_8036
      have := (Q.aux_iff_lem_967 hx0).mp (hxr Q (by simpa using aux_sym_8036))
      omega
  have h_step_43532 : (aux_decl_448 k x').aux_sym_5160 = (∑ Q ∈ hfin.toFinset, (Q.aux_sym_5212 F : ℤ)) * -P.aux_sym_61 x := by
    rw [sum_eq_of_finset_lem_6 _ hfin.toFinset fun Q hQ => by
      rw [aux_sym_171 aux_sym_5944 h_step_13186] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.aux_sym_61 x' < 0 := by simpa using hQ
    have hb : Q.aux_sym_277 F = P := (h_step_2030 Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [aux_sym_171 aux_sym_5944 h_step_13186, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.aux_sym_61 x := by omega
  have h := h_step_43532
  have hfr := intermediate_field_finrank_lem (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [h_step_30953, hfr, Nat.cast_mul, ← h_step_51916, h_step_38071] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.aux_sym_5212 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end aux_sym_5167.AuxNs6291
