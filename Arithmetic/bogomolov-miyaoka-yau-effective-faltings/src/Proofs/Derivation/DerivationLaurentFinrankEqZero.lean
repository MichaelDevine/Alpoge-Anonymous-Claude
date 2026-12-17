import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

section Helpers

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem aux_eq_zero_lem_1560 (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  have h_step_10179 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ :=
    Set.eq_univ_of_forall fun n => ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  have hnot : ¬ BddAbove (Set.univ : Set ℕ) := not_bddAbove_univ
  unfold aux_sym_9762.aux_sym_61 aux_sym_9762.localRingDef_6
  rw [h_step_10179, Nat.sSup_of_not_bddAbove hnot]
  simp

private theorem coeff_eq_lem_23 (P : aux_sym_9762 k F) (z f : F) (i : ℤ) :
    (P.aux_decl_412 z f).coeff i = P.aux_decl_4 z i f := by
  have h : (Function.support fun i => P.aux_decl_4 z i f).IsPWO := by
    refine (BddBelow.isWF ⟨P.aux_sym_61 f, ?_⟩).isPWO
    intro i hi
    by_contra hlt
    exact hi (by simp [aux_sym_9762.aux_decl_4, lt_of_not_ge hlt])
  simp [aux_sym_9762.aux_decl_412, h]

private theorem eq_of_laurent_alg_hom_lem_11 [AuxNs699 k F] (hmul : auxDef_6758) (hconst : algHomDef_173) (P : aux_sym_9762 k F)
    (z : F) (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.aux_decl_412 z f) {f : F} (hf : f ≠ 0) :
    (φ f).order = P.aux_sym_61 f := by
  have low : ∀ g : F, g ≠ 0 → P.aux_sym_61 g ≤ (φ g).order := by
    intro g hg
    have aux_sym_8036 : φ g ≠ 0 := (map_ne_zero φ).mpr hg
    by_contra hlt
    push Not at hlt
    have hc : (φ g).coeff (φ g).order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.mp aux_sym_8036
    have h_step_36023 : ∀ i, (φ g).coeff i = P.aux_decl_4 z i g := fun i => by rw [hφ g, coeff_eq_lem_23]
    rw [h_step_36023] at hc
    exact hc (by simp [aux_sym_9762.aux_decl_4, hlt])
  have hsum : P.aux_sym_61 f + P.aux_sym_61 f⁻¹ = 0 := by
    rw [← hmul k F P f f⁻¹ hf (inv_ne_zero hf), mul_inv_cancel₀ hf, ← map_one (algebraMap k F)]
    exact hconst k F P 1 one_ne_zero
  have horder : (φ f).order + (φ f⁻¹).order = 0 := by
    rw [← HahnSeries.order_mul ((map_ne_zero φ).mpr hf) ((map_ne_zero φ).mpr (inv_ne_zero hf)),
      ← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one]
  have h1 := low f hf
  have h2 := low f⁻¹ (inv_ne_zero hf)
  omega

private def derivationRingHomAlgHomDef_5 {E : Type} [Field E] [Algebra k E] (A : Derivation ℤ E E)
    (h : ∀ c : k, A (algebraMap k E c) = 0) : Derivation k E E where
  toFun := A
  map_add' := A.map_add
  map_smul' c e := by
    simp only [RingHom.id_apply, Algebra.smul_def, A.leibniz, h, Algebra.algebraMap_self,
      mul_zero, add_zero]
  map_one_eq_zero' := A.map_one_eq_zero
  leibniz' := A.leibniz

end Helpers

section Local

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E] [Algebra F E]
  [IsScalarTower k F E] [FiniteDimensional F E] [AuxNs699 k F] [AuxNs699 k E]

private theorem eq_of_alg_hom_lem_231 (hmul : auxDef_6758) (hconst : algHomDef_173) (hmem : auxDef_6227)
    (h_step_17961 : auxDef_7035) (h_step_5122 : algHomDef_252) (h_step_13550 : auxDef_10702) (aux_sym_4200 : laurentAlgHomDef_11)
    (aux_sym_2511 : derivationAlgHomFinsetDef) (h_step_44989 : Frame k F) (h_step_40558 : Frame k E)
    (hD : ∀ f : F, h_step_40558.D (algebraMap F E f) = algebraMap F E (h_step_44989.D f)) (Q : aux_sym_9762 k E) :
    h_step_40558.K Q = (Q.aux_sym_5212 F : ℤ) * h_step_44989.K (Q.aux_sym_277 F) + Q.aux_sym_5212 F - 1 := by
  have : CharZero k := AuxNs699.fld_2218 (F := F)
  obtain ⟨t, ht⟩ := h_step_17961 k F (Q.aux_sym_277 F)
  obtain ⟨w, hw⟩ := h_step_17961 k E Q
  have aux_sym_9449 : t ≠ 0 := by
    rintro rfl
    rw [aux_eq_zero_lem_1560] at ht
    exact zero_ne_one ht
  have hte : Q.aux_sym_61 (algebraMap F E t) = Q.aux_sym_5212 F := by rw [h_step_5122 k F E Q t aux_sym_9449, ht, mul_one]
  have hpos : 0 < (Q.aux_sym_5212 F : ℤ) := by
    have hsum : (Q.aux_sym_277 F).aux_sym_61 t + (Q.aux_sym_277 F).aux_sym_61 t⁻¹ = 0 := by
      rw [← hmul k F _ t t⁻¹ aux_sym_9449 (inv_ne_zero aux_sym_9449), mul_inv_cancel₀ aux_sym_9449,
        ← map_one (algebraMap k F)]
      exact hconst k F _ 1 one_ne_zero
    have hinv : Q.aux_sym_61 (algebraMap F E t⁻¹) = -(Q.aux_sym_5212 F : ℤ) := by
      rw [h_step_5122 k F E Q t⁻¹ (inv_ne_zero aux_sym_9449)]
      have h1 : (Q.aux_sym_277 F).aux_sym_61 t⁻¹ = -1 := by linarith
      rw [h1]
      ring
    have h_step_48995 : t⁻¹ ∉ (Q.aux_sym_277 F).R := by
      rw [hmem k F _ t⁻¹]
      rintro (h | h)
      · exact inv_ne_zero aux_sym_9449 h
      · linarith
    have h_step_49726 : ¬ Q.aux_decl_218 0 (algebraMap F E t⁻¹) := by
      rw [← hmem k E Q]
      exact fun h => h_step_48995 (ValuationSubring.mem_comap.mpr h)
    simp only [aux_sym_9762.aux_decl_218, not_or, not_le] at h_step_49726
    linarith [h_step_49726.2]
  obtain ⟨φ, hφ, -⟩ := aux_sym_4200 k E Q w hw
  have h_step_36023 : ∀ f i, (φ f).coeff i = Q.aux_decl_4 w i f := fun f i => by rw [hφ, coeff_eq_lem_23]
  have hb : ∀ c : k, (h_step_40558.D.restrictScalars ℤ) (algebraMap k E c) =
      algebraMap k E ((0 : Derivation ℤ k k) c) := by
    intro c
    simp
  have aux_sym_4336 : ∀ (f : E) (i : ℤ), Q.aux_decl_4 w i (h_step_40558.D f) =
      ∑ j ∈ Finset.Icc (Q.aux_sym_61 (h_step_40558.D w)) (i + 1 - Q.aux_sym_61 f),
        Q.aux_decl_4 w j (h_step_40558.D w) * ((i - j + 1 : ℤ) : k) * Q.aux_decl_4 w (i - j + 1) f := by
    intro f i
    have h := (aux_sym_2511 k E Q w (h_step_40558.D.restrictScalars ℤ) 0 hw hb).2 f i
    simpa only [Derivation.restrictScalars_apply, Derivation.zero_apply, zero_add] using h
  have h_step_10580 : h_step_40558.D w ≠ 0 := by
    intro h0
    have aux_sym_3246 : ∀ i, (φ (h_step_40558.D h_step_40558.x)).coeff i = 0 := by
      intro i
      rw [h_step_36023, aux_sym_4336, h0]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← h_step_36023, map_zero, HahnSeries.coeff_zero, zero_mul, zero_mul]
    have h1 : φ (h_step_40558.D h_step_40558.x) = 0 := HahnSeries.ext (funext aux_sym_3246)
    rw [h_step_40558.hD, map_one] at h1
    exact one_ne_zero h1
  have hlead : ∀ f : E, f ≠ 0 → Q.aux_decl_4 w (Q.aux_sym_61 f) f ≠ 0 := by
    intro f hf
    rw [← h_step_36023, ← eq_of_laurent_alg_hom_lem_11 hmul hconst Q w φ hφ hf]
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr hf)
  have h_step_28148 : algebraMap F E t ≠ 0 := (map_ne_zero _).mpr aux_sym_9449
  have aux_sym_8976 : ∀ i < Q.aux_sym_61 (h_step_40558.D w) + Q.aux_sym_5212 F - 1, Q.aux_decl_4 w i (h_step_40558.D (algebraMap F E t)) = 0 := by
    intro i hi
    rw [aux_sym_4336, hte, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hat : Q.aux_decl_4 w (Q.aux_sym_61 (h_step_40558.D w) + Q.aux_sym_5212 F - 1) (h_step_40558.D (algebraMap F E t)) ≠ 0 := by
    rw [aux_sym_4336, hte, show Q.aux_sym_61 (h_step_40558.D w) + (Q.aux_sym_5212 F : ℤ) - 1 + 1 - Q.aux_sym_5212 F = Q.aux_sym_61 (h_step_40558.D w) by ring,
      Finset.Icc_self, Finset.sum_singleton,
      show Q.aux_sym_61 (h_step_40558.D w) + (Q.aux_sym_5212 F : ℤ) - 1 - Q.aux_sym_61 (h_step_40558.D w) + 1 = Q.aux_sym_5212 F by ring]
    refine mul_ne_zero (mul_ne_zero (hlead _ h_step_10580) ?_) ?_
    · have aux_sym_8036 : Q.aux_sym_5212 F ≠ 0 := by omega
      exact_mod_cast aux_sym_8036
    · rw [← hte]
      exact hlead _ h_step_28148
  have aux_sym_4786 : h_step_40558.D (algebraMap F E t) ≠ 0 := by
    intro h0
    rw [h0, ← h_step_36023, map_zero, HahnSeries.coeff_zero] at hat
    exact hat rfl
  have h_step_35061 : Q.aux_sym_61 (h_step_40558.D (algebraMap F E t)) = Q.aux_sym_61 (h_step_40558.D w) + Q.aux_sym_5212 F - 1 := by
    rw [← eq_of_laurent_alg_hom_lem_11 hmul hconst Q w φ hφ aux_sym_4786]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rwa [h_step_36023])) ?_
    by_contra hlt
    push Not at hlt
    exact mt HahnSeries.coeff_order_eq_zero.mp ((map_ne_zero φ).mpr aux_sym_4786)
      (by rw [h_step_36023]; exact aux_sym_8976 _ hlt)
  have h_step_17201 : h_step_44989.D t ≠ 0 := fun h => aux_sym_4786 (by rw [hD, h, map_zero])
  have h_step_18357 : Q.aux_sym_61 (h_step_40558.D (algebraMap F E t)) = Q.aux_sym_5212 F * (Q.aux_sym_277 F).aux_sym_61 (h_step_44989.D t) := by
    rw [hD]
    exact h_step_5122 k F E Q _ h_step_17201
  rw [h_step_13550 k E h_step_40558 Q w hw, h_step_13550 k F h_step_44989 _ t ht]
  linear_combination h_step_35061 - h_step_18357

end Local

theorem aux_lem_13118 : auxDef_10283 := by
  intro hsum h_step_5122 h_step_10512 h_step_13550 hframe aux_sym_9549 _ h_step_34752 h_step_47215 hmul _ hconst hmem h_step_17961 _ k F E
    _ _ _ _ _ _ _ _ _ _
  have : CharZero k := AuxNs699.fld_2218 (F := F)
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨x, hx, -⟩ := AuxNs699.aux_sym_1031 (k := k) (F := F)
  have hxc : ∀ c : k, x ≠ algebraMap k F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, h_step_14152⟩ := hframe k F x hxc
  have : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.of_finite F E
  obtain ⟨A, hA, -⟩ := aux_sym_9549 F E (D.restrictScalars ℤ)
  have h_step_5159 : ∀ c : k, A (algebraMap k E c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply k F E, hA]
    simp
  let h_step_44989 : Frame k F := ⟨x, D, h_step_14152⟩
  let h_step_40558 : Frame k E := ⟨algebraMap F E x, derivationRingHomAlgHomDef_5 A h_step_5159, by
    change A (algebraMap F E x) = 1
    rw [hA, Derivation.restrictScalars_apply, h_step_14152, map_one]⟩
  have hD : ∀ f : F, h_step_40558.D (algebraMap F E f) = algebraMap F E (h_step_44989.D f) := fun f => hA f
  have hloc : ∀ Q : aux_sym_9762 k E, h_step_40558.K Q = (Q.aux_sym_5212 F : ℤ) * h_step_44989.K (Q.aux_sym_277 F) + Q.aux_sym_5212 F - 1 :=
    eq_of_alg_hom_lem_231 hmul hconst hmem h_step_17961 h_step_5122 h_step_13550 h_step_47215 h_step_34752 h_step_44989 h_step_40558 hD
  choose T hT h_step_31346 using fun P : aux_sym_9762 k F => hsum k F E P
  have hU : ∀ Q : aux_sym_9762 k E, Q ∉ h_step_44989.K.support.biUnion T → h_step_44989.K (Q.aux_sym_277 F) = 0 := by
    intro Q hQ
    by_contra h
    exact hQ (Finset.mem_biUnion.mpr ⟨_, Finsupp.mem_support_iff.mpr h, (hT _ Q).mp rfl⟩)
  refine ⟨h_step_40558.K.support ∪ h_step_44989.K.support.biUnion T, fun Q hQ => ?_, ?_⟩
  · rw [Finset.mem_union, not_or, Finsupp.notMem_support_iff] at hQ
    have h := hloc Q
    rw [hQ.1, hU Q hQ.2] at h
    omega
  · have h_step_30953 : h_step_40558.K.aux_sym_377 = ∑ Q ∈ h_step_40558.K.support ∪ h_step_44989.K.support.biUnion T, h_step_40558.K Q :=
      Finsupp.sum_of_support_subset _ Finset.subset_union_left _ (fun _ _ => rfl)
    have h_step_51916 : h_step_44989.K.aux_sym_377 = ∑ P ∈ h_step_44989.K.support, h_step_44989.K P := rfl
    rw [Finset.sum_congr rfl (fun Q _ => hloc Q)] at h_step_30953
    simp only [add_sub_assoc] at h_step_30953
    rw [Finset.sum_add_distrib] at h_step_30953
    have hdisj : Set.PairwiseDisjoint (h_step_44989.K.support : Set (aux_sym_9762 k F)) T := by
      intro P _ P' _ aux_sym_8036
      exact Finset.disjoint_left.mpr fun Q h1 h2 =>
        aux_sym_8036 (((hT P Q).mpr h1).symm.trans ((hT P' Q).mpr h2))
    have h_step_7688 : ∑ Q ∈ h_step_40558.K.support ∪ h_step_44989.K.support.biUnion T,
        (Q.aux_sym_5212 F : ℤ) * h_step_44989.K (Q.aux_sym_277 F) = Module.finrank F E * h_step_44989.K.aux_sym_377 := by
      rw [← Finset.sum_subset Finset.subset_union_right
        (fun Q _ hQ => by rw [hU Q hQ, mul_zero]), Finset.sum_biUnion hdisj, h_step_51916, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_congr rfl (fun Q hQ => by rw [(hT P Q).mpr hQ] :
          ∀ Q ∈ T P, (Q.aux_sym_5212 F : ℤ) * h_step_44989.K (Q.aux_sym_277 F) = (Q.aux_sym_5212 F : ℤ) * h_step_44989.K P),
        ← Finset.sum_mul, ← Nat.cast_sum, h_step_31346 P]
    linear_combination -h_step_10512 k E h_step_40558 + h_step_30953 + h_step_7688 + (Module.finrank F E : ℤ) * h_step_10512 k F h_step_44989

end aux_sym_5167.AuxNs6291
