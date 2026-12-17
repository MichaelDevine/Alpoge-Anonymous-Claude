module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289
open Polynomial IntermediateField

theorem of_derivation_lem_35 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    auxDef_5298 O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem eval_prod_eq_of_multiset_lem {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem of_derivation_coeff_lem (simple : AuxNs1551) (aux_sym_6434 : coeffMultisetProdDef) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (aux_sym_6589 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, auxDef_5298 O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : auxDef_5298 O strict D x := by
  have aux_sym_8036 : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [eval_prod_eq_of_multiset_lem]
    exact mul_ne_zero hx aux_sym_8036
  · rw [eval_prod_eq_of_multiset_lem]
    exact aux_sym_6434 M O x R aux_sym_6589 j

theorem of_derivation_lem_285 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : auxDef_5298 O strict D (x - a))
    (ha : auxDef_5298 O strict D a) : auxDef_5298 O strict D x := by
  have hva : O.valuation a = O.valuation x := by
    simpa using O.valuation.map_sub_eq_of_lt_left hlt
  by_cases h0 : x - a = 0
  · rwa [sub_eq_zero.1 h0]
  have hvx : O.valuation x ≠ 0 := O.valuation.ne_zero_iff.2 hx
  have ha0 : a ≠ 0 := fun h => hvx (by rw [← hva, h, map_zero])
  have e : D x / x = D (x - a) / (x - a) * ((x - a) / x) + D a / a * (a / x) := by
    rw [map_sub]
    field_simp
    ring
  have h1 : O.valuation (D (x - a) / (x - a) * ((x - a) / x)) < 1 := by
    rw [map_mul]
    refine lt_of_le_of_lt (mul_le_mul_left hxa.1 _) ?_
    rw [one_mul, map_div₀, div_lt_one₀ (zero_lt_iff.2 hvx)]
    exact hlt
  have h2 : O.valuation (D a / a * (a / x)) = O.valuation (D a / a) := by
    rw [map_mul, map_div₀ _ a x, hva, div_self hvx, mul_one]
  refine ⟨?_, fun hs h => ?_⟩
  · rw [e]
    exact O.valuation.map_add_le h1.le (h2.trans_le ha.1)
  · rw [e]
    exact O.valuation.map_add_lt h1 (h2.trans_lt (ha.2 hs (hva.trans h)))

theorem coeff_of_derivation_poly_lem {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → auxDef_5298 O strict D (P.coeff i / P.coeff j)) :
    auxDef_5298 O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact of_derivation_lem_35 O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact of_derivation_lem_35 O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem prod_of_multiset_lem {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem aux_lem_29315 : auxDef_12408 := by
  intro simple aux_sym_6434 aux_sym_3679 M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ h_step_25781 : Finset M, (∀ g ∈ h_step_25781, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_25781, auxDef_5298 O strict D g) →
        auxDef_5298 O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ of_derivation_lem_35 O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have h_step_16576 : F.Monic := (minpoly.monic hxi).map _
  have aux_sym_5102 : x ∈ F.roots :=
    (mem_roots h_step_16576.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_step_47733⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase aux_sym_5102).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, h_step_47733] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_step_41516 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_step_16576
    rwa [h_step_47733, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_step_54295 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun aux_sym_9412 => F.coeff aux_sym_9412.1 / F.coeff aux_sym_9412.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨aux_sym_9412, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine of_derivation_coeff_lem simple aux_sym_6434 O strict D x R hx0 hxR h_step_54295 fun i j => ?_
      rw [← h_step_41516]
      exact coeff_of_derivation_poly_lem O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at h_step_54295
  obtain ⟨y₁, h_step_32971, hy₁⟩ := h_step_54295
  obtain ⟨y₀, h_step_47928, aux_sym_2099⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_step_32971⟩
  rw [Multiset.mem_toFinset] at h_step_47928
  have h_step_48220 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => aux_sym_2099 y (Multiset.mem_toFinset.2 hy)
  have h_step_10072 : y₀ ≠ x := fun h => hxR (h ▸ h_step_47928)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_step_48220 y₁ h_step_32971).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := aux_sym_3679 M O hO x y₀ R h_step_47928 h_step_10072 h_step_48220
  rw [← h_step_41516, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have aux_sym_6653 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, aux_sym_6653, ha⟩
  have h_step_28569 : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) aux_sym_6653).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨h_step_52768, h_step_23870, h_step_51456⟩ := ih _ h_step_28569 a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, auxDef_5298 O strict D g) → auxDef_5298 O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt h_step_28569
  choose! h_step_5891 h_step_47615 h_step_26565 using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have h_step_52494 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← prod_of_multiset_lem, ← h_step_41516, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have h_step_41586 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_step_10072.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨h_step_52768 ∪ (G.support ×ˢ G.support).biUnion fun aux_sym_9412 => h_step_5891 (G.coeff aux_sym_9412.1 / G.coeff aux_sym_9412.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact h_step_23870 g hg
    · obtain ⟨aux_sym_9412, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact h_step_47615 _ ((adjoin K₀ {a}).div_mem (h_step_52494 _) (h_step_52494 _)) g hg
  intro strict D hD
  have h_step_33480 := h_step_51456 strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine of_derivation_lem_285 O strict D x a hx0 (hva.trans_lt hlt) ?_ h_step_33480
  refine of_derivation_coeff_lem simple aux_sym_6434 O strict D (x - a) (R.map fun y => y - a) h_step_41586 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_step_48220 y hy
  · exact coeff_of_derivation_poly_lem O strict D G i j fun hi hj =>
      h_step_26565 _ ((adjoin K₀ {a}).div_mem (h_step_52494 i) (h_step_52494 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end aux_sym_5167.V.AuxNs289
