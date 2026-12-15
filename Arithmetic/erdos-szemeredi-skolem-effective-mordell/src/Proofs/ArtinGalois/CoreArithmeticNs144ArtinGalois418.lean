module
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144
open Polynomial IntermediateField

theorem artin_galois_prop_lem_418 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) :
    IsValLePred10 O strict D 0 := by
  constructor
  · simp
  · intro _ h
    simp at h

theorem deriv_eq_lem_464 {M : Type} [Field M] (x : M) (R : Multiset M) :
    (derivative ((X - C x) * (R.map fun y => X - C y).prod)).eval x = (R.map fun y => x - y).prod := by
  simp [derivative_mul, eval_multiset_prod, Multiset.map_map]

theorem artin_galois_prop_of_coeff_val_lem (simple : MatrixLinearNs602) (IsMatrixLePred24 : CoeffValStruct) {M : Type} [Field M] [CharZero M]
    (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M) (x : M) (R : Multiset M) (hx : x ≠ 0)
    (hR : x ∉ R) (core_arithmetic_eq_lem_15176 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y))
    (hc : ∀ i j, IsValLePred10 O strict D (((X - C x) * (R.map fun y => X - C y).prod).coeff i /
      ((X - C x) * (R.map fun y => X - C y).prod).coeff j)) : IsValLePred10 O strict D x := by
  have coeff_ne_zero_of_val_lem : (R.map fun y => x - y).prod ≠ 0 := by
    refine Multiset.prod_ne_zero fun h => ?_
    obtain ⟨y, hy, hxy⟩ := Multiset.mem_map.1 h
    refine hR ?_
    rw [sub_eq_zero.1 hxy]
    exact hy
  refine simple M O strict D _ x (by simp) ?_ (fun j => ?_) hc
  · rw [deriv_eq_lem_464]
    exact mul_ne_zero hx coeff_ne_zero_of_val_lem
  · rw [deriv_eq_lem_464]
    exact IsMatrixLePred24 M O x R core_arithmetic_eq_lem_15176 j

theorem artin_galois_prop_of_val_lem_42 {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (x a : M) (hx : x ≠ 0) (hlt : O.valuation (x - a) < O.valuation x) (hxa : IsValLePred10 O strict D (x - a))
    (ha : IsValLePred10 O strict D a) : IsValLePred10 O strict D x := by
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

theorem coeff_prop_of_supp_lem {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) (strict : Prop) (D : Derivation ℚ M M)
    (P : M[X]) (i j : ℕ) (h : i ∈ P.support → j ∈ P.support → IsValLePred10 O strict D (P.coeff i / P.coeff j)) :
    IsValLePred10 O strict D (P.coeff i / P.coeff j) := by
  by_cases hi : P.coeff i = 0
  · rw [hi, zero_div]
    exact artin_galois_prop_lem_418 O strict D
  by_cases hj : P.coeff j = 0
  · rw [hj, div_zero]
    exact artin_galois_prop_lem_418 O strict D
  exact h (mem_support_iff.2 hi) (mem_support_iff.2 hj)

theorem artin_galois_eq_lem_830 {M : Type} [Field M] (x a : M) (R : Multiset M) :
    ((X - C x) * (R.map fun y => X - C y).prod).comp (X + C a) =
      (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod := by
  have h : ∀ b : M, (X - C b).comp (X + C a) = X - C (b - a) := fun b => by
    simp only [sub_comp, X_comp, C_comp, C_sub]
    ring
  rw [mul_comp, multiset_prod_comp, Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, h]

theorem nat_deg_abs_exists_lem_4 : IsArtinGaloisEqPred1964 := by
  intro simple IsMatrixLePred24 sum_ne_zero_of_abs_lem M _ _ _ O hO K₀ x hx
  classical
  suffices H : ∀ N : ℕ, ∀ x : M, IsIntegral K₀ x → (minpoly K₀ x).natDegree = N →
      ∃ h_step_hyp_29174 : Finset M, (∀ g ∈ h_step_hyp_29174, g ∈ K₀) ∧ ∀ strict D, (∀ g ∈ h_step_hyp_29174, IsValLePred10 O strict D g) →
        IsValLePred10 O strict D x from H _ x hx.isIntegral rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hxi hN
  by_cases hx0 : x = 0
  · exact ⟨∅, by simp, fun strict D _ => hx0 ▸ artin_galois_prop_lem_418 O strict D⟩
  set F := (minpoly K₀ x).map (algebraMap K₀ M) with hF
  have h_step_hyp_18768 : F.Monic := (minpoly.monic hxi).map _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : x ∈ F.roots :=
    (mem_roots h_step_hyp_18768.ne_zero).2 (by rw [IsRoot, hF, eval_map_algebraMap, minpoly.aeval])
  obtain ⟨R, h_step_hyp_53930⟩ : ∃ R, F.roots = x ::ₘ R := ⟨_, (Multiset.cons_erase witt_subspace_prop_of_mvpoly_poly_lem_138).symm⟩
  have hxR : x ∉ R := by
    have h := nodup_roots ((minpoly.irreducible hxi).separable.map (f := algebraMap K₀ M))
    rw [← hF, h_step_hyp_53930] at h
    exact (Multiset.nodup_cons.1 h).1
  have h_step_hyp_46990 : F = (X - C x) * (R.map fun y => X - C y).prod := by
    have h := (IsAlgClosed.splits F).eq_prod_roots_of_monic h_step_hyp_18768
    rwa [h_step_hyp_53930, Multiset.map_cons, Multiset.prod_cons] at h
  by_cases h_norm_le_hyp_172 : ∀ y ∈ R, O.valuation x ≤ O.valuation (x - y)
  · refine ⟨(F.support ×ˢ F.support).image fun mvpolyPolyAbsDef_78 => F.coeff mvpolyPolyAbsDef_78.1 / F.coeff mvpolyPolyAbsDef_78.2, ?_, ?_⟩
    · intro g hg
      obtain ⟨mvpolyPolyAbsDef_78, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hF, coeff_map, coeff_map]
      exact K₀.div_mem (Subtype.prop _) (Subtype.prop _)
    · intro strict D hD
      refine artin_galois_prop_of_coeff_val_lem simple IsMatrixLePred24 O strict D x R hx0 hxR h_norm_le_hyp_172 fun i j => ?_
      rw [← h_step_hyp_46990]
      exact coeff_prop_of_supp_lem O strict D F i j fun hi hj =>
        hD _ (Finset.mem_image.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, rfl⟩)
  simp only [not_forall, not_le] at h_norm_le_hyp_172
  obtain ⟨y₁, h_step_hyp_37346, hy₁⟩ := h_norm_le_hyp_172
  obtain ⟨y₀, h_step_hyp_54144, artin_galois_exists_of_submodule_matrix_lem⟩ := R.toFinset.exists_min_image (fun y => O.valuation (x - y))
    ⟨y₁, Multiset.mem_toFinset.2 h_step_hyp_37346⟩
  rw [Multiset.mem_toFinset] at h_step_hyp_54144
  have h_eventually_hyp_196 : ∀ y ∈ R, O.valuation (x - y₀) ≤ O.valuation (x - y) :=
    fun y hy => artin_galois_exists_of_submodule_matrix_lem y (Multiset.mem_toFinset.2 hy)
  have h_ne_hyp_78 : y₀ ≠ x := fun h => hxR (h ▸ h_step_hyp_54144)
  have hlt : O.valuation (x - y₀) < O.valuation x := (h_eventually_hyp_196 y₁ h_step_hyp_37346).trans_lt hy₁
  obtain ⟨a, ha, hva⟩ := sum_ne_zero_of_abs_lem M O hO x y₀ R h_step_hyp_54144 h_ne_hyp_78 h_eventually_hyp_196
  rw [← h_step_hyp_46990, hF, derivative_map, eval_map_algebraMap] at ha
  have hf1 : (minpoly K₀ x).natDegree ≠ 0 := (minpoly.natDegree_pos hxi).ne'
  have core_arithmetic_exists_lem_828 : derivative (minpoly K₀ x) ≠ 0 := derivative_ne_zero.2 hf1
  have hai : IsIntegral K₀ a := isAlgebraic_iff_isIntegral.1 ⟨_, core_arithmetic_exists_lem_828, ha⟩
  have h_nat_deg_lt_hyp_20 : (minpoly K₀ a).natDegree < N := by
    rw [← hN]
    exact (natDegree_le_of_dvd (minpoly.dvd K₀ a ha) core_arithmetic_exists_lem_828).trans_lt (natDegree_derivative_lt hf1)
  obtain ⟨h_step_hyp_59624, h_step_hyp_26988, h_step_hyp_58148⟩ := ih _ h_nat_deg_lt_hyp_20 a hai rfl
  have : FiniteDimensional K₀ (adjoin K₀ {a}) := adjoin.finiteDimensional hai
  have : Module.Free K₀ (adjoin K₀ {a}) := Module.Free.of_divisionRing _ _
  have hL : ∀ c ∈ adjoin K₀ {a}, ∃ Ξ : Finset M, (∀ g ∈ Ξ, g ∈ K₀) ∧
      ∀ strict D, (∀ g ∈ Ξ, IsValLePred10 O strict D g) → IsValLePred10 O strict D c := by
    intro c hc
    refine ih _ ?_ c ((isIntegral_iff (x := (⟨c, hc⟩ : adjoin K₀ {a}))).1 (IsIntegral.of_finite K₀ _)) rfl
    calc (minpoly K₀ c).natDegree = (minpoly K₀ (⟨c, hc⟩ : adjoin K₀ {a})).natDegree := by rw [minpoly_eq]
      _ ≤ Module.finrank K₀ (adjoin K₀ {a}) := minpoly.natDegree_le _
      _ < N := (adjoin.finrank hai).trans_lt h_nat_deg_lt_hyp_20
  choose! h_step_hyp_6744 h_step_hyp_53796 h_step_hyp_30084 using hL
  set G := (X - C (x - a)) * ((R.map fun y => y - a).map fun y => X - C y).prod with hG
  have h_eq_hyp_9156 : ∀ i, G.coeff i ∈ adjoin K₀ {a} := by
    intro i
    have e : G = (((minpoly K₀ x).map (algebraMap K₀ (adjoin K₀ {a}))).comp
        (X + C (⟨a, mem_adjoin_simple_self K₀ a⟩ : adjoin K₀ {a}))).map (algebraMap (adjoin K₀ {a}) M) := by
      rw [hG, ← artin_galois_eq_lem_830, ← h_step_hyp_46990, hF, map_comp, Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      simp
    rw [e, coeff_map]
    exact Subtype.prop _
  have h_step_hyp_47066 : x - a ≠ 0 := by
    intro h
    rw [h, map_zero] at hva
    exact sub_ne_zero.2 h_ne_hyp_78.symm ((Valuation.zero_iff _).1 hva.symm)
  refine ⟨h_step_hyp_59624 ∪ (G.support ×ˢ G.support).biUnion fun mvpolyPolyAbsDef_78 => h_step_hyp_6744 (G.coeff mvpolyPolyAbsDef_78.1 / G.coeff mvpolyPolyAbsDef_78.2), ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · exact h_step_hyp_26988 g hg
    · obtain ⟨mvpolyPolyAbsDef_78, -, hg⟩ := Finset.mem_biUnion.1 hg
      exact h_step_hyp_53796 _ ((adjoin K₀ {a}).div_mem (h_eq_hyp_9156 _) (h_eq_hyp_9156 _)) g hg
  intro strict D hD
  have h_step_hyp_37902 := h_step_hyp_58148 strict D fun g hg => hD g (Finset.mem_union_left _ hg)
  refine artin_galois_prop_of_val_lem_42 O strict D x a hx0 (hva.trans_lt hlt) ?_ h_step_hyp_37902
  refine artin_galois_prop_of_coeff_val_lem simple IsMatrixLePred24 O strict D (x - a) (R.map fun y => y - a) h_step_hyp_47066 ?_ ?_ fun i j => ?_
  · intro h
    obtain ⟨y, hy, hya⟩ := Multiset.mem_map.1 h
    exact hxR (by rwa [sub_left_inj.1 hya] at hy)
  · intro y' hy'
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hy'
    rw [sub_sub_sub_cancel_right, hva]
    exact h_eventually_hyp_196 y hy
  · exact coeff_prop_of_supp_lem O strict D G i j fun hi hj =>
      h_step_hyp_30084 _ ((adjoin K₀ {a}).div_mem (h_eq_hyp_9156 i) (h_eq_hyp_9156 j)) strict D fun g hg =>
        hD g (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, hg⟩))

end Arithmetic2.V.CoreArithmeticNs144
