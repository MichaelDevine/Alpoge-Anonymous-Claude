module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

private lemma artin_galois_eq_lem_1584 {K : Type} [Field K] [CharZero K] (G : Set K) :
    IntermediateField.adjoin ℚ (Subtype.val ⁻¹' G : Set (IntermediateField.adjoin ℚ G)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : (x : K) ∈ (IntermediateField.adjoin ℚ
      (Subtype.val ⁻¹' G : Set (IntermediateField.adjoin ℚ G))).map (IntermediateField.adjoin ℚ G).val := by
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val, Set.image_preimage_eq_of_subset]
    · exact x.2
    · intro g hg
      exact ⟨⟨g, IntermediateField.subset_adjoin ℚ G hg⟩, rfl⟩
  rw [← SetLike.mem_coe, IntermediateField.coe_map] at hx
  obtain ⟨z, hz, hzx⟩ := hx
  have h_step_hyp_60976 : z = x := Subtype.ext hzx
  exact h_step_hyp_60976 ▸ hz

theorem polynomial_rings_eq_lem_1882 : PolynomialRingsStruct110 := by
  intro K _ _ κ s T τ _ y hT
  classical
  set A := Algebra.adjoin κ (Set.range T) with hA
  have halg : Algebra.IsAlgebraic A K := hT.isAlgebraic
  choose p hp0 hpy using fun i => Algebra.IsAlgebraic.isAlgebraic (R := A) (y i)
  have hq : ∀ a : A, ∃ q : MvPolynomial (Fin s) κ, MvPolynomial.aeval T q = a := fun a => by
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := κ) T).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact a.2
    exact ha
  choose q hq using hq
  let S₀ : Set K := ⋃ i, ⋃ n ∈ (p i).support, Subtype.val '' ((q ((p i).coeff n)).coeffs : Set κ)
  have h_eq_hyp_2056 : S₀.Finite := Set.finite_iUnion fun i =>
    (p i).support.finite_toSet.biUnion fun n _ => (q _).coeffs.finite_toSet.image _
  have h_subset_hyp_108 : S₀ ⊆ κ := by
    intro x hx
    simp only [S₀, Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨i, n, _, a, _, rfl⟩ := hx
    exact a.2
  let G : Set K := S₀ ∪ Set.range T ∪ Set.range y
  have h_ne_hyp_262 : G.Finite := (h_eq_hyp_2056.union (Set.finite_range T)).union (Set.finite_range y)
  let E := IntermediateField.adjoin ℚ G
  have hG : ∀ g ∈ G, g ∈ E := fun g hg => IntermediateField.subset_adjoin ℚ G hg
  let j : E →+* K := algebraMap E K
  have hj : Function.Injective j := j.injective
  let inf_place_fld_8 : IntermediateField ℚ E := IntermediateField.adjoin ℚ (Subtype.val ⁻¹' S₀)
  let T₀ : Fin s → E := fun k => ⟨T k, hG _ (Or.inl (Or.inr ⟨k, rfl⟩))⟩
  let y₀ : τ → E := fun i => ⟨y i, hG _ (Or.inr ⟨i, rfl⟩)⟩
  have h_le_hyp_8596 : inf_place_fld_8 ≤ κ.comap E.val := IntermediateField.adjoin_le_iff.mpr fun z hz => h_subset_hyp_108 hz
  have h_mem_hyp_324 : ∀ x ∈ inf_place_fld_8, j x ∈ κ := fun x hx => h_le_hyp_8596 hx
  let φ : inf_place_fld_8 →+* κ := (j.comp (algebraMap inf_place_fld_8 E)).codRestrict κ fun x => h_mem_hyp_324 _ x.2
  have hφ : (algebraMap κ K).comp φ = j.comp (algebraMap inf_place_fld_8 E) := RingHom.ext fun _ => rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ r : MvPolynomial (Fin s) inf_place_fld_8,
      j (MvPolynomial.aeval T₀ r) = MvPolynomial.aeval T (MvPolynomial.map φ r) := fun r => by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hφ,
      MvPolynomial.eval₂_comp_left]
    rfl
  have htop := artin_galois_eq_lem_1584 G
  refine ⟨E, inferInstance, inferInstance, j, inf_place_fld_8, T₀, y₀,
    IntermediateField.fg_def.mpr ⟨_, h_eq_hyp_2056.preimage Subtype.val_injective.injOn, rfl⟩, ?_, ?_, rfl, rfl, h_mem_hyp_324⟩
  · refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' G, h_ne_hyp_262.preimage Subtype.val_injective.injOn, ?_⟩
    rw [eq_top_iff]
    intro x _
    have hle : IntermediateField.adjoin ℚ (Subtype.val ⁻¹' G : Set E) ≤
        (IntermediateField.adjoin inf_place_fld_8 (Subtype.val ⁻¹' G : Set E)).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr fun z hz => IntermediateField.subset_adjoin inf_place_fld_8 _ hz
    exact hle (htop ▸ IntermediateField.mem_top)
  · rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
    refine ⟨AlgebraicIndependent.of_ringHom_of_comp_eq φ j (by exact hT.1) φ.injective hφ, ?_⟩
    set B := Algebra.adjoin inf_place_fld_8 (Set.range T₀) with hB
    have hBA : ∀ b : B, j b ∈ A := fun b => by
      have hb : (b : E) ∈ (MvPolynomial.aeval (R := inf_place_fld_8) T₀).range := by
        rw [← Algebra.adjoin_range_eq_range_aeval]
        exact b.2
      obtain ⟨r, hr⟩ := hb
      rw [← hr]
      change j (MvPolynomial.aeval T₀ r) ∈ A
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hA, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    let ψ : B →+* A := (j.comp (algebraMap B E)).codRestrict A hBA
    have hψ : (algebraMap A K).comp ψ = j.comp (algebraMap B E) := RingHom.ext fun _ => rfl
    have h_step_hyp_47550 : ∀ i, IsAlgebraic B (y₀ i) := fun i => by
      have hlift : p i ∈ Polynomial.lifts ψ := by
        rw [Polynomial.lifts_iff_coeff_lifts]
        intro n
        by_cases hn : n ∈ (p i).support
        · have hsub : ((q ((p i).coeff n)).coeffs : Set κ) ⊆ Set.range φ := by
            intro a ha
            have haS : (a : K) ∈ S₀ :=
              Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion₂.mpr ⟨n, hn, a, ha, rfl⟩⟩
            have hmem : (⟨a, hG _ (Or.inl (Or.inl haS))⟩ : E) ∈ inf_place_fld_8 :=
              IntermediateField.subset_adjoin ℚ _ haS
            exact ⟨⟨_, hmem⟩, Subtype.ext rfl⟩
          obtain ⟨r, hr⟩ := MvPolynomial.mem_range_map_iff_coeffs_subset.mpr hsub
          have h_step_hyp_18696 : MvPolynomial.aeval T₀ r ∈ B := by
            rw [hB, Algebra.adjoin_range_eq_range_aeval]
            exact ⟨r, rfl⟩
          refine ⟨⟨_, h_step_hyp_18696⟩, Subtype.ext ?_⟩
          change j (MvPolynomial.aeval T₀ r) = _
          rw [matrix_linear_eq_of_mvpoly_poly_lem_12, hr, hq]
        · rw [Polynomial.notMem_support_iff.mp hn]
          exact ⟨0, map_zero ψ⟩
      obtain ⟨p₀, hp₀⟩ := Polynomial.mem_lifts _ |>.mp hlift
      refine ⟨p₀, fun h => hp0 i (by rw [← hp₀, h, Polynomial.map_zero]), hj ?_⟩
      rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, ← hψ, ← Polynomial.eval₂_map, hp₀]
      exact hpy i
    have hint : ∀ n : ℤ, IsAlgebraic B (n : E) := fun n => by
      simpa using isAlgebraic_algebraMap (R := B) (A := E) (n : B)
    let D : IntermediateField ℚ E :=
      { carrier := {x | IsAlgebraic B x}
        mul_mem' := fun ha hb => IsAlgebraic.mul ha hb
        one_mem' := isAlgebraic_one
        add_mem' := fun ha hb => IsAlgebraic.add ha hb
        zero_mem' := isAlgebraic_zero
        algebraMap_mem' := fun r => by
          rw [eq_ratCast (algebraMap ℚ E) r, Rat.cast_def, div_eq_mul_inv]
          exact (hint _).mul (IsAlgebraic.inv_iff.mpr (by simpa using hint r.den))
        inv_mem' := fun x hx => IsAlgebraic.inv_iff.mpr hx }
    have hle : IntermediateField.adjoin ℚ (Subtype.val ⁻¹' G : Set E) ≤ D := by
      rw [IntermediateField.adjoin_le_iff]
      intro g hg
      rcases hg with (h | ⟨k, hk⟩) | ⟨i, hi⟩
      · have hmem : g ∈ inf_place_fld_8 := IntermediateField.subset_adjoin ℚ _ h
        exact isAlgebraic_algebraMap (R := B) (A := E) (algebraMap inf_place_fld_8 B ⟨g, hmem⟩)
      · have hg : g = T₀ k := Subtype.ext hk.symm
        rw [hg]
        exact isAlgebraic_algebraMap (R := B) (A := E) ⟨T₀ k, Algebra.subset_adjoin ⟨k, rfl⟩⟩
      · have hg : g = y₀ i := Subtype.ext hi.symm
        rw [hg]
        exact h_step_hyp_47550 i
    exact ⟨fun x => hle (htop ▸ IntermediateField.mem_top)⟩

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
