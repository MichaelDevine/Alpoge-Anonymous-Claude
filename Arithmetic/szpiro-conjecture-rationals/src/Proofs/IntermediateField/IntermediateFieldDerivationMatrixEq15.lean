module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289

open Filter AuxNs5957

private theorem eq_of_derivation_ring_hom_lem_23 {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a g, D' a (f g) = f (D a g))
    (u : Fin s → K) : aux_sym_7846 D' (f ∘ u) = f (aux_sym_7846 D u) := by
  unfold aux_sym_7846
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

private theorem ne_zero_of_intermediate_field_derivation_lem {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {D : Fin s → Derivation ℚ K K} {T : Fin s → K} (hD : AuxNs1177 κ D T) : aux_sym_7846 D T ≠ 0 := by
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [h] using hD.2 i i
  have h_step_47478 : (Matrix.of fun a i => D a (T i) / T i) = Matrix.diagonal fun i => (T i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, hD.2 a i, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  unfold aux_sym_7846
  rw [h_step_47478, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hT i)

private theorem alg_hom_of_intermediate_field_lem_4 {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {T : Fin s → K} (hT : IsTranscendenceBasis κ T) (u : K) :
    IsAlgebraic ((intermediateFieldDef_48 κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom)
      (algebraMap K (AlgebraicClosure K) u) := by
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ intermediateFieldDef_48 κ T := by
    intro x hx
    have hx' : x ∈ (Algebra.adjoin κ (Set.range T)).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le (t := (intermediateFieldDef_48 κ T).toSubfield.toSubring)).2 ?_ hx'
    rintro y (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (le_sup_left : κ ≤ intermediateFieldDef_48 κ T) r.2
    · exact (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ intermediateFieldDef_48 κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) u := hT.isAlgebraic.isAlgebraic u
  let e : Algebra.adjoin κ (Set.range T) →+*
      ((intermediateFieldDef_48 κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom) :=
    { toFun := fun x => ⟨algebraMap K _ x.1, x.1, hsub x.1 x.2, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  refine halg.ringHom_of_comp_eq e (algebraMap K (AlgebraicClosure K)) ?_ ?_
  · intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext ((algebraMap K (AlgebraicClosure K)).injective this)
  · ext x
    rfl

theorem aux_lem_31318 : auxDef_14158 := by
  intro lift limit aux_sym_9131 aux_sym_4310 K _ _ κ s T D hT hD U
  classical
  by_contra hcon
  let frames : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset (Fin s → K) := fun q =>
    q.1.filter fun τ => aux_sym_7846 D τ ≠ 0 ∧ ∀ a, τ a ∈ intermediateFieldDef_48 κ T
  let aux_sym_3465 : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset K := fun q =>
    q.2.2.2.filter fun c => c ∈ (⊥ : IntermediateField ℚ K)
  have key : ∀ q : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∃ σ : aux_sym_3292 K, σ.AuxNs1035 q.2.1 (aux_sym_3465 q) ∧
      ∀ τ ∈ frames q, ¬ ∀ u ∈ U, ∀ a,
        σ.size (aux_sym_7846 D (Function.update τ a u) / aux_sym_7846 D τ) ≤ σ.μ ^ q.2.2.1 ∧
        (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
          σ.size (aux_sym_7846 D (Function.update τ a u) / aux_sym_7846 D τ) < 1) := by
    intro q
    by_contra h
    refine hcon ⟨frames q, q.2.1, q.2.2.1, fun τ hτ => (Finset.mem_filter.1 hτ).2, aux_sym_3465 q,
      fun c hc => (Finset.mem_filter.1 hc).2, fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ hg => h' ⟨τ, hτ, hg⟩⟩
  choose σ h_step_34073 h_step_21078 using key
  let 𝔘 : Ultrafilter (Finset (Fin s → K) × Finset K × ℕ × Finset K) := Ultrafilter.of atTop
  have ev : ∀ q₀ : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∀ᶠ q in (𝔘 : Filter _), q₀ ≤ q := fun q₀ => Ultrafilter.of_le _ (eventually_ge_atTop q₀)
  have hA : ∀ g, ∀ᶠ q in 𝔘, g ∈ (σ q).z.A := fun g =>
    (ev (∅, {g}, 0, ∅)).mono fun q hq => (h_step_34073 q).1 g (hq.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ 𝔘 σ hA
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hle : ∀ g : K, O.valuation (f g) ≤ 1 ↔ ∃ n : ℕ, ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ n := fun g =>
    (O.valuation_le_one_iff _).trans (hO g).1
  have hunit : ∀ g : K, O.valuation (f g) = 1 → ∀ᶠ q in 𝔘, (σ q).μ = 1 → (σ q).size g = 1 := by
    intro g hg
    obtain ⟨N, hN⟩ := (hle g).1 hg.le
    have hnot : ¬ ∀ n : ℕ, ∀ᶠ q in 𝔘, (σ q).μ ^ n * (σ q).size g < 1 := fun h => by
      have := (hO g).2.2 h
      rw [hg] at this
      exact lt_irrefl _ this
    obtain ⟨n, hn⟩ := not_forall.1 hnot
    filter_upwards [hN, Ultrafilter.eventually_not.2 hn] with q h1 h2 hμ
    rw [hμ, one_pow] at h1
    rw [hμ, one_pow, one_mul] at h2
    exact le_antisymm h1 (not_lt.1 h2)
  have h_step_29791 : ∀ g : K, O.valuation (f g) ≠ 1 → ∀ᶠ q in 𝔘, (σ q).size g ≠ 1 := by
    intro g hg
    rcases lt_or_gt_of_ne hg with h | h
    · filter_upwards [(hO g).2.1 h 0] with q hq
      rw [pow_zero, one_mul] at hq
      exact hq.ne
    · have h0 : ¬ ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ 0 := fun h0 => not_le.2 h ((hle g).2 ⟨0, h0⟩)
      filter_upwards [Ultrafilter.eventually_not.2 h0] with q hq
      rw [pow_zero] at hq
      exact fun h1 => hq h1.le
  have hQ : ∀ r : ℚ, (r : AlgebraicClosure K) ∈ O := by
    intro r
    rw [← map_ratCast f r, ← O.valuation_le_one_iff]
    refine (hle (r : K)).2 ⟨1, (ev (∅, ∅, 0, {(r : K)})).mono fun q hq => ?_⟩
    rw [pow_one]
    refine (h_step_34073 q).2 _ (Finset.mem_filter.2 ⟨hq.2.2.2 (Finset.mem_singleton_self _), ?_⟩)
    exact IntermediateField.mem_bot.2 ⟨r, by simp⟩
  choose D₁ h_step_41229 using fun a => lift K (D a)
  let K₀ := (intermediateFieldDef_48 κ T).map f.toRatAlgHom
  have hK₀ : ∀ y ∈ K₀, ∃ x ∈ intermediateFieldDef_48 κ T, f x = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact ⟨x, hx, rfl⟩
  choose h_step_25781 h_step_28672 h_step_52352 using fun u : K =>
    aux_sym_4310 (AlgebraicClosure K) O hQ K₀ (f u) (alg_hom_of_intermediate_field_lem_4 hT u)
  let Ξ : Finset (AlgebraicClosure K) := U.biUnion h_step_25781 ∪ Finset.univ.image (f ∘ T)
  have h_step_53136 : ∀ g ∈ Ξ, ∃ x ∈ intermediateFieldDef_48 κ T, f x = g := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hg
      exact hK₀ g (h_step_28672 u g hu)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨T i, (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ intermediateFieldDef_48 κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩), rfl⟩
  have h_step_4656 : ∀ u : Fin s → K, aux_sym_7846 D₁ (f ∘ u) = f (aux_sym_7846 D u) :=
    eq_of_derivation_ring_hom_lem_23 f D D₁ fun a g => h_step_41229 a g
  obtain ⟨τ, D', h_step_45023, h_step_31128, hD', hbound⟩ := aux_sym_9131 (AlgebraicClosure K) O s D₁ Ξ (f ∘ T)
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by rw [h_step_4656]; exact (map_ne_zero f).2 (ne_zero_of_intermediate_field_derivation_lem hD))
  choose τ' h_step_46099 hτ' using fun a => h_step_53136 (τ a) (h_step_45023 a)
  have h_step_35642 : τ = f ∘ τ' := funext fun a => (hτ' a).symm
  rw [h_step_35642] at h_step_31128 hD' hbound
  have h_step_41849 : aux_sym_7846 D τ' ≠ 0 := fun h => h_step_31128 (by rw [h_step_4656, h, map_zero])
  have h_step_28292 : ∀ u a, f (aux_sym_7846 D (Function.update τ' a u) / aux_sym_7846 D τ') = D' a (f u) / f u := by
    intro u a
    rw [hD', map_div₀, ← h_step_4656, ← h_step_4656, Function.comp_update]
  have h_step_27821 : ∀ u ∈ U, ∀ a, auxDef_5298 O (O.valuation (f (τ' a)) ≠ 1) (D' a) (f u) := fun u hu a =>
    h_step_52352 u _ (D' a) fun g hg => hbound a g (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hg⟩))
  have h_step_52168 : ∀ u ∈ U, ∀ a, ∀ᶠ q in 𝔘,
      (σ q).size (aux_sym_7846 D (Function.update τ' a u) / aux_sym_7846 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (aux_sym_7846 D (Function.update τ' a u) / aux_sym_7846 D τ') < 1) := by
    intro u hu a
    have hL := h_step_27821 u hu a
    unfold auxDef_5298 at hL
    rw [← h_step_28292] at hL
    obtain ⟨N, hN⟩ := (hle _).1 hL.1
    refine Filter.Eventually.and ?_ ?_
    · filter_upwards [hN, ev (∅, ∅, N, ∅)] with q h1 h2
      exact h1.trans (pow_le_pow_right₀ (σ q).one_le h2.2.2.1)
    · by_cases h_step_11749 : O.valuation (f (τ' a)) = 1
      · filter_upwards [hunit _ h_step_11749] with q h hμ _ aux_sym_8036
        exact absurd (h hμ) aux_sym_8036
      · by_cases h_step_22072 : O.valuation (f u) = 1
        · filter_upwards [(hO _).2.1 (hL.2 h_step_11749 h_step_22072) 0] with q h _ _ _
          simpa using h
        · filter_upwards [h_step_29791 _ h_step_22072] with q h _ h1
          exact absurd h1 h
  have aux_sym_3246 : ∀ᶠ q in 𝔘, ∀ u ∈ U, ∀ a,
      (σ q).size (aux_sym_7846 D (Function.update τ' a u) / aux_sym_7846 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (aux_sym_7846 D (Function.update τ' a u) / aux_sym_7846 D τ') < 1) :=
    (Filter.eventually_all_finset U).2 fun u hu => Filter.eventually_all.2 (h_step_52168 u hu)
  have aux_sym_7472 : ∀ᶠ q in 𝔘, τ' ∈ frames q := (ev ({τ'}, ∅, 0, ∅)).mono fun q hq =>
    Finset.mem_filter.2 ⟨hq.1 (Finset.mem_singleton_self _), h_step_41849, h_step_46099⟩
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := (aux_sym_3246.and aux_sym_7472).exists
  exact h_step_21078 q τ' aux_sym_5010 aux_sym_1386

end aux_sym_5167.V.AuxNs289
