module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff2

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.Field

open aux_sym_5167.V.AuxNs5957 aux_sym_5167.V.AuxNs5957.AuxNs373

private theorem eq_of_intermediate_field_lem_4 {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset aux_sym_1270
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => aux_sym_1270 (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem aux_lem_4586 : AuxNs1143 := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n aux_sym_1508 T₀ hT
  classical
  obtain ⟨t0, aux_sym_9449⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val aux_sym_9449
  have h_step_4486 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun aux_sym_1531 : Derivation ℚ K₀ K₀ => aux_sym_1531 (i : K₀)) hg
    simpa [sum_eq_lem_245, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis aux_sym_1508
  have : Finite t0 := h_step_4486.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis aux_sym_1508] using h_step_4486.fintype_card_le_finrank
    · have aux_sym_2720 : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun aux_sym_1531 => ?_
        have hD0 : aux_sym_1531 = ∑ l : t0, aux_sym_1531 (l : K₀) • d l := Derivation.ext fun x => by
          rw [sum_eq_lem_245]
          simpa using sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id K₀) Subtype.val aux_sym_9449 d hd aux_sym_1531 x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, aux_sym_2720, finrank_top, Module.finrank_eq_card_basis aux_sym_1508, Fintype.card_fin] at h
  obtain ⟨m, j, τ, h_step_13612, hτ⟩ := eq_of_intermediate_field_lem_4 X.κ c hκ
  have hτ' := (intermediate_field_iff_lem_6 _).2 hτ
  obtain ⟨h_step_21545, h_step_46578⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have h_step_22959 : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (intermediate_field_iff_lem_6 _).2 h_step_22959
  obtain ⟨D2, aux_sym_8433⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have h_step_51026 : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id X.K) B hB D2 aux_sym_8433 (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have h_step_14517 : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => aux_sym_8433.2 (Sum.inr b)
  have hpres : ∀ b, intermediateFieldDerivationDef X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (algebraMap X.κ X.K) τ hτ' h_step_21545 h_step_46578 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using h_step_14517 b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (h_step_21545 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((intermediate_field_iff_lem_6 _).1 aux_sym_9449).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', h_step_35398, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨aux_sym_9950, h_step_24047⟩ := dual X.K ⊥ B' Subtype.val ((intermediate_field_iff_lem_6 _).2 hB')
  let aux_sym_10005 : t0 → Derivation ℚ X.K X.K := fun l => aux_sym_9950 ⟨ι l, h_step_35398 ⟨l, rfl⟩⟩
  have h_step_4305 : ∀ l l' : t0, aux_sym_10005 l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := h_step_24047.2 ⟨ι l, h_step_35398 ⟨l, rfl⟩⟩ ⟨ι l', h_step_35398 ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have h_step_4635 : (⟨ι l, h_step_35398 ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', h_step_35398 ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, h_step_4635, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have aux_sym_4200 : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id X.K) B hB D2 aux_sym_8433 E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have h_step_26873 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have aux_sym_6589 : v = ∑ l, v l • V (aux_sym_10005 l) := by
      funext l
      simp [V, h_step_4305, Finset.sum_apply]
    rw [aux_sym_6589]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [aux_sym_4200]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, h_step_51026, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        sum_eq_of_intermediate_field_derivation_lem ext ι Subtype.val aux_sym_9449 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, aux_sym_1427, hli⟩ := finrank_lin_indep_eq_of_submodule_lem W hWl h_step_26873
  rw [Module.finrank_fintype_fun_eq_card, hcard] at aux_sym_1427
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr aux_sym_1427)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aux_sym_1508.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, aux_sym_1508.repr (d l) i * aux_sym_1508 i x := fun l x => by
    conv_lhs => rw [← aux_sym_1508.sum_repr (d l)]
    exact sum_eq_lem_245 _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (aux_sym_1508 i x) := fun r x => by
    rw [sum_eq_of_intermediate_field_derivation_lem ext ι Subtype.val aux_sym_9449 d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, h_step_51026]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := h_step_13612
  refine ⟨k, m, e, δ, _, j, matrix_det_ne_zero_of_derivation_lem ι e aux_sym_1508 _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => matrix_det_eq_of_derivation_lem ι e aux_sym_1508 _ M hM u⟩
  · convert h_step_22959.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using h_step_14517 (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, h_step_14517, hb]

end aux_sym_5167.V.aux_sym_7037.Field
