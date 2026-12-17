module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs4
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.Field
open AuxNs5957 AuxNs5957.AuxNs373

namespace AuxNs1143

theorem eq_of_intermediate_field_lem {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let h_step_21435 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have aux_sym_5060 : (IntermediateField.adjoin ℚ (Set.range h_step_21435)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range h_step_21435) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range h_step_21435)).map (gen c).val := by
      rw [aux_sym_5060]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have h_step_17688 : y' = y := Subtype.ext he
    exact h_step_17688 ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range h_step_21435)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range h_step_21435)
  have := ((Set.finite_range h_step_21435).subset aux_sym_1270).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (aux_sym_1270 (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (aux_sym_1270 (e b).2).choose_spec).symm

end AuxNs1143

open AuxNs1143 in
theorem aux_lem_4586 : AuxNs1143 := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n aux_sym_1508 T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := eq_of_intermediate_field_lem X.κ c hκ
  have hτ' := (intermediate_field_iff_lem_6 _).2 hτ
  obtain ⟨h_step_21545, h_step_46578⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (intermediate_field_iff_lem_6 _).2 hB
  obtain ⟨D2, aux_sym_8433⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have h_step_15435 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have h_step_20501 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (h_step_15435 g)
  have h_step_14517 : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id X.K) B hB' D2 aux_sym_8433 (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, h_step_20501, X.dual] using h.symm
  have hpres : ∀ b, intermediateFieldDerivationDef X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (algebraMap X.κ X.K) x hτ' h_step_21545 h_step_46578 (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := aux_sym_8433.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (h_step_21545 b ⟨y, hy⟩).2
  have h_step_47190 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using aux_sym_8433.2 (Sum.inl b) (Sum.inr i)
  have h_step_709 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := aux_sym_8433.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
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
        have hD0 : aux_sym_1531 = ∑ l : t0, aux_sym_1531 (l : K₀) • d l := Derivation.ext fun y => by
          rw [sum_eq_lem_245]
          simpa using sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id K₀) Subtype.val aux_sym_9449 d hd aux_sym_1531 y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, aux_sym_2720, finrank_top, Module.finrank_eq_card_basis aux_sym_1508, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((intermediate_field_iff_lem_6 _).1 aux_sym_9449).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨h_step_2245, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨aux_sym_9950, h_step_24047⟩ := dual X.K ⊥ h_step_2245 Subtype.val ((intermediate_field_iff_lem_6 _).2 hsup)
  let aux_sym_10005 : t0 → Derivation ℚ X.K X.K := fun l => aux_sym_9950 ⟨ι l, hsub ⟨l, rfl⟩⟩
  have h_step_4305 : ∀ l l' : t0, aux_sym_10005 l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := h_step_24047.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have aux_sym_8036 : (⟨ι l, hsub ⟨l, rfl⟩⟩ : h_step_2245) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, aux_sym_8036, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have aux_sym_4200 : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := sum_eq_of_intermediate_field_derivation_lem ext (RingHom.id X.K) B hB' D2 aux_sym_8433 E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [h_step_14517]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have h_step_26873 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have aux_sym_6589 : v = ∑ l, v l • V (aux_sym_10005 l) := by
      funext l'
      simp [V, h_step_4305, Finset.sum_apply]
    rw [aux_sym_6589]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [aux_sym_4200]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have h_step_24382 : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have h_step_27626 : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        sum_eq_of_intermediate_field_derivation_lem ext ι Subtype.val aux_sym_9449 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [h_step_24382, hi] using h2
  obtain ⟨k, σ, aux_sym_1427, hli⟩ := finrank_lin_indep_eq_of_submodule_lem W hWl h_step_26873
  rw [Module.finrank_fintype_fun_eq_card, hcard] at aux_sym_1427
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr aux_sym_1427)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aux_sym_1508.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, aux_sym_1508.repr (d l) i * aux_sym_1508 i y := fun l y => by
    conv_lhs => rw [← aux_sym_1508.sum_repr (d l)]
    exact sum_eq_lem_245 _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (aux_sym_1508 i y) := fun r y => by
    rw [sum_eq_of_intermediate_field_derivation_lem ext ι Subtype.val aux_sym_9449 d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, matrix_det_ne_zero_of_derivation_lem ι e aux_sym_1508 _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, h_step_47190 _, h_step_709 _⟩, fun u => matrix_det_eq_of_derivation_lem ι e aux_sym_1508 _ M hM u⟩

end aux_sym_5167.V.aux_sym_7037.Field
