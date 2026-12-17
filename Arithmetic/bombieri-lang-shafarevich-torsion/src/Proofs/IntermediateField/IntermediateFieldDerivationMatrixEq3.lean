import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace8
import Proofs.Valuation.ValuationDerivationMatrixLe
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq19
import Proofs.IntermediateField.IntermediateFieldPolyRingHom2

namespace aux_sym_5167.AuxNs5216.IntermediateFieldDerivationNs4

open aux_sym_5167.V aux_sym_5167.V.aux_sym_956 AuxNs5664

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem eq_of_intermediate_field_derivation_lem {p : ℕ} (τ : Fin p → K) (D D' : Derivation k K K)
    (h : ∀ i, D (τ i) = D' (τ i)) {y : K} (hy : y ∈ IntermediateField.adjoin k (Set.range τ)) : D y = D' y := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h i
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]

theorem intermediate_field_lem_18 {p : ℕ} (τ : Fin p → K) (hτ : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i =>
      (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  set E := IntermediateField.adjoin k (Set.range τ)
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have ind : AlgebraicIndependent k τ' := AlgebraicIndependent.of_comp E.val hτ
  refine ind.isTranscendenceBasis_iff_isAlgebraic.2 ⟨fun y => ?_⟩
  obtain ⟨y, hy⟩ := y
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact isAlgebraic_algebraMap (⟨τ' i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k (Set.range τ'))
  | algebraMap x => exact isAlgebraic_algebraMap (algebraMap k (Algebra.adjoin k (Set.range τ')) x)
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ h => exact h.inv
  | mul x y _ _ hx hy => exact hx.mul hy

theorem intermediate_field_lem_46 (h_step_51169 : derivationDef_4) (h_step_54047 : auxDef_196) [CharZero k] {Y : AuxNs400 k K}
    (Δ : AuxNs4000 Y) {p m : ℕ} (τ : Fin p → K) (f : Fin (p + 1) → K) (hF : Δ.algHomDef_213 m τ f) :
    AlgebraicIndependent k τ ∧ ∀ i, IsAlgebraic (IntermediateField.adjoin k (Set.range τ)) (f i) := by
  obtain ⟨hp, ⟨h0, g, hg, hgf⟩, hreg⟩ := hF
  replace h0 : aux_decl_196 k m τ (f 0) ≠ 0 := h0
  replace hgf : ∀ i : Fin p, aux_decl_196 k m τ (f i.succ) = g i • aux_decl_196 k m τ (f 0) := hgf
  set W : PluriFormInternal k K p m := PiTensorProduct.tprod K fun _ => wedgeD_2 k p τ with hW
  have aux_sym_5406 : ∀ y, aux_decl_196 k m τ y = y • W := fun _ => rfl
  have h_step_30850 : W ≠ 0 := fun h => h0 (by rw [aux_sym_5406, h, smul_zero])
  have aux_sym_706 : f 0 ≠ 0 := fun h => h0 (by rw [aux_sym_5406, h, zero_smul])
  have aux_sym_6822 : ∀ i : Fin p, f i.succ = g i * f 0 := by
    intro i
    have h := hgf i
    rw [aux_sym_5406, aux_sym_5406, smul_smul, ← sub_eq_zero, ← sub_smul] at h
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right h_step_30850)
  have h_step_44652 : ∀ i : Fin p, g i = f i.succ / f 0 := fun i => by
    rw [aux_sym_6822 i, mul_div_cancel_right₀ _ aux_sym_706]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exfalso
    subst hm
    have aux_sym_8854 : ∀ i, f i ∈ algebraicClosure k K := by
      intro i
      have h := aux_lem_24792 (⊥ : IntermediateField k K) (f i) fun O hO =>
        aux_mem_lem_558 Δ τ (f i) O
          (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))
      exact mem_algebraicClosure_iff.mpr (Subalgebra.isAlgebraic_of_isAlgebraic_bot h)
    have h1 : g ⟨0, hp⟩ ∈ algebraicClosure k K := by
      rw [h_step_44652]
      exact div_mem (aux_sym_8854 _) (aux_sym_8854 _)
    exact hg.transcendental _ (mem_algebraicClosure_iff.mp h1)
  have hτ : AlgebraicIndependent k τ := by
    refine (h_step_54047 k K p).1 τ fun h => h_step_30850 ?_
    rw [hW]
    exact MultilinearMap.map_coord_zero _ (⟨0, hm⟩ : Fin m) h
  exact ⟨hτ, fun i => aux_lem_24792 _ (f i) fun O hO =>
    mem_of_intermediate_field_alg_hom_lem_7 h_step_51169 h_step_54047 Δ τ hτ (f i) O
      (fun a => hO _ (IntermediateField.algebraMap_mem _ a)) hO
      (hreg i O fun a => hO _ (IntermediateField.algebraMap_mem _ a))⟩

end aux_sym_5167.AuxNs5216.IntermediateFieldDerivationNs4

namespace aux_sym_5167.AuxNs5216

open aux_sym_5167.V aux_sym_5167.V.aux_sym_956 AuxNs3226 IntermediateFieldDerivationNs4

theorem aux_lem_11497 : auxDef_14194 := by
  intro h_step_51169 h_step_54047 k K _ _ _ _ Y Δ p m τ f h_step_23817
  classical
  obtain ⟨hτ, hf⟩ := intermediate_field_lem_46 h_step_51169 h_step_54047 Δ τ f h_step_23817
  set E := IntermediateField.adjoin k (Set.range τ) with h_step_41183
  let τ' : Fin p → E := fun i => ⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  have hτ' : IsTranscendenceBasis k τ' := intermediate_field_lem_18 τ hτ
  obtain ⟨-, D₀, -, h_step_19176, -, -⟩ := h_step_51169 k K ⊤ E p τ' ∅ (fun _ => ValuationSubring.mem_top _) hτ'
  have h_step_9065 : ∀ a i, D₀ a (τ i) = if a = i then 1 else 0 := h_step_19176
  refine ⟨hτ, hf, D₀, h_step_9065, fun O h_step_14438 => ?_⟩
  choose t c z aux_sym_5829 aux_sym_9320 hc heq using fun i => h_step_23817.2.2 i O h_step_14438
  let T : Finset K := Finset.univ.biUnion fun i =>
    Finset.univ.image fun q : Fin (t i) × Fin m × Fin p => z i q.1 q.2.1 q.2.2
  have hT : ∀ i a e j, z i a e j ∈ T := fun i a e j =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image.2 ⟨(a, e, j), Finset.mem_univ _, rfl⟩⟩
  obtain ⟨u, D, h_step_15817, h_step_28888, h_step_35628, aux_sym_5952⟩ := h_step_51169 k K O E p τ' T h_step_14438 hτ'
  have h_step_16972 : ∀ a i, D a (τ i) = if a = i then 1 else 0 := h_step_28888
  have h_step_33929 : aux_sym_343 D₀ u = aux_sym_343 D u := by
    unfold aux_sym_343
    congr 1
    ext a i
    simp only [Matrix.of_apply]
    rw [eq_of_intermediate_field_derivation_lem τ (D₀ a) (D a) (fun i => by rw [h_step_9065, h_step_16972]) (h_step_15817 i)]
  set J := aux_sym_343 D u with h_step_5234
  have h_step_44916 : ∀ i, u i ∈ IntermediateField.adjoin k (Set.range τ ∪ Set.range f) := fun i =>
    IntermediateField.adjoin.mono k _ _ Set.subset_union_left (h_step_15817 i)
  obtain ⟨-, aux_sym_398⟩ := h_step_54047 k K p
  obtain ⟨ev, aux_sym_398⟩ := aux_sym_398 m D
  have hf' : ∀ i, f i / J ^ m = ∑ a, c i a * ∏ e, (aux_sym_343 D (z i a e) / J) := fun i => by
    rw [sum_prod_eq_of_derivation_lem_8 D ev aux_sym_398 τ h_step_16972 (f i) (c i) (z i) (heq i), Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  have h_step_19878 : O.valuation J ≠ 0 := (map_ne_zero _).2 h_step_35628
  have aux_sym_10234 : ∀ i a e j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight ≤ 1 := fun i a e j => by
    have := aux_sym_9320 i a e j
    cases hl : aux_sym_5829 i a e j with
    | none => simp
    | some aux_sym_4775 =>
      rw [hl] at this
      rcases this with h | ⟨hw, -⟩
      · exact pow_le_one' (le_of_alg_hom_lem_47 Δ O h_step_14438 h) _
      · simp [hw]
  have aux_sym_1386 : ∀ i a e, O.valuation (aux_sym_343 D (z i a e) / J) ≤ 1 := fun i a e => by
    rw [map_div₀, div_le_one₀ (zero_lt_iff.2 h_step_19878)]
    exact (aux_sym_5952 _ fun j => hT i a e j).1
  have h_step_23860 : ∀ i a e, (∏ j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight) *
      O.valuation (aux_sym_343 D (z i a e) / J) ^ Δ.level ≤ 1 := fun i a e =>
    mul_le_one' (Finset.prod_le_one fun j _ => aux_sym_10234 i a e j) (pow_le_one' (aux_sym_1386 i a e) _)
  refine ⟨u, ?_⟩
  rw [h_step_33929]
  by_cases hunit : ∀ i, O.valuation (u i) = 1
  ·
    obtain ⟨y, rfl, hy0, hy⟩ := aux_sym_385 O Δ.aux_sym_1705 c z (fun i a e j => (aux_sym_5829 i a e j).elim 0 Δ.weight)
      (fun i a e => aux_sym_343 D (z i a e) / J) hc (· = 1) 1 one_ne_zero rfl
      fun i a e => ⟨1, rfl, by simpa using h_step_23860 i a e⟩
    refine ⟨1, h_step_44916, h_step_35628, one_ne_zero, fun i => ?_, Or.inl ⟨hunit, rfl⟩⟩
    rw [hf']
    exact hy i
  · push Not at hunit
    obtain ⟨i₀, hi₀⟩ := hunit
    have hu0 : u i₀ ≠ 0 := fun h0 => h_step_35628 (Matrix.det_eq_zero_of_column_eq_zero i₀ fun a => by simp [h0])
    obtain ⟨x₀, h_step_48903, hx₀⟩ : ∃ x₀ : K, x₀ ≠ 0 ∧ O.valuation x₀ < 1 := by
      rcases lt_or_gt_of_ne hi₀ with hlt | hgt
      · exact ⟨u i₀, hu0, hlt⟩
      · refine ⟨(u i₀)⁻¹, inv_ne_zero hu0, ?_⟩
        rw [map_inv₀]
        exact inv_lt_one_of_one_lt₀ hgt
    let aux_sym_8606 : K → Prop := fun y => ∃ x, O.valuation x < 1 ∧
      (y = x ^ Δ.level ∨ ∃ j, Δ.aux_decl_540 O j x ∧ y = x ^ Δ.weight j)
    have aux_sym_10077 : ∀ i a e, ∃ y, aux_sym_8606 y ∧ (∏ j, O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight) *
        O.valuation (aux_sym_343 D (z i a e) / J) ^ Δ.level ≤ O.valuation y := by
      intro i a e
      by_cases hex : ∃ j, O.valuation (z i a e j) ≠ 1
      ·
        obtain ⟨j, hj⟩ := hex
        have hlj := aux_sym_9320 i a e j
        cases hl : aux_sym_5829 i a e j with
        | none => rw [hl] at hlj; exact absurd hlj hj
        | some aux_sym_4775 =>
          rw [hl] at hlj
          obtain hlj | ⟨hw, x, hx, hx1⟩ := hlj
          swap
          · exact ⟨x ^ Δ.weight aux_sym_4775, ⟨x, hx1, Or.inr ⟨aux_sym_4775, hx, rfl⟩⟩, by simpa [hw] using h_step_23860 i a e⟩
          replace hj := lt_of_le_of_ne (le_of_alg_hom_lem_47 Δ O h_step_14438 hlj) hj
          refine ⟨z i a e j ^ Δ.weight aux_sym_4775, ⟨z i a e j, hj, Or.inr ⟨aux_sym_4775, hlj, rfl⟩⟩, ?_⟩
          calc _ ≤ (∏ j', O.valuation (z i a e j') ^ (aux_sym_5829 i a e j').elim 0 Δ.weight) * 1 :=
                mul_le_mul_right (pow_le_one' (aux_sym_1386 i a e) _) _
            _ ≤ O.valuation (z i a e j) ^ (aux_sym_5829 i a e j).elim 0 Δ.weight := by
                rw [mul_one]
                exact prod_le_lem_64 _ (fun j' => aux_sym_10234 i a e j') j
            _ = O.valuation (z i a e j ^ Δ.weight aux_sym_4775) := by rw [hl, map_pow]; rfl
      ·
        push Not at hex
        have hu1 : ∀ j, O.valuation (z i a e j) = 1 := hex
        have hlt : O.valuation (aux_sym_343 D (z i a e) / J) < 1 := by
          rw [map_div₀, div_lt_one₀ (zero_lt_iff.2 h_step_19878)]
          exact (aux_sym_5952 _ fun j => hT i a e j).2 ⟨i₀, hi₀⟩ hu1
        refine ⟨(aux_sym_343 D (z i a e) / J) ^ Δ.level, ⟨_, hlt, Or.inl rfl⟩, ?_⟩
        simp [hu1, map_pow]
    obtain ⟨y, h_step_55440, hy0, hy⟩ := aux_sym_385 O Δ.aux_sym_1705 c z (fun i a e j => (aux_sym_5829 i a e j).elim 0 Δ.weight)
      (fun i a e => aux_sym_343 D (z i a e) / J) hc aux_sym_8606 (x₀ ^ Δ.level) (pow_ne_zero _ h_step_48903)
      ⟨x₀, hx₀, Or.inl rfl⟩ aux_sym_10077
    refine ⟨y, h_step_44916, h_step_35628, hy0, fun i => ?_, Or.inr h_step_55440⟩
    rw [hf']
    exact hy i

end aux_sym_5167.AuxNs5216
