module
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly10

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs289

theorem sum_eq_of_derivation_lem_32 {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem matrix_det_of_derivation_lem_3 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    aux_sym_7846 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold aux_sym_7846
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem matrix_sum_of_derivation_lem {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / aux_sym_7846 D τ) • D b) g / g =
      aux_sym_7846 D (Function.update τ a g) / aux_sym_7846 D τ := by
  rw [matrix_det_of_derivation_lem_3, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, sum_eq_of_derivation_lem_32]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem aux_sym_5780 : auxDef_5383 := by
  classical
  intro M _ _ O t D Ξ τ₀ h_step_13602 hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => aux_sym_7846 D τ ≠ 0
  have h_step_11691 : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, h_step_13602, hJ₀]
  obtain ⟨τ₁, hτ₁, h_step_17963⟩ := S.exists_max_image (fun τ => O.valuation (aux_sym_7846 D τ)) ⟨τ₀, h_step_11691⟩
  let S' := S.filter fun τ => O.valuation (aux_sym_7846 D τ) = O.valuation (aux_sym_7846 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have h_step_24743 : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have h_step_28715 : O.valuation (aux_sym_7846 D τ) = O.valuation (aux_sym_7846 D τ₁) := (Finset.mem_filter.1 hτ).2
  have h_step_45023 : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 h_step_24743).1
  have h_step_47702 : aux_sym_7846 D τ ≠ 0 := (Finset.mem_filter.1 h_step_24743).2
  have hpos : 0 < O.valuation (aux_sym_7846 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h_step_47702
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / aux_sym_7846 D τ) • D b, h_step_45023, h_step_47702,
    fun a g => matrix_sum_of_derivation_lem D τ a g, fun a g hg => ?_⟩
  dsimp only [auxDef_5298]
  rw [matrix_sum_of_derivation_lem]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using h_step_45023 i
  rw [Valuation.map_div]
  by_cases h0 : aux_sym_7846 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have h_step_35209 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (aux_sym_7846 D (Function.update τ a g)) ≤ O.valuation (aux_sym_7846 D τ) :=
    h_step_28715 ▸ h_step_17963 _ h_step_35209
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have h_step_4622 : Function.update τ a g ∈ S' := by simp [S', h_step_35209, heq, h_step_28715]
  have hcard := hmax _ h_step_4622
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end aux_sym_5167.V.AuxNs289
