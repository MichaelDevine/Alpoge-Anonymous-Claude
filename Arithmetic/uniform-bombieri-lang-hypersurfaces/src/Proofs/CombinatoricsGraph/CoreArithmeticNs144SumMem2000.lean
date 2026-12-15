module
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144

theorem sum_mem_lem_2000 {M ι : Type} [Field M] [CharZero M] (s : Finset ι) (f : ι → Derivation ℚ M M) (x : M) :
    (∑ b ∈ s, f b) x = ∑ b ∈ s, f b x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, Derivation.add_apply, ih]

theorem matrix_det_eq_lem_108 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    abelianHeightsDef_608 D (Function.update τ a g) =
      ((Matrix.of fun b i => D b (τ i) / τ i).updateCol a fun b => D b g / g).det := by
  unfold abelianHeightsDef_608
  congr 1
  ext b i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

theorem matrix_sum_eq_lem_156 {M : Type} [Field M] [CharZero M] {t : ℕ} (D : Fin t → Derivation ℚ M M) (τ : Fin t → M)
    (a : Fin t) (g : M) :
    (∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / abelianHeightsDef_608 D τ) • D b) g / g =
      abelianHeightsDef_608 D (Function.update τ a g) / abelianHeightsDef_608 D τ := by
  rw [matrix_det_eq_lem_108, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, sum_mem_lem_2000]
  simp only [Derivation.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  rw [Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

theorem matrix_linear_eq_lem_7270 : ValStruct28 := by
  classical
  intro M _ _ O t D Ξ τ₀ h_step_hyp_15398 hJ₀
  let S := (Fintype.piFinset fun _ : Fin t => Ξ).filter fun τ => abelianHeightsDef_608 D τ ≠ 0
  have h_eq_hyp_2056 : τ₀ ∈ S := by simp [S, Fintype.mem_piFinset, h_step_hyp_15398, hJ₀]
  obtain ⟨τ₁, hτ₁, h_step_hyp_20306⟩ := S.exists_max_image (fun τ => O.valuation (abelianHeightsDef_608 D τ)) ⟨τ₀, h_eq_hyp_2056⟩
  let S' := S.filter fun τ => O.valuation (abelianHeightsDef_608 D τ) = O.valuation (abelianHeightsDef_608 D τ₁)
  have hS₁ : τ₁ ∈ S' := by simp [S', hτ₁]
  obtain ⟨τ, hτ, hmax⟩ := S'.exists_max_image
    (fun τ => (Finset.univ.filter fun a => O.valuation (τ a) = 1).card) ⟨τ₁, hS₁⟩
  have h_mem_hyp_1942 : τ ∈ S := (Finset.mem_filter.1 hτ).1
  have h_step_hyp_32584 : O.valuation (abelianHeightsDef_608 D τ) = O.valuation (abelianHeightsDef_608 D τ₁) := (Finset.mem_filter.1 hτ).2
  have h_mem_hyp_3484 : ∀ a, τ a ∈ Ξ := Fintype.mem_piFinset.1 (Finset.mem_filter.1 h_mem_hyp_1942).1
  have h_step_hyp_53892 : abelianHeightsDef_608 D τ ≠ 0 := (Finset.mem_filter.1 h_mem_hyp_1942).2
  have hpos : 0 < O.valuation (abelianHeightsDef_608 D τ) := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 h_step_hyp_53892
  refine ⟨τ, fun a => ∑ b, ((Matrix.of fun b i => D b (τ i) / τ i).adjugate a b / abelianHeightsDef_608 D τ) • D b, h_mem_hyp_3484, h_step_hyp_53892,
    fun a g => matrix_sum_eq_lem_156 D τ a g, fun a g hg => ?_⟩
  dsimp only [IsValLePred10]
  rw [matrix_sum_eq_lem_156]
  have hu : ∀ i, Function.update τ a g i ∈ Ξ := by
    intro i
    by_cases h : i = a
    · subst h; simpa using hg
    · simpa [Function.update_of_ne h] using h_mem_hyp_3484 i
  rw [Valuation.map_div]
  by_cases h0 : abelianHeightsDef_608 D (Function.update τ a g) = 0
  · rw [h0, Valuation.map_zero, zero_div]
    exact ⟨zero_le, fun _ _ => zero_lt_one⟩
  have h_step_hyp_39884 : Function.update τ a g ∈ S := by simp [S, Fintype.mem_piFinset, hu, h0]
  have hle : O.valuation (abelianHeightsDef_608 D (Function.update τ a g)) ≤ O.valuation (abelianHeightsDef_608 D τ) :=
    h_step_hyp_32584 ▸ h_step_hyp_20306 _ h_step_hyp_39884
  refine ⟨(div_le_one₀ hpos).2 hle, fun hna hgu => (div_lt_one₀ hpos).2 ?_⟩
  refine lt_of_le_of_ne hle fun heq => ?_
  have h_mem_hyp_400 : Function.update τ a g ∈ S' := by simp [S', h_step_hyp_39884, heq, h_step_hyp_32584]
  have hcard := hmax _ h_mem_hyp_400
  refine absurd hcard (not_le.2 (Finset.card_lt_card ?_))
  refine Finset.ssubset_iff_of_subset ?_ |>.2 ⟨a, by simp [hgu], by simp [hna]⟩
  intro i hi
  have hi' : O.valuation (τ i) = 1 := (Finset.mem_filter.1 hi).2
  have hia : i ≠ a := fun h => hna (h ▸ hi')
  simp [Function.update_of_ne hia, hi']

end Arithmetic2.V.CoreArithmeticNs144
