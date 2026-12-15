module
public import Proofs.PolynomialRings.MatrixLinearNs2526DefsPolynomialRingsMem

@[expose] public section

namespace Arithmetic2.V.MatrixLinearNs2526

theorem submodule_mem_lem_304 (ext : PolynomialRingsStruct226) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {s : ℕ} (T : Fin s → K) (D : Fin s → Derivation ℚ K K) (hT : IsTranscendenceBasis κ T) (hD : TorusFourierNs6 κ D T)
    (E : Derivation ℚ K K) (hE : IsPolynomialRingsEqZeroPred8 κ E) : E ∈ Submodule.span K (Set.range D) := by
  have hsum : E = ∑ j, E (T j) • D j := by
    refine sub_eq_zero.mp (ext K κ K (Fin s) T hT _ ?_ ?_)
    · intro x hx
      simp [hE x hx, fun i => hD.1 i x hx]
    · intro i
      simp [hD.2]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem artin_galois_le_lem_2102 (root : CoreArithmeticNs2708) {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} (y : ι → K) (ρ : K) (P : Prop) (h : P → IsIntegral (Algebra.adjoin κ (Set.range y)) ρ) :
    ∃ (S : Finset K) (N : ℕ), (∀ c ∈ S, c ∈ κ) ∧ ∀ A : Subring K, (∀ c ∈ S, c ∈ A) → ∀ (hy : ∀ i, y i ∈ A)
      (hρ : ρ ∈ A) (F : Type) [Field F] (φ : A →+* F) (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m →
      (∀ c : A, (c : K) ∈ S → w (φ c) ≤ m) → (∀ i, w (φ ⟨y i, hy i⟩) ≤ 1) → P →
      w (φ ⟨ρ, hρ⟩) ≤ N * m ∧ (IsNonarchimedean w → w (φ ⟨ρ, hρ⟩) ≤ m) := by
  by_cases hP : P
  · obtain ⟨S, N, hS, hb⟩ := root K κ ι y ρ (h hP)
    refine ⟨S, N, hS, ?_⟩
    intro A hA hy hρ F _ φ w m hm hc hw _
    exact hb A hA hy hρ F φ w m hm hc hw
  · refine ⟨∅, 0, by simp, ?_⟩
    intro A _ _ _ F _ φ w m _ _ _ hp
    exact absurd hp hP

theorem artin_galois_eq_lem_10450 : IsPolynomialRingsEqPred1214 := by
  intro ext h_step_hyp_19878 minor contraction root K _ _ κ K₀ _ _ hK₀ hκ hK ι n s deriv_sum_eq_of_coeff_lem T D hT hD β _ u
  classical
  have := Fintype.ofFinite β
  obtain ⟨c, e, δ, ψ, hψ, hδ, hcon⟩ := contraction K κ K₀ hK₀ hκ ι n s deriv_sum_eq_of_coeff_lem T D hT hD
  have h_mem_hyp_2074 : ∀ E, IsPolynomialRingsEqZeroPred8 κ E → E ∈ Submodule.span K (Set.range D) :=
    fun E hE => submodule_mem_lem_304 ext κ (ι ∘ T) D hT hD E hE
  obtain ⟨ξ, hξ⟩ : ∃ ξ : β → Fin c ⊕ Fin s → K, ∀ a, ξ a = ι ∘ u a ∘ e := ⟨_, fun _ => rfl⟩
  have h_eventually_hyp_128 : ∀ a, matrixDetDef_90 (Sum.elim δ D) (ξ a) = ψ * ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)) := fun a => by
    rw [hξ]; exact hcon (u a)
  choose Sf Nf h_step_hyp_9288 h_nat_deg_hyp_62 using fun p : β × (Fin s → Fin c ⊕ Fin s) =>
    artin_galois_le_lem_2102 root κ (fun B => matrixDetDef_90 D (ξ p.1 ∘ B) / matrixDetDef_90 D (ξ p.1 ∘ p.2))
      (matrixDetDef_90 (Sum.elim δ D) (ξ p.1) / matrixDetDef_90 D (ξ p.1 ∘ p.2)) (matrixDetDef_90 D (ξ p.1 ∘ p.2) ≠ 0)
      (h_step_hyp_19878 K κ hK c s δ D hδ h_mem_hyp_2074 (ξ p.1) p.2)
  refine ⟨ψ, Finset.univ.biUnion Sf,
    Finset.univ.biUnion Sf ∪ (Finset.univ.image fun a => ψ * ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a))) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => matrixDetDef_90 D (ξ p.1 ∘ p.2)) ∪
      (Finset.univ.image fun p : β × (Fin s → Fin c ⊕ Fin s) => (matrixDetDef_90 D (ξ p.1 ∘ p.2))⁻¹),
    Finset.univ.sup Nf, hψ, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.mp hx
    exact h_step_hyp_9288 p x hp
  · intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx))
  intro A hG F _ φ w m hm hS a ha
  have hSA : ∀ p, ∀ x ∈ Sf p, x ∈ A := fun p x hx => hG x (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩))))
  have hS' : ∀ p, ∀ x : A, (x : K) ∈ Sf p → w (φ x) ≤ m :=
    fun p x hx => hS x (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _, hx⟩)
  have hx : ψ * ι (matrixDetDef_90 deriv_sum_eq_of_coeff_lem (u a)) ∈ A := hG _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))))
  have hy : ∀ B, matrixDetDef_90 D (ξ a ∘ B) ∈ A := fun B => hG _ (Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩)))
  have hyi : ∀ B, (matrixDetDef_90 D (ξ a ∘ B))⁻¹ ∈ A := fun B => hG _
    (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(a, B), Finset.mem_univ _, rfl⟩))
  have coeff_ne_zero_of_val_lem : matrixDetDef_90 (Sum.elim δ D) (ξ a) ≠ 0 := by
    rw [h_eventually_hyp_128]; exact mul_ne_zero hψ ((map_ne_zero ι).mpr ha)
  obtain ⟨B₁, hB₁⟩ := minor K c s δ D (ξ a) coeff_ne_zero_of_val_lem
  obtain ⟨B₀, hB₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun B => matrixDetDef_90 D (ξ a ∘ B) ≠ 0)
    (fun B => w (φ ⟨_, hy B⟩)) ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB₁⟩⟩
  replace hB₀ := (Finset.mem_filter.mp hB₀).2
  have hunit : (⟨_, hy B₀⟩ : A) * ⟨_, hyi B₀⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hB₀)
  have h_step_hyp_10300 : φ ⟨_, hy B₀⟩ ≠ 0 := by
    intro h0
    have h1 := congrArg φ hunit
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hwy : 0 < w (φ ⟨_, hy B₀⟩) := w.pos h_step_hyp_10300
  have hr : ∀ B, matrixDetDef_90 D (ξ a ∘ B) / matrixDetDef_90 D (ξ a ∘ B₀) ∈ A := fun B => by
    rw [div_eq_mul_inv]; exact A.mul_mem (hy B) (hyi B₀)
  have hρ : matrixDetDef_90 (Sum.elim δ D) (ξ a) / matrixDetDef_90 D (ξ a ∘ B₀) ∈ A := by
    rw [div_eq_mul_inv, h_eventually_hyp_128]; exact A.mul_mem hx (hyi B₀)
  have hw : ∀ B, w (φ ⟨_, hr B⟩) ≤ 1 := by
    intro B
    by_cases hB : matrixDetDef_90 D (ξ a ∘ B) = 0
    · have h0 : (⟨_, hr B⟩ : A) = 0 := Subtype.ext (by simp [hB])
      rw [h0, map_zero, map_zero]
      exact zero_le_one
    · have hmul : (⟨_, hr B⟩ : A) * ⟨_, hy B₀⟩ = ⟨_, hy B⟩ := Subtype.ext (div_mul_cancel₀ _ hB₀)
      have h1 : w (φ ⟨_, hy B⟩) ≤ w (φ ⟨_, hy B₀⟩) := hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)
      rw [← hmul, map_mul, map_mul] at h1
      exact (mul_le_iff_le_one_left hwy).mp h1
  obtain ⟨hb, hb'⟩ := h_nat_deg_hyp_62 (a, B₀) A (hSA (a, B₀)) hr hρ F φ w m hm (hS' (a, B₀)) hw hB₀
  have hxy : (⟨_, hx⟩ : A) = ⟨_, hρ⟩ * ⟨_, hy B₀⟩ := Subtype.ext (by
    show _ = matrixDetDef_90 (Sum.elim δ D) (ξ a) / matrixDetDef_90 D (ξ a ∘ B₀) * matrixDetDef_90 D (ξ a ∘ B₀)
    rw [div_mul_cancel₀ _ hB₀, h_eventually_hyp_128])
  have hN : ((Nf (a, B₀) : ℕ) : ℝ) ≤ (Finset.univ.sup Nf : ℕ) := Nat.cast_le.mpr (Finset.le_sup (Finset.mem_univ _))
  refine ⟨e ∘ B₀, ⟨_, hx⟩, ⟨_, hy B₀⟩, rfl, ?_, h_step_hyp_10300, ?_, ?_⟩
  · show matrixDetDef_90 D (ξ a ∘ B₀) = _
    rw [hξ]; rfl
  · rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb.trans (mul_le_mul_of_nonneg_right hN (by linarith))) (w.nonneg _)
  · intro hna
    rw [hxy, map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (hb' hna) (w.nonneg _)

end Arithmetic2.V.MatrixLinearNs2526
