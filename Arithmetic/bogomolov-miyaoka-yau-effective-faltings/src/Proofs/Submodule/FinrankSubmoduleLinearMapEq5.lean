import Proofs.Measure.MeasureIntermediateFieldMvpoly8

noncomputable section

open Filter Set Module

namespace aux_sym_5167.aux_sym_7962.Core.FinrankSubmoduleNs4

theorem card_eq_of_submodule_linear_map_lem {Y K : Type} [Fintype K] (B S : Set (Y → ℂ))
    (T X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ)) (hT : ∀ k, ∀ f ∈ B, T k f ∈ S) (hX : ∀ k, ∀ g ∈ S, X' k g ∈ B)
    (h_step_49678 : ∀ f ∈ Submodule.span ℂ B, (∀ k, T k f = 0) → f = 0)
    (h_step_9763 : ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ S) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0) :
    dim B = Fintype.card K * dim S := by
  classical
  unfold dim
  set aux_sym_7659 := Submodule.span ℂ B
  set aux_sym_8373 := Submodule.span ℂ S
  have hTs : ∀ k, ∀ f ∈ aux_sym_7659, T k f ∈ aux_sym_8373 := by
    intro k f hf
    have hle : aux_sym_7659.map (T k) ≤ aux_sym_8373 := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact hT k g hg)
    exact hle ⟨f, hf, rfl⟩
  have hXs : ∀ k, ∀ g ∈ aux_sym_8373, X' k g ∈ aux_sym_7659 := by
    intro k g hg
    have hle : aux_sym_8373.map (X' k) ≤ aux_sym_7659 := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hX k f hf)
    exact hle ⟨g, hg, rfl⟩
  let Φ : aux_sym_7659 →ₗ[ℂ] (K → aux_sym_8373) := LinearMap.pi fun k => (T k).restrict (hTs k)
  let Ψ : (K → aux_sym_8373) →ₗ[ℂ] aux_sym_7659 := ∑ k, ((X' k).restrict (hXs k)).comp (LinearMap.proj k)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine h_step_49678 f f.2 fun k => ?_
    have := congrArg Subtype.val (congrFun hf k)
    simpa [Φ] using this
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    funext k
    apply Subtype.ext
    have h1 : ∑ k, X' k (g k) = 0 := by
      have := congrArg Subtype.val hg
      simpa [Ψ, Submodule.coe_sum] using this
    exact h_step_9763 (fun k => g k) (fun k => (g k).2) h1 k
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k₀⟩⟩
  · have : Subsingleton aux_sym_7659 := hΦ.subsingleton
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero, zero_mul]
  by_cases hfin : Module.Finite ℂ aux_sym_8373
  · have h_step_19817 : Module.Finite ℂ aux_sym_7659 := FiniteDimensional.of_injective Φ hΦ
    have hpi : finrank ℂ (K → aux_sym_8373) = Fintype.card K * finrank ℂ aux_sym_8373 := by
      rw [Module.finrank_pi_fintype]; simp
    apply le_antisymm
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΦ
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΨ
  · rw [Module.finrank_of_not_finite hfin, mul_zero]
    apply Module.finrank_of_not_finite
    intro hB
    apply hfin
    let ι : aux_sym_8373 →ₗ[ℂ] aux_sym_7659 := (X' k₀).restrict (hXs k₀)
    have hι : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      apply Subtype.ext
      have hg' : X' k₀ g = 0 := by simpa [ι] using congrArg Subtype.val hg
      have hmem : ∀ k, (Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k ∈ aux_sym_8373 := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      have hsum : ∑ k, X' k ((Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k) = 0 := by
        rw [Finset.sum_eq_single k₀]
        · simpa using hg'
        · intro k _ hk; simp [hk]
        · simp
      simpa using h_step_9763 _ hmem hsum k₀
    exact FiniteDimensional.of_injective ι hι

private lemma filter_eq_lem_2 {c : ℝ} (hc : 0 ≤ c) (u : ℝ → ℝ) :
    limsup (fun s => c * u s) atTop = c * limsup u atTop := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  rw [Filter.limsup_eq, Filter.limsup_eq, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg hc.le]
  congr 1
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  constructor
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul]
    rw [le_inv_mul_iff₀ hc]
    exact hs
  · intro h
    filter_upwards [h] with s hs
    rw [smul_eq_mul, le_inv_mul_iff₀ hc] at hs
    exact hs

theorem aux_eq_lem_7324 {X : Type} [TopologicalSpace X] {n : ℕ} (V V₀ : aux_sym_2191 X n) (r : ℕ)
    (φ : X → ℝ) (h : ∀ s ε : ℝ, dim (V.aux_decl_76 (s • (φ + ε • V.α))) = r * dim (V₀.aux_decl_76 (s • (φ + ε • V₀.α)))) :
    V.aux_sym_10069 φ = r * V₀.aux_sym_10069 φ := by
  unfold aux_sym_2191.aux_sym_10069
  rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg r)]
  congr 1
  funext ε
  rw [← filter_eq_lem_2 (Nat.cast_nonneg r)]
  congr 1
  funext s
  rw [h s ε]
  push_cast
  ring

end aux_sym_5167.aux_sym_7962.Core.FinrankSubmoduleNs4
