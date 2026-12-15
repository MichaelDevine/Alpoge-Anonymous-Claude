import Proofs.PolynomialRings.MilnorWoodComp

noncomputable section

open Filter Set Module

namespace Arithmetic2.MilnorWood.Core.MatrixLinearNs422

theorem card_eq_of_submodule_sum_lem {Y K : Type} [Fintype K] (B S : Set (Y → ℂ))
    (T X' : K → (Y → ℂ) →ₗ[ℂ] (Y → ℂ)) (hT : ∀ k, ∀ f ∈ B, T k f ∈ S) (hX : ∀ k, ∀ g ∈ S, X' k g ∈ B)
    (h_submodule_mem_hyp_72 : ∀ f ∈ Submodule.span ℂ B, (∀ k, T k f = 0) → f = 0)
    (h_step_hyp_11116 : ∀ g : K → Y → ℂ, (∀ k, g k ∈ Submodule.span ℂ S) → ∑ k, X' k (g k) = 0 → ∀ k, g k = 0) :
    dim B = Fintype.card K * dim S := by
  classical
  unfold dim
  set MatrixLinearNs1958 := Submodule.span ℂ B
  set CoreArithmeticNs3092 := Submodule.span ℂ S
  have hTs : ∀ k, ∀ f ∈ MatrixLinearNs1958, T k f ∈ CoreArithmeticNs3092 := by
    intro k f hf
    have hle : MatrixLinearNs1958.map (T k) ≤ CoreArithmeticNs3092 := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact hT k g hg)
    exact hle ⟨f, hf, rfl⟩
  have hXs : ∀ k, ∀ g ∈ CoreArithmeticNs3092, X' k g ∈ MatrixLinearNs1958 := by
    intro k g hg
    have hle : CoreArithmeticNs3092.map (X' k) ≤ MatrixLinearNs1958 := by
      rw [Submodule.map_span]
      exact Submodule.span_mono (by rintro _ ⟨f, hf, rfl⟩; exact hX k f hf)
    exact hle ⟨g, hg, rfl⟩
  let Φ : MatrixLinearNs1958 →ₗ[ℂ] (K → CoreArithmeticNs3092) := LinearMap.pi fun k => (T k).restrict (hTs k)
  let Ψ : (K → CoreArithmeticNs3092) →ₗ[ℂ] MatrixLinearNs1958 := ∑ k, ((X' k).restrict (hXs k)).comp (LinearMap.proj k)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    apply Subtype.ext
    refine h_submodule_mem_hyp_72 f f.2 fun k => ?_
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
    exact h_step_hyp_11116 (fun k => g k) (fun k => (g k).2) h1 k
  rcases isEmpty_or_nonempty K with hK | ⟨⟨k₀⟩⟩
  · have : Subsingleton MatrixLinearNs1958 := hΦ.subsingleton
    rw [Module.finrank_zero_of_subsingleton, Fintype.card_eq_zero, zero_mul]
  by_cases hfin : Module.Finite ℂ CoreArithmeticNs3092
  · have h_supp_finite_hyp_4 : Module.Finite ℂ MatrixLinearNs1958 := FiniteDimensional.of_injective Φ hΦ
    have hpi : finrank ℂ (K → CoreArithmeticNs3092) = Fintype.card K * finrank ℂ CoreArithmeticNs3092 := by
      rw [Module.finrank_pi_fintype]; simp
    apply le_antisymm
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΦ
    · rw [← hpi]; exact LinearMap.finrank_le_finrank_of_injective hΨ
  · rw [Module.finrank_of_not_finite hfin, mul_zero]
    apply Module.finrank_of_not_finite
    intro hB
    apply hfin
    let ι : CoreArithmeticNs3092 →ₗ[ℂ] MatrixLinearNs1958 := (X' k₀).restrict (hXs k₀)
    have hι : Function.Injective ι := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro g hg
      apply Subtype.ext
      have hg' : X' k₀ g = 0 := by simpa [ι] using congrArg Subtype.val hg
      have hmem : ∀ k, (Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k ∈ CoreArithmeticNs3092 := by
        intro k
        by_cases hk : k = k₀
        · subst hk; simp
        · simp [hk]
      have hsum : ∑ k, X' k ((Pi.single k₀ (g : Y → ℂ) : K → Y → ℂ) k) = 0 := by
        rw [Finset.sum_eq_single k₀]
        · simpa using hg'
        · intro k _ hk; simp [hk]
        · simp
      simpa using h_step_hyp_11116 _ hmem hsum k₀
    exact FiniteDimensional.of_injective ι hι

private lemma matrix_linear_eq_lem_11512 {c : ℝ} (hc : 0 ≤ c) (u : ℝ → ℝ) :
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

theorem matrix_linear_eq_lem_6238 {X : Type} [TopologicalSpace X] {n : ℕ} (V V₀ : MatrixLinearNs626 X n) (r : ℕ)
    (φ : X → ℝ) (h : ∀ s ε : ℝ, dim (V.matrix_linear_eventually_lem_2 (s • (φ + ε • V.α))) = r * dim (V₀.matrix_linear_eventually_lem_2 (s • (φ + ε • V₀.α)))) :
    V.convex_measure_eq_lem_7024 φ = r * V₀.convex_measure_eq_lem_7024 φ := by
  unfold MatrixLinearNs626.convex_measure_eq_lem_7024
  rw [Real.mul_iInf_of_nonneg (Nat.cast_nonneg r)]
  congr 1
  funext ε
  rw [← matrix_linear_eq_lem_11512 (Nat.cast_nonneg r)]
  congr 1
  funext s
  rw [h s ε]
  push_cast
  ring

end Arithmetic2.MilnorWood.Core.MatrixLinearNs422
