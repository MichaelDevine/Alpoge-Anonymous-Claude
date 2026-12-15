import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.PolynomialRings.PolynomialRingsNs642CardLtPred2Part2
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace MatrixLinearNs2372
variable {g : ℕ}

private lemma polynomial_rings_mem_lem_90 (hL : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma polynomial_rings_eq_lem_174 (hL : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := by simp [combinatoricsGraphDef_32]
  rw [h]
  exact (h3 τ).1

private lemma polynomial_rings_mem_lem_144 (hL : ArtinGaloisNs94) (a b : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (a * b).1 τ = arithmeticAction a.1 (arithmeticAction b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : combinatoricsGraphDef_32 (a * b).1 = combinatoricsGraphDef_32 a.1 * combinatoricsGraphDef_32 b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma abs_mem_lem_108 {ι : Type*} {𝓕 : Set (ArtinGaloisNs1088 g → ℂ)} (T : Set ι)
    (Z : ι → Set (ArtinGaloisNs1088 g)) (h : ∀ i ∈ T, Closed2 𝓕 (Z i)) :
    Closed2 𝓕 {τ ∈ absDef_314 g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS IsConvexMeasureExistsPred82 using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, h_step_hyp_11970⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := h_step_hyp_11970 i hi
      rw [IsConvexMeasureExistsPred82 i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [IsConvexMeasureExistsPred82 i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma polynomial_rings_exists_lem_424 {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end MatrixLinearNs2372

theorem MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_iff_lem_494 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.PolynomialRingsNs1328 → MatrixLinearNs2372.IsMatrixNormExistsPred10 → MatrixLinearNs2372.IsAbsEqZeroPred34 → MatrixLinearNs2372.IsMatrixLinearIffPred134 → ∀ g M 𝒯, ConvexMeasureCellNs8 g M 𝒯 →
    ∀ Γ : Subgroup (IsMultiplicativeSpectrumPoint g), artin_galois_exists_of_submodule_lem g M ≤ Γ → ∀ W, Closed2 (forms Γ) W ↔ Closed2 (artinGaloisDef_872 M) W ∧ abelian_heights_le_lem_94 Γ W = W := by
  intro hL2 hA2 h_mvpoly_poly_eq_hyp_2 h_step_hyp_7288 h_step_hyp_36386 h_step_hyp_18676 h_step_hyp_8534 g M 𝒯 h_step_hyp_5480 Γ hΓ W
  obtain ⟨e, he, matrix_eq_lem_2288, hfb⟩ := mvpoly_poly_le_lem_126 hL2 h_step_hyp_7288 hA2 h_step_hyp_36386 g M 𝒯 h_step_hyp_5480
  obtain ⟨hstab, -, hfin, -, -, -, -, h_step_hyp_57866⟩ := hA2 g M 𝒯 h_step_hyp_5480
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have h_closed_hyp_32 : {τ ∈ MatrixLinearNs2372.absDef_314 g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ MatrixLinearNs2372.absDef_314 g | ∀ f ∈ T, τ ∈ {τ ∈ MatrixLinearNs2372.absDef_314 g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [h_closed_hyp_32]
      refine MatrixLinearNs2372.abs_mem_lem_108 T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact h_step_hyp_18676 g M 𝒯 h_step_hyp_5480 (2 * e * k) (fun τ => f τ ^ e) (matrix_eq_lem_2288 Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨MatrixLinearNs2372.polynomial_rings_mem_lem_90 hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (MatrixLinearNs2372.polynomial_rings_eq_lem_174 hL2 τ).symm⟩
  · rintro ⟨hW, h_step_hyp_33970⟩
    have hWs : W ⊆ MatrixLinearNs2372.absDef_314 g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := MatrixLinearNs2372.polynomial_rings_exists_lem_424
      (fun γ : Γ => (QuotientGroup.mk ((γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g)⁻¹) : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g ⧸ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M)) (Set.toFinite _)
    refine ⟨{f ∈ MatrixLinearNs2372.forms Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨h_step_hyp_15398, core_arithmetic_eq_lem_7230⟩
    by_contra prop_fld_1744
    obtain ⟨-, -, hav⟩ := (h_mvpoly_poly_eq_hyp_2 (MatrixLinearNs2372.ArtinGaloisNs1088 g) (MatrixLinearNs2372.MatrixLinearNs1568 g M) (MatrixLinearNs2372.absDef_314 g) (MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, h_mem_hyp_3396, hfE⟩ :=
      hav (s.image fun γ : Γ => MatrixLinearNs2372.arithmeticAction (γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨MatrixLinearNs2372.polynomial_rings_mem_lem_90 hL2 _ h_step_hyp_15398, fun h_eventually_hyp_64 => prop_fld_1744 ?_⟩
        rw [← h_step_hyp_33970]
        exact ⟨(γ : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g)⁻¹, Γ.inv_mem γ.2, _, h_eventually_hyp_64, by
          rw [← MatrixLinearNs2372.polynomial_rings_mem_lem_144 hL2 _ _ h_step_hyp_15398, inv_mul_cancel, MatrixLinearNs2372.polynomial_rings_eq_lem_174 hL2]⟩)
    obtain ⟨F, hF, h_step_hyp_10432⟩ := h_step_hyp_8534 g Γ (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M) (e * k) _ hfin (hfb k P hP)
    have h_le_hyp_1532 : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (h_step_hyp_10432 τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [MatrixLinearNs2372.polynomial_rings_eq_lem_174 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (h_mem_hyp_3396 τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (h_step_hyp_10432 τ₀ h_step_hyp_15398).mp (core_arithmetic_eq_lem_7230 F ⟨hF, h_le_hyp_1532⟩)
    have h_deriv_hyp_28 := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', h_step_hyp_58924, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g)⁻¹ ∈ MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (MatrixLinearNs2372.artin_galois_exists_of_submodule_lem g M).inv_mem h'
    have hx := MatrixLinearNs2372.polynomial_rings_mem_lem_90 hL2 γ' h_step_hyp_15398
    have h_step_hyp_29266 : MatrixLinearNs2372.arithmeticAction γ.1 τ₀ = MatrixLinearNs2372.arithmeticAction (γ * (γ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g)⁻¹).1 (MatrixLinearNs2372.arithmeticAction (γ' : MatrixLinearNs2372.IsMultiplicativeSpectrumPoint g).1 τ₀) := by
      rw [← MatrixLinearNs2372.polynomial_rings_mem_lem_144 hL2 _ _ h_step_hyp_15398, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (h_step_hyp_57866 k P hP).inv _ hx _ (MatrixLinearNs2372.polynomial_rings_mem_lem_90 hL2 _ hx) c hc
    have coeff_ne_zero_of_val_lem := hfE _ (Finset.mem_image_of_mem _ h_step_hyp_58924)
    beta_reduce at hinv coeff_ne_zero_of_val_lem
    rw [h_step_hyp_29266, hinv] at h_deriv_hyp_28
    exact coeff_ne_zero_of_val_lem ((mul_eq_zero.mp h_deriv_hyp_28).resolve_left (pow_ne_zero k hc0))

