import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MatrixLinearNs2372.PolynomialRingsNs642
variable {g : ℕ}

private theorem polynomial_rings_mem_lem_90 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem polynomial_rings_mem_lem_144 (hL2 : ArtinGaloisNs94) (a b : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (a * b).1 τ = arithmeticAction a.1 (arithmeticAction b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : combinatoricsGraphDef_32 (a * b).1 = combinatoricsGraphDef_32 a.1 * combinatoricsGraphDef_32 b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem polynomial_rings_eq_lem_174 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem polynomial_rings_eq_lem_6708 (hL2 : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {δ : IsMultiplicativeSpectrumPoint g} (hδ : δ ∈ Γ)
    {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) : arithmeticAction δ.1 '' abelian_heights_le_lem_94 Γ D = abelian_heights_le_lem_94 Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (polynomial_rings_mem_lem_144 hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticAction (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← polynomial_rings_mem_lem_144 hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem polynomial_rings_eq_lem_6546 (hL2 : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Γ.Normal) (γ : IsMultiplicativeSpectrumPoint g)
    {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) : abelian_heights_le_lem_94 Γ D = arithmeticAction γ⁻¹.1 '' abelian_heights_le_lem_94 Γ (arithmeticAction γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticAction (γ * η * γ⁻¹).1 (arithmeticAction γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, arithmeticAction γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← polynomial_rings_mem_lem_144 hL2 _ _ (hD hy), ← polynomial_rings_mem_lem_144 hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← polynomial_rings_mem_lem_144 hL2 _ _ (hD hy), ← polynomial_rings_mem_lem_144 hL2 _ _ (hD hy), mul_assoc]

private theorem polynomial_rings_eq_lem_5004 (hL2 : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {ρ ρ' : IsMultiplicativeSpectrumPoint g}
    (h : (QuotientGroup.mk ρ : IsMultiplicativeSpectrumPoint g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (ArtinGaloisNs1088 g)} (hD : D ⊆ absDef_314 g) :
    arithmeticAction ρ.1 '' abelian_heights_le_lem_94 Γ D = arithmeticAction ρ'.1 '' abelian_heights_le_lem_94 Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : abelian_heights_le_lem_94 Γ D ⊆ absDef_314 g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact polynomial_rings_mem_lem_90 hL2 η (hD hy)
  calc arithmeticAction ρ.1 '' abelian_heights_le_lem_94 Γ D = arithmeticAction ρ.1 '' (arithmeticAction (ρ⁻¹ * ρ').1 '' abelian_heights_le_lem_94 Γ D) := by
        rw [polynomial_rings_eq_lem_6708 hL2 hδ hD]
    _ = arithmeticAction (ρ * (ρ⁻¹ * ρ')).1 '' abelian_heights_le_lem_94 Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (polynomial_rings_mem_lem_144 hL2 _ _ (hO hx)).symm
    _ = arithmeticAction ρ'.1 '' abelian_heights_le_lem_94 Γ D := by rw [mul_inv_cancel_left]

private theorem cont_eq_of_mvpoly_poly_lem_4 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ) :
    ContinuousOn (fun τ : ArtinGaloisNs1088 g => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) P) (absDef_314 g) := by
  have h : ContinuousOn (fun τ : ArtinGaloisNs1088 g => matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (absDef_314 g) :=
    continuousOn_pi.2 fun i => (hB.artin_galois_prop_lem_1672 i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end MatrixLinearNs2372.PolynomialRingsNs642

open MatrixLinearNs2372 MatrixLinearNs2372.PolynomialRingsNs642

theorem MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_2750 : MatrixLinearNs2372.coefficientNorm → MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.IsAbsMemPred16 → MatrixLinearNs2372.IsAbsExistsPred124 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.F.PolynomialRingsNs1298 → MatrixLinearNs2372.IsFinrankExistsPred106 → MatrixLinearNs2372.MatrixLinearNs2180 → MatrixLinearNs2372.IsAbsIffPred14 → MatrixLinearNs2372.IsMatrixLinearEqPred1230 := by
  intro val_fld_5668 hL2 _ val_fld_4274 val_fld_5648 h_step_hyp_62950 h_step_hyp_40232 hA2 h_step_hyp_42964 h_mvpoly_poly_eq_hyp_2 val_fld_5780 val_fld_2864 h_eq_hyp_1492 g M 𝒯 hl h_step_hyp_49662
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_step_hyp_26672, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, h_inj_hyp_66, coeff_ne_zero_of_val_lem, -, h_step_hyp_10712, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have h_step_hyp_34536 : ∀ 𝔥 : Lie g, IsAbsExistsPred6 𝔥 ⊆ absDef_314 g := fun _ _ hx => hx.1
  have h_step_hyp_50860 : ∀ 𝔥 : Lie g, F.IsMvpolyPolySubmoduleEqZeroPred (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) F.AlgebraicNumbers (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)) := by
    intro 𝔥
    refine (h_mvpoly_poly_eq_hyp_2 (ArtinGaloisNs1088 g) (MatrixLinearNs1568 g M) (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M)).2 F.AlgebraicNumbers _ {x ∈ abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥) | CombinatoricsGraphNs366 x}
      (fun x hx => hx.1) (fun x hx => ⟨coeff_ne_zero_of_val_lem x hx.2.1, fun c₀ c => (val_fld_2864 g M hM h_step_hyp_49662).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨h_step_hyp_29622, h_step_hyp_14174, hdom⟩ := (val_fld_4274 g τ').1 𝔥 hτ'
    have h_mem_hyp_2968 := h_step_hyp_62950 g h_step_hyp_29622 τ' h_step_hyp_14174
    rw [hdom] at h_mem_hyp_2968
    have hact : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 x)) P) (absDef_314 g) := by
      rw [hact]
      exact (MatrixLinearNs2372.PolynomialRingsNs642.cont_eq_of_mvpoly_poly_lem_4 hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have IsConvexMeasureExistsPred82 : {x ∈ IsAbsExistsPred6 𝔥 | CombinatoricsGraphNs366 x} ⊆ absDef_314 g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (h_step_hyp_34536 𝔥 hτ')).mono IsConvexMeasureExistsPred82) h_mem_hyp_2968
    have hsub : (fun x => eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (arithmeticAction γ.1 x)) P) '' {x ∈ IsAbsExistsPred6 𝔥 | CombinatoricsGraphNs366 x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, h_step_hyp_22698⟩, rfl⟩
      refine hf (arithmeticAction γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((val_fld_5648 g _ (h2 γ).1).2.1 x hx.1).2.2 h_step_hyp_22698
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, h_step_hyp_15398⟩ := ((val_fld_5668 g).2.2.2 : (absDef_314 g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((val_fld_4274 g τ₀).2.2.2 h_step_hyp_15398).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, h_step_hyp_15398⟩, ?_⟩
    rw [hdom]
    exact (h_step_hyp_10712 _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, h_step_hyp_15398⟩, rfl⟩
    refine ⟨?_, h_step_hyp_50860 𝔥⟩
    obtain ⟨h_step_hyp_41076, h_step_hyp_14174, hdom⟩ := (val_fld_4274 g τ₀).1 𝔥 h_step_hyp_15398
    obtain ⟨h_step_hyp_57932, hws, -⟩ := (val_fld_4274 g τ₀).2.1 h_step_hyp_41076 h_step_hyp_14174
    have h := ((h_step_hyp_42964 g M 𝒯 hl).1 h_step_hyp_41076 τ₀ h_step_hyp_57932).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((h_eq_hyp_1492 g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, h_step_hyp_1004, hconj⟩ := (val_fld_2864 g M hM h_step_hyp_49662).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (artinGaloisDef_872 M) (matrixLinearDef_428 M p') = dim (artinGaloisDef_872 M) (matrixLinearDef_428 M p)
    rw [((h_eq_hyp_1492 g M 𝒯 hl).2.2 p' h_step_hyp_1004.tgt).2.1, ((h_eq_hyp_1492 g M 𝒯 hl).2.2 p hp).2.1]
    exact (val_fld_5780 g σ p p' u h_step_hyp_1004).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := h_inj_hyp_66
    let T : Lie g → IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M → Set (Set (ArtinGaloisNs1088 g)) := fun 𝔩 q =>
      {S | ∃ ρ : IsMultiplicativeSpectrumPoint g, (QuotientGroup.mk ρ : IsMultiplicativeSpectrumPoint g ⧸ artin_galois_exists_of_submodule_lem g M) = q ∧ S = arithmeticAction ρ.1 '' abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', h_le_hyp_10960, rfl⟩
      exact MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_5004 hL2 (hρ.trans h_le_hyp_10960.symm) (h_step_hyp_34536 𝔩)
    refine ((h_step_hyp_40232 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, h_step_hyp_14174, h_eq_hyp_1110, rfl⟩
    obtain ⟨γ, hγ⟩ := h_step_hyp_26672 τ h_step_hyp_14174.1
    have hα := (h2 γ).1
    obtain ⟨h_step_hyp_41076, h_mem_hyp_1386⟩ := (val_fld_5648 g _ hα).1 𝔥
    obtain ⟨-, h_step_hyp_35804, hτ⟩ := (val_fld_5648 g _ hα).2.2 𝔥 h_step_hyp_41076 h_mem_hyp_1386
    obtain ⟨-, -, h_eq_hyp_8330, h_step_hyp_13994, -⟩ := hτ τ h_step_hyp_14174.1
    have h_eq_hyp_8330 := h_eq_hyp_8330 h_step_hyp_14174
    obtain ⟨h_step_hyp_33286, h_step_hyp_1536, -⟩ := (val_fld_4274 g _).2.1 h_step_hyp_41076 h_eq_hyp_8330
    have hws := ((val_fld_4274 g τ).2.1 𝔥 h_step_hyp_14174).2.1
    have hact : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext (h1 γ.1)
    have h_step_hyp_43680 : IsAbsExistsPred6 h_step_hyp_41076 = arithmeticAction γ.1 '' IsAbsExistsPred6 𝔥 := by rw [h_step_hyp_1536, ← h_step_hyp_13994, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨h_step_hyp_41076, ⟨h_step_hyp_35804 γ rfl N h_eq_hyp_1110, _, by rw [← h1]; exact hγ, h_step_hyp_33286⟩, _, γ⁻¹, rfl, ?_⟩
    rw [h_step_hyp_43680]
    exact MatrixLinearNs2372.PolynomialRingsNs642.polynomial_rings_eq_lem_6546 hL2 hnormal γ (h_step_hyp_34536 𝔥)
