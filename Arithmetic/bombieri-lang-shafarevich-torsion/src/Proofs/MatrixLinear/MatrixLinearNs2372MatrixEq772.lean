import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearExists
import Proofs.MatrixLinear.MatrixLinearNs2372ExpNormAbs
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem matrix_eq_lem_772 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem matrix_eq_lem_1702 : combinatoricsGraphDef_32 (1 : AbelianHeightsNs14 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem matrix_linear_eq_lem_13704 (hL2 : ArtinGaloisNs94) (γ δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (γ * δ).1 τ = arithmeticAction γ.1 (arithmeticAction δ.1 τ) := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, matrix_eq_lem_772]
  exact ((hQ _ (mvpoly_poly_submodule_exists_lem_6 δ).1).2 τ hτ).2.2 _ (mvpoly_poly_submodule_exists_lem_6 γ).1

private theorem polynomial_rings_mem_lem_82 (hL2 : ArtinGaloisNs94) (τ : ArtinGaloisNs1088 g) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint g).1 τ = τ := by
  obtain ⟨hact, -, matrix_linear_le_lem_796, -⟩ := hL2 g
  rw [hact, show (1 : IsMultiplicativeSpectrumPoint g).1 = 1 from rfl, matrix_eq_lem_1702]
  exact (matrix_linear_le_lem_796 τ).1

private theorem matrix_linear_subset_lem_24 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {X Y : Set (ArtinGaloisNs1088 g)} (h : X ⊆ Y) : abelian_heights_le_lem_94 Γ X ⊆ abelian_heights_le_lem_94 Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem matrix_linear_eq_lem_5742 (hL2 : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} (hΓ : Γ.Normal) (γ : IsMultiplicativeSpectrumPoint g)
    {X : Set (ArtinGaloisNs1088 g)} (hX : X ⊆ absDef_314 g) : arithmeticAction γ.1 '' abelian_heights_le_lem_94 Γ X = abelian_heights_le_lem_94 Γ (arithmeticAction γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, arithmeticAction γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← matrix_linear_eq_lem_13704 hL2 γ s (hX hx), ← matrix_linear_eq_lem_13704 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨arithmeticAction (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← matrix_linear_eq_lem_13704 hL2 γ _ (hX hx), ← matrix_linear_eq_lem_13704 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem matrix_linear_eq_lem_12676 (hL2 : ArtinGaloisNs94) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {s : IsMultiplicativeSpectrumPoint g} (hs : s ∈ Γ)
    {X : Set (ArtinGaloisNs1088 g)} (hX : X ⊆ absDef_314 g) : abelian_heights_le_lem_94 Γ (arithmeticAction s.1 '' X) = abelian_heights_le_lem_94 Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (matrix_linear_eq_lem_13704 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), arithmeticAction s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← matrix_linear_eq_lem_13704 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem matrix_linear_le_lem_526 (𝔥 : Lie g) : IsAbsExistsPred6 𝔥 ⊆ absDef_314 g := fun _ hx => hx.1

private theorem submodule_le_lem_52 {𝔥 h_step_hyp_41076 : Lie g} (h : 𝔥 ≤ h_step_hyp_41076) : matrixLinearDef_666 𝔥 ≤ matrixLinearDef_666 h_step_hyp_41076 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem matrix_linear_iff_lem_334 {𝔥 h_step_hyp_41076 : Lie g} (h : 𝔥 ≤ h_step_hyp_41076) : IsAbsExistsPred6 𝔥 ⊆ IsAbsExistsPred6 h_step_hyp_41076 :=
  fun _ ⟨hτ, J, matrix_eq_zero_lem_168, hc⟩ => ⟨hτ, J, submodule_le_lem_52 h matrix_eq_zero_lem_168, hc⟩

private theorem matrix_linear_eq_lem_13186 {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {S : Set (ArtinGaloisNs1088 g)} :
    WittSubspaceNs904 Γ S ↔ ∃ 𝔥 : Lie g, (IsAbsExistsPred6 𝔥).Nonempty ∧ S = abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 𝔥) :=
  Iff.rfl

private theorem matrix_linear_eq_lem_1310 (hL2 : ArtinGaloisNs94) (val_fld_4274 : ArtinGaloisNs2432) (val_fld_5648 : PolynomialRingsNs2336) (γ : IsMultiplicativeSpectrumPoint g) {𝔥 : Lie g}
    {τ : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ) : ∃ h_step_hyp_41076 : Lie g, ConvexMeasureNs1540 h_step_hyp_41076 (arithmeticAction γ.1 τ) ∧ arithmeticAction γ.1 '' IsAbsExistsPred6 𝔥 = IsAbsExistsPred6 h_step_hyp_41076 ∧
      ∀ N, SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N := by
  obtain ⟨hact, mvpoly_poly_submodule_exists_lem_6, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := val_fld_5648 g _ (mvpoly_poly_submodule_exists_lem_6 γ).1
  obtain ⟨h_step_hyp_41076, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 h_step_hyp_41076 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨h_step_hyp_41076, hadm h, ?_, hden γ rfl⟩
  rw [((val_fld_4274 g τ).2.1 𝔥 h).2.1, ((val_fld_4274 g _).2.1 h_step_hyp_41076 (hadm h)).2.1, hws]

private theorem matrix_linear_eq_lem_1362 (hL2 : ArtinGaloisNs94) (val_fld_4274 : ArtinGaloisNs2432) (val_fld_5648 : PolynomialRingsNs2336) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}
    {𝔥 : Lie g} {τ₀ p : ArtinGaloisNs1088 g} (h : ConvexMeasureNs1540 𝔥 τ₀) (hp : p ∈ abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 𝔥)) :
    ∃ h_step_hyp_41076 : Lie g, ConvexMeasureNs1540 h_step_hyp_41076 p ∧ abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 𝔥) = abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 h_step_hyp_41076) ∧
      ∀ N, SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N → SchemesCurvesNs30 (h_step_hyp_41076 : Set (AbelianHeightsNs14 g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_step_hyp_41076, h', h_step_hyp_6472, hden⟩ :=
    matrix_linear_eq_lem_1310 hL2 val_fld_4274 val_fld_5648 s ((((val_fld_4274 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨h_step_hyp_41076, h', ?_, hden⟩
  rw [← h_step_hyp_6472, matrix_linear_eq_lem_12676 hL2 hs (matrix_linear_le_lem_526 𝔥)]

private theorem matrix_linear_eq_lem_12282 (hL2 : ArtinGaloisNs94) (val_fld_4274 : ArtinGaloisNs2432) (val_fld_5648 : PolynomialRingsNs2336) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}
    {S : Set (ArtinGaloisNs1088 g)} (hS : WittSubspaceNs904 Γ S) {p : ArtinGaloisNs1088 g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, ConvexMeasureNs1540 𝔥 p ∧ S = abelian_heights_le_lem_94 Γ (IsAbsExistsPred6 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := matrix_linear_eq_lem_13186.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_step_hyp_13098, h₁, e⟩ := (val_fld_4274 g τ).1 𝔥 hτ
  obtain ⟨h_step_hyp_41076, h', he, -⟩ := matrix_linear_eq_lem_1362 hL2 val_fld_4274 val_fld_5648 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨h_step_hyp_41076, h', by rw [← he, e]⟩

end MatrixLinearNs2372

open MatrixLinearNs2372 in
theorem MatrixLinearNs2372.PolynomialRingsNs642.matrix_linear_eq_lem_682 : MatrixLinearNs2372.ArtinGaloisNs94 → MatrixLinearNs2372.ConvexMeasureNs386 → MatrixLinearNs2372.MatrixLinearNs2856 → MatrixLinearNs2372.ArtinGaloisNs2432 → MatrixLinearNs2372.PolynomialRingsNs2336 → MatrixLinearNs2372.MatrixLinearNs2 → MatrixLinearNs2372.IsMatrixLinearEqZeroPred42 → MatrixLinearNs2372.IsAbsIffPred14 := by
  intro hL2 val_fld_1586 val_fld_5750 val_fld_4274 val_fld_5648 hA2 h_step_hyp_61570 g M 𝒯 hl
  have hΓ : (artin_galois_exists_of_submodule_lem g M).Normal := (hA2 g M 𝒯 hl).2.1
  have h_step_hyp_42964 : IsMatrixLinearEqPred1004 g M := (h_step_hyp_61570 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g}, ConvexMeasureNs1540 𝔥 τ → IsAbsExistsPred6 𝔥 = submoduleAbsDef 𝔥 τ :=
    fun h => ((val_fld_4274 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g}, ConvexMeasureNs1540 𝔥 τ → τ ∈ IsAbsExistsPred6 𝔥 :=
    fun h => (((val_fld_4274 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g}, ConvexMeasureNs1540 𝔥 τ →
      dim (artinGaloisDef_872 M) (abelian_heights_le_lem_94 (artin_galois_exists_of_submodule_lem g M) (IsAbsExistsPred6 𝔥)) = finrankDef_12 𝔥 τ := fun h => by
    rw [hdom h]
    exact (h_step_hyp_42964 _ _ ((val_fld_4274 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := matrix_linear_eq_lem_13186.1 hS
    obtain ⟨h_step_hyp_13098, h₁, e⟩ := (val_fld_4274 g τ).1 𝔥 hτ
    exact ⟨h_step_hyp_13098, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact matrix_linear_eq_lem_13186.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := matrix_linear_eq_lem_13186.1 hS
    obtain ⟨h_step_hyp_13098, h₁, e⟩ := (val_fld_4274 g τ).1 𝔥 hτ
    obtain ⟨h_step_hyp_41478, h₂, h_step_hyp_6472, -⟩ := matrix_linear_eq_lem_1310 hL2 val_fld_4274 val_fld_5648 γ h₁
    refine matrix_linear_eq_lem_13186.2 ⟨h_step_hyp_41478, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, matrix_linear_eq_lem_5742 hL2 hΓ γ (matrix_linear_le_lem_526 h_step_hyp_13098), h_step_hyp_6472]
  · have hmt : ConvexMeasureNs1540 (submoduleDef_14 p) p := ((val_fld_1586 g).2.2.2.2 p hp).1
    have h_eq_hyp_4524 : ∀ 𝔥 : Lie g, ConvexMeasureNs1540 𝔥 p → submoduleDef_14 p ≤ 𝔥 := fun 𝔥 h => ((val_fld_1586 g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ matrixLinearDef_428 M p := ⟨1, (artin_galois_exists_of_submodule_lem g M).one_mem, p, hmem hmt, (polynomial_rings_mem_lem_82 hL2 p).symm⟩
    have h_step_hyp_34806 : dim (artinGaloisDef_872 M) (matrixLinearDef_428 M p) = sd p := hdim hmt
    refine ⟨⟨⟨matrix_linear_eq_lem_13186.2 ⟨submoduleDef_14 p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, h_step_hyp_34806, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, h_step_hyp_15334⟩
      obtain ⟨𝔥, h, rfl⟩ := matrix_linear_eq_lem_12282 hL2 val_fld_4274 val_fld_5648 hS h_step_hyp_15334
      exact matrix_linear_subset_lem_24 (matrix_linear_iff_lem_334 (h_eq_hyp_4524 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨h_step_hyp_41076, h', he, hden⟩ := matrix_linear_eq_lem_1362 hL2 val_fld_4274 val_fld_5648 h hpS
      refine ⟨h_step_hyp_41076, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, h_step_hyp_34806]
    · rintro ⟨𝔥, h, h_finrank_le_hyp_74, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : submoduleAbsDef (submoduleDef_14 p) p = submoduleAbsDef 𝔥 p :=
        (((val_fld_5750 g (submoduleDef_14 p) p ((val_fld_4274 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((val_fld_4274 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, submodule_le_lem_52 (h_eq_hyp_4524 𝔥 h) hτ.2⟩)).2 h_finrank_le_hyp_74.le
      show abelian_heights_le_lem_94 _ (IsAbsExistsPred6 (submoduleDef_14 p)) = _
      rw [hdom hmt, hws, ← hdom h]
