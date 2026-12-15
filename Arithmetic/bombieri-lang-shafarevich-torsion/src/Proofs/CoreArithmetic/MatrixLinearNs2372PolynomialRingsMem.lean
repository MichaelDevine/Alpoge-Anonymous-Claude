import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ConvexMeasureNs1494
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmetic472
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372CoreArithmeticNs3616
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearMatrix
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixLinearEqPart12

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem polynomial_rings_mem_lem_90 (hL2 : ArtinGaloisNs94) (γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction γ.1 τ ∈ absDef_314 g := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  rw [h₁]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).1

private theorem polynomial_rings_mem_lem_144 (hL2 : ArtinGaloisNs94) (δ γ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction (δ * γ).1 τ = arithmeticAction δ.1 (arithmeticAction γ.1 τ) := by
  obtain ⟨h₁, h₂, -, h₄⟩ := hL2 g
  have hmul : combinatoricsGraphDef_32 (δ * γ).1 = combinatoricsGraphDef_32 δ.1 * combinatoricsGraphDef_32 γ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [h₁, h₁, h₁, hmul]
  exact ((h₄ _ (h₂ γ).1).2 τ hτ).2.2 _ (h₂ δ).1

private theorem core_arithmetic_eq_lem_17706 (hL2 : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) :
    arithmeticAction δ⁻¹.1 (arithmeticAction δ.1 τ) = τ := by
  obtain ⟨h₁, -, h₃, -⟩ := hL2 g
  rw [← polynomial_rings_mem_lem_144 hL2 _ _ hτ, inv_mul_cancel, h₁]
  have matrix_linear_le_lem_796 : combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [matrix_linear_le_lem_796]
  exact (h₃ τ).1

private theorem core_arithmetic_eq_lem_17514 (hL2 : ArtinGaloisNs94) (val_fld_5648 : PolynomialRingsNs2336) {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (hN : ArtinGaloisNs1668 𝔩 τ₀)
    (γ : IsMultiplicativeSpectrumPoint g) : ∃ h_step_hyp_27536 : Lie g, ArtinGaloisNs1668 h_step_hyp_27536 (arithmeticAction γ.1 τ₀) ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ = submoduleAbsDef h_step_hyp_27536 (arithmeticAction γ.1 τ₀) := by
  obtain ⟨h₁, h₂, -, -⟩ := hL2 g
  have hα := (h₂ γ).1
  obtain ⟨h_step_hyp_27536, hC⟩ := (val_fld_5648 g _ hα).1 𝔩
  have h := ((val_fld_5648 g _ hα).2.2 𝔩 h_step_hyp_27536 hC).2.2 τ₀ hN.1
  have hact : arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) := funext (h₁ γ.1)
  exact ⟨h_step_hyp_27536, hact ▸ h.1 hN, hact ▸ h.2.2.2.1⟩

private theorem core_arithmetic_finite_of_compact_lem (hL2 : ArtinGaloisNs94) (h_step_hyp_7288 : PolynomialRingsNs1328) (hW : IsAbsLtPred10) {𝔩 : Lie g} {τ₀ : ArtinGaloisNs1088 g}
    (hN : ArtinGaloisNs1668 𝔩 τ₀) (K : Set (ArtinGaloisNs1088 g)) (hK : K ⊆ absDef_314 g) (hKc : IsCompact K) :
    (IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) K).Finite := by
  obtain ⟨c, G, hc, hG⟩ := (h_step_hyp_7288 g).2.2.2.1 K hK hKc
  have hF := hW g c 𝔩 τ₀ hc hN
  refine (G.finite_toSet.biUnion fun δ _ => hF.image fun Z => arithmeticAction δ⁻¹.1 '' Z).subset ?_
  rintro Z ⟨⟨γ, rfl⟩, κ, h_step_hyp_30364, h_mem_hyp_1908⟩
  obtain ⟨δ, h_le_hyp_576, hδ⟩ := hG κ h_mem_hyp_1908
  have hcomp : arithmeticAction δ.1 '' (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀) = arithmeticAction (δ * γ).1 '' submoduleAbsDef 𝔩 τ₀ := by
    rw [Set.image_image]
    exact Set.image_congr fun τ hτ => (polynomial_rings_mem_lem_144 hL2 δ γ hτ.1).symm
  have h_step_hyp_26672 : arithmeticAction δ.1 '' (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀) ∈ IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) {τ | CombinatoricsGraphNs10 c τ} :=
    ⟨⟨δ * γ, hcomp⟩, arithmeticAction δ.1 κ, Set.mem_image_of_mem _ h_step_hyp_30364, hδ⟩
  have h_step_hyp_16948 : arithmeticAction δ⁻¹.1 '' (arithmeticAction δ.1 '' (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)) = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀ := by
    rw [Set.image_image]
    conv_rhs => rw [← Set.image_id (arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀)]
    refine Set.image_congr ?_
    rintro σ ⟨τ, hτ, rfl⟩
    exact core_arithmetic_eq_lem_17706 hL2 δ (polynomial_rings_mem_lem_90 hL2 γ hτ.1)
  exact Set.mem_biUnion (Finset.mem_coe.2 h_le_hyp_576) ⟨_, h_step_hyp_26672, h_step_hyp_16948⟩

theorem core_arithmetic_eq_lem_12172 : IsCompactExistsPred := by
  have hL2 := abelian_heights_eq_lem_1568
  have val_fld_5750 := matrix_linear_mem_lem_1424
  have val_fld_5648 := det_eq_lem_296
  have h_step_hyp_7288 := matrix_linear_eq_lem_7884
  have hW := matrix_linear_mem_lem_1972
  intro g 𝔩 τ₀ hN
  refine ⟨core_arithmetic_finite_of_compact_lem hL2 h_step_hyp_7288 hW hN, fun Γ => ?_⟩
  have sumDef_588 : ∀ (O K : Set (ArtinGaloisNs1088 g)), IsCompact K → K ⊆ absDef_314 g → O ∩ absDef_314 g ⊆ K →
      ∃ 𝒳 : Set (Set (ArtinGaloisNs1088 g)), 𝒳.Finite ∧ (∀ Z ∈ 𝒳, ∃ γ ∈ Γ, Z = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀) ∧
        O ∩ abelian_heights_le_lem_94 Γ (submoduleAbsDef 𝔩 τ₀) ⊆ ⋃₀ 𝒳 := by
    intro O K hKc hKs h_eq_hyp_3968
    refine ⟨{Z ∈ IsAbsExistsPred210 (submoduleAbsDef 𝔩 τ₀) K | ∃ γ ∈ Γ, Z = arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀},
      (core_arithmetic_finite_of_compact_lem hL2 h_step_hyp_7288 hW hN K hKs hKc).subset fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.1, fun Z IsConvexMeasureExistsPred82 => IsConvexMeasureExistsPred82.2, ?_⟩
    rintro σ ⟨h_mem_hyp_918, γ, hγ, τ, hτ, rfl⟩
    have hs : arithmeticAction γ.1 τ ∈ absDef_314 g := polynomial_rings_mem_lem_90 hL2 γ hτ.1
    exact ⟨arithmeticAction γ.1 '' submoduleAbsDef 𝔩 τ₀, ⟨⟨⟨γ, rfl⟩, arithmeticAction γ.1 τ, Set.mem_image_of_mem _ hτ, h_eq_hyp_3968 ⟨h_mem_hyp_918, hs⟩⟩,
      γ, hγ, rfl⟩, Set.mem_image_of_mem _ hτ⟩
  refine ⟨fun τ hτ polynomial_rings_eq_lem_148 => ?_, fun h_step_hyp_27536 τ' hN' hsub => ?_⟩
  · obtain ⟨O, K, hO, h_step_hyp_63080, hKc, hKs, h_eq_hyp_3968⟩ := (h_step_hyp_7288 g).2.2.2.2 τ hτ
    obtain ⟨𝒳, h_mem_hyp_1302, IsConvexMeasureExistsPred82, hcov⟩ := sumDef_588 O K hKc hKs h_eq_hyp_3968
    have h_step_hyp_48136 : τ ∈ closure (⋃₀ 𝒳) := closure_mono hcov (hO.inter_closure ⟨h_step_hyp_63080, polynomial_rings_eq_lem_148⟩)
    rw [h_mem_hyp_1302.closure_sUnion, Set.mem_iUnion₂] at h_step_hyp_48136
    obtain ⟨Z, h_step_hyp_61414, h_mem_hyp_2108⟩ := h_step_hyp_48136
    obtain ⟨γ, hγ, rfl⟩ := IsConvexMeasureExistsPred82 Z h_step_hyp_61414
    obtain ⟨h_step_hyp_51776, h_ne_zero_hyp_1820, heq⟩ := core_arithmetic_eq_lem_17514 hL2 val_fld_5648 hN γ
    rw [heq] at h_mem_hyp_2108
    have hmem := (val_fld_5750 g h_step_hyp_51776 _ h_ne_zero_hyp_1820).2.2.1 τ hτ h_mem_hyp_2108
    rw [← heq] at hmem
    obtain ⟨τ'', h_step_hyp_51768, rfl⟩ := hmem
    exact ⟨γ, hγ, τ'', h_step_hyp_51768, rfl⟩
  · obtain ⟨O, K, hO, h_step_hyp_63080, hKc, hKs, h_eq_hyp_3968⟩ := (h_step_hyp_7288 g).2.2.2.2 τ' hN'.1
    obtain ⟨𝒳, h_mem_hyp_1302, IsConvexMeasureExistsPred82, hcov⟩ := sumDef_588 O K hKc hKs h_eq_hyp_3968
    have hws : ∀ Z ∈ 𝒳, ∃ h_step_hyp_51776 τ'', ArtinGaloisNs1668 h_step_hyp_51776 τ'' ∧ Z = submoduleAbsDef h_step_hyp_51776 τ'' := by
      intro Z h_step_hyp_61414
      obtain ⟨γ, -, rfl⟩ := IsConvexMeasureExistsPred82 Z h_step_hyp_61414
      obtain ⟨h_step_hyp_51776, h_ne_zero_hyp_1820, heq⟩ := core_arithmetic_eq_lem_17514 hL2 val_fld_5648 hN γ
      exact ⟨h_step_hyp_51776, _, h_ne_zero_hyp_1820, heq⟩
    obtain ⟨Z, h_step_hyp_61414, h_step_hyp_41332⟩ := (val_fld_5750 g h_step_hyp_27536 τ' hN').2.2.2.2 O 𝒳 hO h_step_hyp_63080 h_mem_hyp_1302 hws
      fun σ hσ => hcov ⟨hσ.1, hsub hσ.2⟩
    obtain ⟨γ, hγ, rfl⟩ := IsConvexMeasureExistsPred82 Z h_step_hyp_61414
    exact ⟨γ, hγ, h_step_hyp_41332⟩

end MatrixLinearNs2372
