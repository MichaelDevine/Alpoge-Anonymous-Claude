import Proofs.MatrixLinear.OptimalSubvarietiesSubmoduleCardAbs
import Proofs.MatrixLinear.MatrixLinearNs1698ArtinGaloisNs636
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsExists
import Proofs.CoreArithmetic.MatrixLinearNs1854CoreArithmeticExists
import Proofs.MatrixLinear.GSubmoduleAbsExists

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_prop_lem_936 (F : MatrixLinearNs718) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3346 : PolynomialRingsNs1912) (combinatoricsGraphDef_88 : MatrixLinearNs1698.coreArithmeticDef_964) (ms : IsSubmoduleAbsIffPred2) (artin_galois_eq_lem_4184 : MatrixLinearNs1854.IsCoreArithmeticExistsPred248) (polyIdealPrimeDef : IsSubmoduleAbsExistsPred40) (artin_galois_le_lem_820 : CoreArithmeticNs1418.IsAbelianHeightsLePred70) (matrix_linear_eq_lem_11546 : SubmoduleCardAbsStruct) :
    IsSubmoduleExistsPred20 := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := combinatoricsGraphDef_88 g R₀ hR hg
  have WittSubspaceNs1172 := hR.E 1
  have g2 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR hg hg
  have r2 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR hr hr
  have matrix_linear_mem_lem_1776 := ArtinGaloisNs298.R.card_le_lem_1100 (WittSubspaceNs1172.E 1) (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 WittSubspaceNs1172 g2 r2)
  have matrix_linear_ne_zero_lem_38 := ArtinGaloisNs298.R.card_le_lem_1100 WittSubspaceNs1172 g2
  have matrix_linear_mem_lem_616 := ArtinGaloisNs298.R.card_abs_eq_zero_lem_2 WittSubspaceNs1172 (ArtinGaloisNs298.R.card_abs_eq_zero_lem_10 hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ WittSubspaceNs1172 g2 r2 c1
  obtain ⟨e₂, b₂, artin_galois_eq_lem_4184⟩ := artin_galois_eq_lem_4184 _ c c0 _ WittSubspaceNs1172 g2 c1
  obtain ⟨e₃, b₃, polyIdealPrimeDef⟩ := polyIdealPrimeDef _ _ WittSubspaceNs1172 g2
  obtain ⟨e₄, b₄, matrix_linear_eq_lem_11546⟩ := matrix_linear_eq_lem_11546 _ _ ((WittSubspaceNs1172.E 1).E 1) matrix_linear_mem_lem_1776
  obtain ⟨C, h_le_hyp_11920, artin_galois_le_lem_820⟩ : ∃ C : ℕ, C ≤ CoreArithmeticNs1418.E 12 (CoreArithmeticNs1418.E 1 R₀) ∧ CoreArithmeticNs1418.MatrixLinearNs1524 (g + g) c C := ⟨_, le_rfl, artin_galois_le_lem_820 _ c _ WittSubspaceNs1172 g2 c0 c1⟩
  simp only [CoreArithmeticNs1418.abs_le_lem_1444] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 b₁ b₂ b₃ b₄ h_le_hyp_11920
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => matrix_linear_prop_lem_1750 F core_arithmetic_le_lem_6338 val_fld_3346 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ matrix_linear_exists_lem_470 combinatorics_graph_mem_lem_360 convexMeasureDef_126 le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (submodule_mem_lem_186 s2)⟩
  · refine CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 14) hR ?_)
    rw [IsMvpolyPolyCardExistsPred10, hW, hX]
    generalize Fintype.card (artinGaloisDef_1040 ((g + g) + (r + r)) × artinGaloisDef_1040 ((g + g) + (r + r))) = y₁, Fintype.card (artinGaloisDef_1040 (g + g) × artinGaloisDef_1040 (g + g)) = y₂,
      Fintype.card (artinGaloisDef_1040 (g + r)) = y₃ at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 matrix_linear_mem_lem_616 ⊢
    repeat' first | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.up (by with_reducible assumption) (by norm_num)) | exact CoreArithmeticNs1418.Le.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (by with_reducible assumption)) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (artin_galois_eq_lem_4184 𝔥 τ combinatorics_graph_mem_lem_360).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := polyIdealPrimeDef 𝔥 𝔫 τ N₀ combinatorics_graph_mem_lem_360 convexMeasureDef_126.1 le nz ((val_fld_3346 _ 𝔫 τ).2 convexMeasureDef_126).2.1 d0
    obtain ⟨v, vb, pj⟩ := artin_galois_le_lem_820 𝔫 τ N' matrix_linear_exists_lem_470 convexMeasureDef_126.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((matrix_linear_eq_lem_11546 ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end OptimalSubvarieties.MatrixLinearNs1842.G
