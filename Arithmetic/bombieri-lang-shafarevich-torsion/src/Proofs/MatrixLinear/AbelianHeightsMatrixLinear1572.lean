module
public import Proofs.CombinatoricsGraph.AbelianHeightsSum458
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinear666
public import Proofs.ConvexMeasure.AbelianHeightsAbsLe2414
public import Proofs.ArtinGalois.AbelianHeightsArtinGaloisMemPart2
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticNs422

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem matrix_linear_prop_lem_1572 {M d : ℕ} (hM : 0 < M) {G : combinatoricsGraphDef_64 g}
    (hG : G ∈ submoduleAbsDef_6 g M d) : ConvexMeasureNs942 ⊤ M G ∧ WittSubspaceNs1122 d G := by
  induction hG using Submodule.span_induction with
  | mem F hF =>
    exact ⟨(artin_galois_prop_lem_3078 hM (combinatorics_graph_le_lem_2118 g M hF.1)).mono le_top, hF.2⟩
  | zero =>
    exact ⟨by simpa using artin_galois_prop_lem_3114 (g := g) (L := ⊤) M (Subfield.zero_mem _),
      matrix_linear_eq_lem_8462 d⟩
  | add F G _ _ hF hG => exact ⟨hF.1.add hG.1, hF.2.add hG.2⟩
  | smul a F _ hF => exact ⟨hF.1.smul (Subfield.mem_top a), hF.2.smul a⟩

private theorem matrix_linear_prop_of_norm_lem_12 {g M : ℕ} {c C : ℝ} (hL : CoreArithmeticNs422 g c M) (val_fld_5594 : 0 ≤ C)
    (hC₁ : ∀ (H : combinatoricsGraphDef_64 g) (B e : ℕ) (S : ℝ) (x₀ : absDef_104 g), ConvexMeasureNs942 ⊤ M H →
      (∀ d m, sumDef_322 m < B → matrixLinearDef_1414 M d m H = 0) → x₀.1 none = 1 →
      CombinatoricsGraphNs200 c (matrixDef_182 x₀.1) → H.1 x₀ ≠ 0 →
      S / 2 * ‖fun a => (matrixSumMatrixDef_10 M a).1 x₀‖ ^ e ≤ ‖H.1 x₀‖ →
      (∀ (s : ℂ) (hs : sumDef_458 (fun p => x₀.1 (some p)) s ∈ absDef_104 g),
        ‖H.1 ⟨_, hs⟩‖ ≤ S * ‖fun a => (matrixSumMatrixDef_10 M a).1 ⟨_, hs⟩‖ ^ e) →
      (B : ℝ) ≤ C * (e + 1))
    (d : ℕ) (F : combinatoricsGraphDef_64 g) (hF : F ∈ submoduleAbsDef_6 g M d)
    (h_mem_hyp_1406 : ∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ submoduleAbsDef_6 g M d → Γ.matrixLinearDef_40 G = F →
      ∀ m, (sumDef_322 m : ℝ) ≤ C * (d + 1) → matrixLinearDef_1414 M d m G = 0) : F = 0 := by
  have hsup := norm_le_lem_600 hL
  have prop_fld_1538 : 0 < M := hL.nat_deg_exists_lem_2
  by_contra hF0
  obtain ⟨Γ, G, x₀, S, hG, hΓ, hx1, hS, h_ne_zero_hyp_1506, polynomial_rings_le_of_mvpoly_poly_lem_152, mvpoly_poly_ideal_exists_lem_42⟩ := hsup d F hF hF0
  obtain ⟨h_step_hyp_18622, h_eq_hyp_7670⟩ := matrix_linear_prop_lem_1572 prop_fld_1538 hG
  have hx : 0 ≤ C * ((d : ℝ) + 1) := mul_nonneg val_fld_5594 (by positivity)
  have h_step_hyp_40776 : ∀ d' m, sumDef_322 m < ((⌊C * ((d : ℝ) + 1)⌋₊ + 1 : ℕ) : ℤ) →
      matrixLinearDef_1414 M d' m G = 0 := by
    intro d' m hm
    rcases eq_or_ne d' d with rfl | hd
    · refine h_mem_hyp_1406 Γ G hG hΓ m ?_
      have hle : sumDef_322 m ≤ (⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) := by
        push_cast at hm
        omega
      calc (sumDef_322 m : ℝ) ≤ ((⌊C * ((d' : ℝ) + 1)⌋₊ : ℤ) : ℝ) := by exact_mod_cast hle
        _ = (⌊C * ((d' : ℝ) + 1)⌋₊ : ℝ) := by push_cast; rfl
        _ ≤ C * ((d' : ℝ) + 1) := Nat.floor_le hx
    · exact convex_measure_eq_zero_lem_248 prop_fld_1538 h_step_hyp_18622 h_eq_hyp_7670 hd m
  have hB := hC₁ G _ d S x₀ h_step_hyp_18622 h_step_hyp_40776 hx1 hS h_ne_zero_hyp_1506 polynomial_rings_le_of_mvpoly_poly_lem_152 fun s hs => mvpoly_poly_ideal_exists_lem_42 _
  have hlt := Nat.lt_floor_add_one (C * ((d : ℝ) + 1))
  push_cast at hB
  linarith

theorem matrix_linear_eq_zero_lem_818 {g M : ℕ} {c : ℝ} (hL : CoreArithmeticNs422 g c M) : ∃ C : ℝ,
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ submoduleAbsDef_6 g M d →
      (∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ submoduleAbsDef_6 g M d → Γ.matrixLinearDef_40 G = F →
        ∀ m, (sumDef_322 m : ℝ) ≤ C * (d + 1) → matrixLinearDef_1414 M d m G = 0) → F = 0 := by
  obtain ⟨C₁, hC₁⟩ := norm_ne_zero_lem_28 hL.core_arithmetic_lt_lem_192 hL.nat_deg_exists_lem_2 hL.core_arithmetic_eq_lem_1726
  refine ⟨max C₁ 0, matrix_linear_prop_of_norm_lem_12 hL (le_max_right _ _) fun H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42 => ?_⟩
  exact (hC₁ H B e S x₀ hH hB hx₀ hS coeff_ne_zero_of_val_lem polynomial_rings_le_of_mvpoly_poly_lem_152 mvpoly_poly_ideal_exists_lem_42).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem matrix_linear_eq_zero_lem_422 {g M : ℕ} (hL : CoreArithmeticNs422 g (1 / combinatoricsGraphDef_442 g) M) (d : ℕ) (F : combinatoricsGraphDef_64 g)
    (hF : F ∈ submoduleAbsDef_6 g M d)
    (h : ∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ submoduleAbsDef_6 g M d → Γ.matrixLinearDef_40 G = F →
      ∀ m, sumDef_322 m ≤ (IsLogAbsLePred g M : ℤ) * (d + 1) → matrixLinearDef_1414 M d m G = 0) : F = 0 :=
  matrix_linear_prop_of_norm_lem_12 hL (Nat.cast_nonneg _) (norm_ne_zero_lem_34 hL.nat_deg_exists_lem_2 hL.core_arithmetic_eq_lem_1726) d F hF
    fun Γ G hG hΓ m hm => h Γ G hG hΓ m (by exact_mod_cast hm)

theorem matrix_linear_eq_zero_lem_874 (h : IsMatrixLinearExistsPred10) (g : ℕ) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → 0 < M → 4 ∣ M → ∃ C : ℝ,
    ∀ (d : ℕ) (F : combinatoricsGraphDef_64 g), F ∈ submoduleAbsDef_6 g M d →
      (∀ (Γ : MatrixLinearNs1210 g M) (G : combinatoricsGraphDef_64 g), G ∈ submoduleAbsDef_6 g M d → Γ.matrixLinearDef_40 G = F →
        ∀ m, (sumDef_322 m : ℝ) ≤ C * (d + 1) → matrixLinearDef_1414 M d m G = 0) → F = 0 := by
  obtain ⟨c, M₀, hL⟩ := core_arithmetic_le_lem_1884 h g
  exact ⟨M₀, fun M hM prop_fld_1538 h4 => matrix_linear_eq_zero_lem_818 (hL M hM prop_fld_1538 h4)⟩

end Arithmetic2.AbelianHeights
