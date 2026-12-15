module
public import Proofs.ArtinGalois.CoreArithmeticNs3132MvpolyPolyLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3132AbelianHeights178
public import Proofs.MatrixLinear.CoreArithmeticNs3132Le270
public import Proofs.CoreArithmetic.CoreArithmeticNs3132CoreArithmetic2906
public import Proofs.CoreArithmetic.CoreArithmeticNs3132PolynomialRingsNe

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
open AbcStatement NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer
  Arithmetic2.V.SchemeSetting SchemesCurvesPointsNs

variable {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ}

private theorem core_arithmetic_mem_lem_384 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : CoreArithmeticNs62 K F} {g : ℕ} (hz : IsWittSubspaceMemPred14 (G g) y z) {a b : K} (ha : AlgOfSize g y a)
    (hb : AlgOfSize g y b) (ha0 : a ≠ 0) (polynomial_rings_eq_lem_496 : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨h_le_hyp_12114, -, -, -⟩ := polynomial_rings_ne_zero_lem_4 hG hS hy hz ha ha0
  obtain ⟨-, h_mvpoly_poly_mem_hyp_4, hbv, -⟩ := polynomial_rings_ne_zero_lem_4 hG hS hy hz hb polynomial_rings_eq_lem_496
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem h_le_hyp_12114 h_mvpoly_poly_mem_hyp_4, by rw [artin_galois_mem_lem_24 z h_le_hyp_12114 h_mvpoly_poly_mem_hyp_4, hbv, div_eq_mul_inv]⟩

private theorem core_arithmetic_le_lem_3944 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (g : ℕ) :
    g ≤ coreArithmeticDef_2906 G g ∧ G (G g) ≤ coreArithmeticDef_2906 G g ∧ G (G (G g)) ≤ coreArithmeticDef_2906 G g ∧
      G g ≤ G (coreArithmeticDef_2906 G g) := by
  obtain ⟨h1, h2, -⟩ := abelian_heights_le_lem_248 hG (fun _ _ => 0) g 0
  have h3 := combinatorics_graph_le_lem_1332 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem core_arithmetic_prop_lem_1828 (h_le_hyp_3118 : SchemesCurvesNs884) (hFE : InjStruct16) (hCF : SchemesCurvesStruct44)
    {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_ne_zero_hyp_1504 : IsValExistsPred54 G) {g : ℕ}
    (𝒜 : V.MatrixLinearNs52 q s) (h𝒜 : 𝒜.PolynomialRingsNs10 g) (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0) {K : V.SchemesCurvesNs8} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ)) (hφ : AlgOfSize g 𝒜.τ φ)
    (hκ : 𝒜.MvpolyPolyStruct58 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : CoreArithmeticNs62 V.K F) (hz : IsWittSubspaceMemPred14 (G (coreArithmeticDef_2906 G g)) 𝒜.τ z) (w : Place F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorial_2 (coreArithmeticDef_2906 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (G (coreArithmeticDef_2906 G g)) 𝒜.τ (u l)) ∧
      (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u))) - IsAbelianHeightsExistsPred190 w (z.val ∘ u) +
          Real.log (w.bound (factorial_2 (G (coreArithmeticDef_2906 G g)))) := by
  obtain ⟨hg1, h_step_hyp_40434, -, h_le_hyp_724⟩ := core_arithmetic_le_lem_3944 hG g
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_le_hyp_5262 : κ ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hκ.1
  have hsize : AlgOfSize (G (G g)) 𝒜.τ (κ / φ) :=
    (core_arithmetic_prop_lem_2888 hG hS 𝒜.independent hκ.2 hφ hφ).1
  have zmodDef_48 :=
    (core_arithmetic_mem_lem_384 hG hS 𝒜.independent (core_arithmetic_prop_lem_2374 h_le_hyp_724 hz) hκ.2 hφ h_le_hyp_5262 h_ne_zero_hyp_34).2
  obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ :=
    h_ne_zero_hyp_1504 (coreArithmeticDef_2906 G g) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) s (𝒜.t i) (κ / φ)
    (artin_galois_prop_lem_1386 h𝒜 (abelian_heights_le_lem_248 hG (fun _ _ => 0) g 0).1 deriv_sum_eq_of_coeff_lem)
    (artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => artin_galois_prop_lem_3028 hg1 (h𝒜.2 i j))
    (artin_galois_prop_lem_3028 h_step_hyp_40434 hsize)
    (fun O hO => val_le_lem_270 hFE h_le_hyp_3118 hCF 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12 hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, matrix_eq_zero_lem_168, ?_⟩
  rw [← zmodDef_48]
  exact hle

theorem core_arithmetic_prop_lem_1308 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hS : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_mem_hyp_258 : IsAbelianHeightsExistsPred206 G)
    (h_mem_hyp_3406 : ArtinGaloisStruct518 G) {g : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (h𝒜 : 𝒜.PolynomialRingsNs10 g)
    (deriv_sum_eq_of_coeff_lem : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (diff_deriv_eq_lem_12 : ∀ a b, deriv_sum_eq_of_coeff_lem b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.SchemesCurvesNs8} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.IsSchemesCurvesIffPred46 (φ • finrankSubmoduleMatrixDef 𝒜.τ))
    (hφ : AlgOfSize g 𝒜.τ φ) (hκ : 𝒜.MvpolyPolyStruct58 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.IsClosedExistsPred2)
    (hh : 𝒜.MvpolyPolyStruct58 g D i h) {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 V.K F)
    (hz : IsWittSubspaceMemPred14 (G (coreArithmeticDef_2906 G g)) 𝒜.τ z) (w : Place F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (factorial_2 (coreArithmeticDef_2906 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, AlgOfSize (coreArithmeticDef_2906 G g) 𝒜.τ (u l)) ∧
      (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem).matrixDetDef_90 u))) +
          Real.log (w.bound (factorial_2 (G (coreArithmeticDef_2906 G g)))) := by
  obtain ⟨hg1, h_step_hyp_40434, h_step_hyp_54206, h_le_hyp_724⟩ := core_arithmetic_le_lem_3944 hG g
  have h_ne_zero_hyp_34 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have h_le_hyp_5262 : κ ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hκ.1
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := polynomial_rings_ne_zero_lem_36 hU hh.1
  have h_mem_hyp_4080 := core_arithmetic_prop_lem_2374 h_le_hyp_724 hz
  have hsize : AlgOfSize (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (core_arithmetic_prop_lem_2888 hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨h_mem_hyp_18, hq⟩ := core_arithmetic_mem_lem_384 hG hS 𝒜.independent h_mem_hyp_4080 hκ.2 hφ h_le_hyp_5262 h_ne_zero_hyp_34
  obtain ⟨abelianHeightsDef_168, -, -, -⟩ := polynomial_rings_ne_zero_lem_4 hG hS 𝒜.independent h_mem_hyp_4080 hh.2 infPlaceFinPlaceDiscrDef
  have zmodDef_48 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [artin_galois_mem_lem_24 z h_mem_hyp_18 abelianHeightsDef_168, hq]
  have hfr : AbelianHeightsConstantsNs (coreArithmeticDef_2906 G g) 𝒜.τ deriv_sum_eq_of_coeff_lem (𝒜.t i) (κ / φ * h) :=
    core_arithmetic_prop_lem_2228 (by have := combinatorics_graph_le_lem_1332 hG (G g); omega)
      (h_mem_hyp_258 g k V q s 𝒜 deriv_sum_eq_of_coeff_lem K D φ κ h i h𝒜 diff_deriv_eq_lem_12 hU hK hκ.1 hD hh)
  obtain ⟨u, hu, matrix_eq_zero_lem_168, hle⟩ :=
    h_mem_hyp_3406 (coreArithmeticDef_2906 G g) (artinGaloisDef_544 𝒜 deriv_sum_eq_of_coeff_lem) (artinGaloisDef_470 𝒜) s (𝒜.t i) (κ / φ * h)
    (artin_galois_prop_lem_1386 h𝒜 (abelian_heights_le_lem_248 hG (fun _ _ => 0) g 0).1 deriv_sum_eq_of_coeff_lem)
    (artin_galois_prop_lem_1360 𝒜 deriv_sum_eq_of_coeff_lem diff_deriv_eq_lem_12)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => artin_galois_prop_lem_3028 hg1 (h𝒜.2 i j))
    (artin_galois_prop_lem_3028 h_step_hyp_54206 hsize) hfr F z w hz hb
  refine ⟨u, hu, matrix_eq_zero_lem_168, ?_⟩
  rw [← zmodDef_48]
  exact hle

end Arithmetic2.CompleteVarieties.CoreArithmeticNs3132
