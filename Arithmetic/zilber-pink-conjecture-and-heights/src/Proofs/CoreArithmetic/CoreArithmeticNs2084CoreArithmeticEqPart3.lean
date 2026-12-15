import Proofs.CoreArithmetic.CoreArithmeticNs2084CoreArithmeticEq
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs2084CoreArithmeticEqPart2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.K CoreArithmeticNs1734.X SchemesCurvesNs592 IsLocalRing
open Lie (MatrixLinearNs34)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem Over)
open MatrixLinearNs1452 (G T)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p : ℕ} [Fact p.Prime]
theorem core_arithmetic_eq_lem_9204 {h_step_hyp_34174 : ℕ} {h_step_hyp_34014 : PureShimuraBounds.Y.CoreArithmeticNs2664} {Q : ∀ {n l : ℕ}, PolynomialRingsNs1684.ArtinGaloisNs1828 n l → ℕ → MatrixLinearNs1452.ArtinGaloisFramesNs l → Prop} (h : MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := h_step_hyp_34174) (Sₜ := h_step_hyp_34014) Q) : MatrixLinearNs1452.CoreArithmeticNs2060 (h_step_hyp_11836 := (Nat.mul 30 (Nat.add (PureShimuraBounds.Y.convex_measure_le_lem_54 1) h_step_hyp_34174))) (Sₜ := h_step_hyp_34014) fun H c _ => Q H c ⊥ :=
  fun n l H σ => (h n l H σ).core_arithmetic_eq_lem_240 fun _ h => ⟨h.1, fun _ => h.2 ⊥⟩
theorem core_arithmetic_eq_lem_7586 (k : CoreArithmeticNs1752 (h_step_hyp_11836 := (PureShimuraBounds.Y.convex_measure_le_lem_54 4)) (Sₜ := PureShimuraBounds.Y.CoreArithmeticNs2664.top) WittSubspaceNs754) (aut : MatrixLinearNs1452.IsCoreArithmeticIffPred38) (lang : MatrixLinearNs1452.IsIdealIffPred4) (measurableDef_2 : IsPolynomialRingsExistsPred420) (matrix_linear_eq_lem_2494 : IsPolynomialRingsExistsPred332) (core_arithmetic_eq_lem_17266 : IsPolynomialRingsExistsPred20) : IsPolynomialRingsExistsPred264 := PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3250.up ( ((core_arithmetic_eq_lem_6866 k aut).core_arithmetic_eq_lem_264
    ((core_arithmetic_exists_lem_334 (core_arithmetic_eq_lem_9204 lang)).core_arithmetic_eq_lem_264 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 measurableDef_2 (CoreArithmeticNs1752.core_arithmetic_eq_lem_264 matrix_linear_eq_lem_2494 core_arithmetic_eq_lem_17266)))).mono fun {D _ p _} e ⟨κ, ⟨_, l₁, lang⟩, ⟨F, f⟩, matrix_linear_eq_lem_2494, core_arithmetic_eq_lem_17266⟩ => by
  obtain ⟨-, θ, l, s, sl⟩ := matrix_linear_eq_lem_2494 F f
  have c1 := Nat.coprime_one_left p
  obtain ⟨a₀, m₀, h_poly_hyp_58, E₀, h_eq_hyp_7248⟩ := e.val_fld_2590.cover 1 _ c1 (core_arithmetic_eq_lem_7480 e)
  obtain ⟨g, hg, e₀⟩ := f.sum_eq_lem_2258 _ a₀ m₀ _ _ _ h_eq_hyp_7248
  have e₁ : g⁻¹ * E₀ = mvpolyPolyDef_574 e F := by rw [e₀, ← Matrix.mul_assoc, nonsing_inv_mul _ (core_arithmetic_le_lem_1128 (κ.poly_analytic_eq_lem.matrix_linear_prop_lem_1686 hg).1), Matrix.one_mul]
  obtain ⟨x₀, ε, t, ht, rfl, h_eq_hyp_7986, h_step_hyp_14492, e₂, hs⟩ := core_arithmetic_eq_lem_17266 1 c1 a₀ m₀ θ _ E₀ l h_poly_hyp_58 _ (polynomial_rings_mem_lem_516 κ.poly_analytic_eq_lem hg) h_eq_hyp_7248 (e₁ ▸ s)
  obtain ⟨P₀, hP⟩ := κ.matrix_linear_exists_lem_1400 m₀ κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 x₀
  obtain ⟨u, artinGaloisDef_260, matrix_linear_eq_lem_2250, du⟩ := hs P₀ hP
  have δ := (κ.convexMeasureDef_464 (.id _)).2
  have IsMvpolyPolyMatrixExistsPred32 : u ∈ T e.H ⊤ := tor δ artinGaloisDef_260.1 fun i j h => by_contra fun z => (s.2.2.2.2.1 _ _ z).ne_zero (sub_eq_zero.2 (mul_left_cancel₀ h (by
    simpa [sl, mul_comm] using congrFun₂ du i j)))
  obtain ⟨⟨_, -⟩, -, -, -, -, _, -⟩ := κ.coeff_nat_deg_sum_iff_lem.2 p e.toLoc
  have : IsAdicComplete (maximalIdeal e.W) e.W := κ.ideal_eq_lem_440 ▸ κ.matrix_linear_eq_lem_7568.2
  obtain ⟨h, hh, e₃⟩ := lang e.W e.artinGaloisDef_1360 p 1 (combinatorics_graph_prop_lem_2 (p := p)).two_le (linear_recurrence_exists_lem_90 κ.coeff_nat_deg_sum_iff_lem l₁ (.id _) fun _ => trivial) (κ.ideal_eq_lem_440 ▸ κ.ideal_mem_lem_64) (linear_recurrence_eq_lem_854 (Λ := ⊤)).1
    (fun i j z => by rw [card_eq_lem_558 (H := e.H) i j z]) _ (polynomial_rings_mem_lem_516 κ.convexMeasureDef_860 (MatrixLinearNs1452.matrix_linear_ne_zero_lem_222 IsMvpolyPolyMatrixExistsPred32))
  have absSumDef_22 := core_arithmetic_eq_lem_4420 κ.convexMeasureDef_860 hh
  obtain ⟨h, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 (tor δ absSumDef_22.1 fun i j z => sub_eq_zero.1 (absSumDef_22.2 i j z))
  have c₀ : ConvexMeasureCellNs6 e.artinGaloisDef_1360 P₀ (coeffDef_30 p e.H e.μ _) (diagonal h * ε) := matrix_eq_lem_252 matrix_linear_eq_lem_2250 (by
    obtain ⟨u, rfl⟩ := MatrixLinearNs1452.matrix_linear_exists_lem_568 IsMvpolyPolyMatrixExistsPred32
    rw [ConvexMeasureCellNs6, ← one_mul (Matrix.map _ _), ← e₃, mul_one, coeffDef_30, commute_diagonal _ u, ← mul_assoc, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 artinGaloisDef_260),
      commute_diagonal])
  have h_ne_zero_hyp_1068 := combinatorics_graph_eq_lem_5190 absSumDef_22.1 h_eq_hyp_7986.1
  have f₀ := matrix_linear_le_lem_816 (schemes_curves_eq_lem_3642 h) h_step_hyp_14492
  refine ⟨mvpolyPolyDef_574 e (diagonal h * ε) * E₀, ⟨F, _, mul_mem (tor (κ.convexMeasureDef_464 (IsDerivExistsPred14 e)).2 (matrix_exists_lem_160 absSumDef_22.1 (IsDerivExistsPred14 e)) (by
    rw [diagonal_map (map_zero _)]; exact card_eq_lem_558)) ht, f, by rw [matrix_eq_lem_114, e₂, ← e₁]; simp only [Matrix.mul_assoc]; rfl⟩,
    fun M matrixDef_390 a ha β ξ E ⟨d, cd, hβ⟩ o => ?_⟩
  obtain ⟨a₂, m₂, x₂, η₂, g₂, E₂, tensorLiouvilleDef_56, rfl, o₂⟩ := matrix_linear_exists_of_coprime_lem_4 ha (mul_assoc 3 M _).symm matrixDef_390 cd hβ (matrix_linear_mem_lem_128 h_eq_hyp_7248) o
  obtain ⟨a₁, m₁, x₁, η₁, g₁, ⟨E₁, u₁⟩, v₁, o₁⟩ := e.val_fld_2590.up _ _ core_arithmetic_le_lem_1308 (matrixDef_390.mul_left (cd.pow_left 2)) a₀ m₀ _ _ _ h_eq_hyp_7248
  obtain ⟨c, m, η, η', q, q', ζ, w₁, w₂, rfl, rfl, E', w⟩ := e.val_fld_2590.meet _ _ m₁ _ m₂ _ _ _ _ _ u₁ tensorLiouvilleDef_56
  have r₁ := mul_one (1 : CoreArithmeticNs1920 D.n ℚ) ▸ κ.comp core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 m₁ w₁ o₁
  have r₂ := mul_one β ▸ κ.comp core_arithmetic_le_lem_1308 core_arithmetic_le_lem_1308 m₂ w₂ o₂
  generalize Units.map _ g₁ * q = g₁ at r₁
  generalize Units.map _ g₂ * q' = g₂ at r₂
  obtain ⟨z, rfl⟩ := κ.matrix_linear_exists_lem_774 m m₀ r₁ v₁
  obtain rfl : z.comp (η.comp η₁) = x₀ := core_arithmetic_dvd_lem_90 v₁
  have i := inv_eq_right_inv g₂.mul_inv
  generalize diagonal h * ε = ε₀ at c₀ h_ne_zero_hyp_1068 f₀ ⊢
  refine ⟨z.comp (η'.comp η₂), ε₀ * g₁.1.map z * g₂⁻¹.1.map z, rfl, combinatorics_graph_eq_lem_5190 (combinatorics_graph_eq_lem_5190 h_ne_zero_hyp_1068 (polynomial_rings_prop_lem_392 (matrix_linear_eq_lem_2590 r₁) z).1)
    (polynomial_rings_prop_lem_392 (i ▸ linear_recurrence_eq_lem_872 (matrix_linear_eq_lem_2590 r₂)) z).1, matrix_linear_le_lem_816 (matrix_linear_le_lem_816 f₀ (IsCoreArithmeticEqPred1214 (matrix_linear_eq_lem_9084 r₁) z))
    (IsCoreArithmeticEqPred1214 (i ▸ det_eq_lem (matrix_linear_eq_lem_9084 r₂) (core_arithmetic_le_lem_1128 g₂.isUnit)) z), ?_, fun P hP' => ?_⟩
  · obtain ⟨E₃, s, t⟩ := matrix_linear_exists_lem_206 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 r₂ w
    rw [matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 s o, Matrix.mul_assoc, t, matrix_linear_eq_lem_12972 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 (matrix_linear_eq_lem_6796 κ.core_arithmetic_eq_lem_106 core_arithmetic_le_lem_1308 r₁ w) h_eq_hyp_7248]
    change _ * (mvpolyPolyDef_574 e (g₂.1.map z) * _) = _ * (mvpolyPolyDef_574 e (g₁.1.map z) * _)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrix_eq_lem_114, ← matrix_eq_lem_114, mul_assoc, matrix_linear_eq_lem_2140, mul_one]
  obtain ⟨Q, hQ⟩ := κ.matrix_linear_exists_lem_1400 m κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 z
  exact matrix_eq_lem_252 (matrix_eq_lem_2564 (matrix_eq_lem_1006 z) (κ.matrix_linear_eq_lem_13480 m κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 ha cd hβ r₂ hQ hP')) (matrix_eq_lem_252 (κ.matrix_linear_eq_lem_13480 m κ.matrix_linear_eq_lem_7568 κ.ideal_mem_lem_64 m₀ c1 complex_analytic_ne_zero_lem_18 r₁ hQ hP) c₀))
end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2084
