import Proofs.MatrixLinear.GMatrixLinear444
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_zero_lem_644 {R : Type} [CommRing R] {G : ℕ} (γ δ : IsMultiplicativeSpectrumPoint G) : complexAnalyticDef_136 R γ (complexAnalyticDef_30 R δ - 1) = complexAnalyticDef_30 R (γ * δ * γ⁻¹) - 1 := by
  rw [complexAnalyticDef_136, mul_sub, sub_mul, mul_one, core_arithmetic_eq_lem_23010, matrix_eq_lem_660, matrix_eq_lem_660]
theorem det_eq_lem_278 {R : Type} [CommRing R] {G : ℕ} {δ : IsMultiplicativeSpectrumPoint G} (h : (complexAnalyticDef_30 R δ - 1) * (complexAnalyticDef_30 R δ - 1) = 0) (y : AbelianHeightsNs14 G R) :
    2 • ((complexAnalyticDef_30 R δ - 1) * y - y * (complexAnalyticDef_30 R δ - 1)) = complexAnalyticDef_136 R δ y - complexAnalyticDef_136 R δ⁻¹ y ∧ 2 • (complexAnalyticDef_136 R δ y - y) =
      2 • ((complexAnalyticDef_30 R δ - 1) * y - y * (complexAnalyticDef_30 R δ - 1)) + ((complexAnalyticDef_30 R δ - 1) * ((complexAnalyticDef_30 R δ - 1) * y - y * (complexAnalyticDef_30 R δ - 1)) -
        ((complexAnalyticDef_30 R δ - 1) * y - y * (complexAnalyticDef_30 R δ - 1)) * (complexAnalyticDef_30 R δ - 1)) := by
  have e : complexAnalyticDef_30 R δ⁻¹ = 1 - (complexAnalyticDef_30 R δ - 1) := by
    linear_combination (norm := noncomm_ring) complexAnalyticDef_30 R δ⁻¹ * h - core_arithmetic_eq_lem_11396 (R := R) δ * (complexAnalyticDef_30 R δ - 1 - 1)
  rw [complexAnalyticDef_136, complexAnalyticDef_136, inv_inv, e]
  exact ⟨by noncomm_ring, by linear_combination (norm := noncomm_ring) -(h * y) - y * h⟩
theorem schemes_curves_exists_lem_146 {K V : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V] {U : Submodule K V} {x : V}
    (h : 2 • x ∈ U) : x ∈ U :=
  (U.smul_mem_iff (show ((2 : ℕ) : K) ≠ 0 by norm_num)).1 (by rwa [Nat.cast_smul_eq_nsmul])
theorem submodule_exists_lem_56 {K : Type} [Field K] [CharZero K] {G : ℕ} (δ : IsMultiplicativeSpectrumPoint G) : coreArithmeticDef_926 K (complexAnalyticDef_30 ℚ δ - 1) = complexAnalyticDef_30 K δ - 1 := by
  rw [matrix_eq_lem_770, matrix_eq_lem_2794, submodule_matrix_mem_lem_28]

theorem submodule_mem_lem_156 {G : Type} [Group G] {π : Bool → G →* IsMultiplicativeSpectrumPoint g} {𝒯} (D : ConvexMeasureNs1988 π 𝒯) (R : G)
    (h1 : ∀ γ, (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) * (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0)
    (h2 : ∀ γ, PolynomialRingsNs660 (complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1)) : ∃ 𝒰 : Lie g, 𝒰.toSubmodule =
      Submodule.span ℚ (Set.range fun γ => complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1) ∧ ∀ τ ∈ 𝒯, MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 (τ true) := by
  set U := Submodule.span ℚ (Set.range fun γ => complexAnalyticDef_30 ℚ (π true (γ * R * γ⁻¹)) - 1)
  have st : ∀ γ, ∀ y ∈ U, complexAnalyticDef_136 ℚ (π true γ) y ∈ U := fun γ =>
    Submodule.span_le (p := U.comap (⟨⟨complexAnalyticDef_136 ℚ (π true γ), matrix_linear_eq_lem_14118 _⟩, matrix_linear_eq_zero_lem_116 _⟩ : AbelianHeightsNs14 g ℚ →ₗ[ℚ] AbelianHeightsNs14 g ℚ)) |>.2 (by
      rintro _ ⟨δ, rfl⟩
      refine Submodule.subset_span ⟨γ * δ, ((matrix_linear_eq_zero_lem_644 _ _).trans ?_).symm⟩
      simp only [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc])
  let 𝒰 : Lie g := matrixLinearDef_438 (· ∈ U) (zero_mem _) (fun _ _ => add_mem) (fun c _ => U.smul_mem c) fun a b ha hb =>
    (Submodule.span_le (p := U.comap (LinearMap.mulRight ℚ b - LinearMap.mulLeft ℚ b))).2 (by
      rintro _ ⟨δ, rfl⟩
      have := sub_mem (st (δ * R * δ⁻¹) b hb) (st (δ * R * δ⁻¹)⁻¹ b hb)
      rw [map_inv, ← (det_eq_lem_278 (h1 δ) b).1] at this
      exact schemes_curves_exists_lem_146 (U := U) this) ha
  refine ⟨𝒰, rfl, fun τ hτ => ⟨D.mem τ hτ _, fun A hA => ?_, fun A hA => ?_⟩⟩
  · induction hA using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, rfl⟩ := hx; exact h2 γ
    | zero => exact tendsto_sum_mem_lem_12
    | add x y _ _ a b => exact combinatorics_graph_eq_of_tendsto_lem_4 a b
    | smul c x _ a => exact abelian_heights_mem_lem_122 c a
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := D.split true
    have linear_recurrence_eq_lem_486 := matrix_linear_ne_zero_lem_38 (matrixLinearDef_666 𝒰) (fun γ => matrix_linear_mem_lem_2134 (st γ)) τ hτ _ (submodule_mem_lem_302 hA)
    have linear_recurrence_eq_lem_500 : Z * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * Z = 0 := submodule_mem_of_matrix_lem_6 (LinearMap.mulLeft ℝ Z - LinearMap.mulRight ℝ Z) ⊥ (by
      rintro _ ⟨γ, rfl⟩
      have e := matrix_linear_mem_lem_1776 (γ * R * γ⁻¹)
      have e' := core_arithmetic_eq_lem_11396 (R := ℝ) (π true (γ * R * γ⁻¹))
      change Z * coreArithmeticDef_926 ℝ _ - coreArithmeticDef_926 ℝ _ * Z = 0
      rw [submodule_exists_lem_56]
      unfold complexAnalyticDef_136 at e
      generalize complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹))⁻¹ = b at *
      generalize complexAnalyticDef_30 ℝ (π true (γ * R * γ⁻¹)) = a at *
      linear_combination (norm := noncomm_ring) a * Z * e' - e * a) A hA
    convert linear_recurrence_eq_lem_486 using 1
    change _ * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * _ = _ * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * _
    linear_combination (norm := noncomm_ring) linear_recurrence_eq_lem_500

theorem matrix_linear_exists_of_submodule_lem_12 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) {a s : ArtinGaloisNs1088 g} {𝒰 𝔥 : Lie g} {S : Set (AbelianHeightsNs14 g ℚ)}
    (hS : 𝒰.toSubmodule = Submodule.span ℚ S) (sq : ∀ x ∈ S, x * x = 0) (sum_le_lem_288 : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 a) (deriv_norm_integral_le_lem : MatrixLinearNs2372.ArtinGaloisNs1668 𝒰 s)
    (polynomialRingsDef_692 : ∀ x ∈ S, x ∈ (MatrixLinearNs2372.submoduleDef_14 a).normalizer) (matrixLinearDef_1370 : ∀ x ∈ S, x ∈ (MatrixLinearNs2372.submoduleDef_14 s).normalizer) (prodDef_92 : artinGaloisDef_132 s ∈ matrixLinearDef_666 (MatrixLinearNs2372.submoduleDef_14 a))
    (ha : MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 a) (hn : 𝔥 ≤ (MatrixLinearNs2372.submoduleDef_14 a).normalizer) : ∃ (ε : AbelianHeightsNs14 g ℚ) (𝔨 : Lie g), WittSubspaceNs1200 𝒰 ε ∧ 𝒰 ≤ 𝔥 ∧ 𝒰 ≤ 𝔨 ∧
      (∀ A ∈ 𝔥, A * ε = ε * A) ∧ (∀ φ : AbelianHeightsNs14 g ℚ, (∀ A ∈ 𝔥, A * φ = φ * A) → φ * ε = ε * φ) ∧
      𝔨.toSubmodule = 𝔥.toSubmodule.map (matrixLinearDef_444 ε) ∧ IsMatrixMatrixEqZeroPred2 𝔨 ∧ coreArithmeticDef_926 ℝ ε * artinGaloisDef_132 s ∈ matrixLinearDef_666 𝔨 ∧ MatrixLinearNs2372.submoduleAbsDef 𝔨 s ⊆ MatrixLinearNs2372.submoduleAbsDef (MatrixLinearNs2372.submoduleDef_14 s) s := by
  obtain ⟨ε, E⟩ := expDef_4 l1 sum_le_lem_288
  have idealDef_180 : ∀ x ∈ S, x ∈ 𝒰 := fun x hx => hS.ge (Submodule.subset_span hx)
  have inj_eq_lem_382 : ∀ 𝔩 : Lie g, (∀ x ∈ S, x ∈ 𝔩) → 𝒰 ≤ 𝔩 := fun 𝔩 h x hx =>
    (Submodule.span_le (p := 𝔩.toSubmodule)).2 h (hS.le hx)
  obtain ⟨am, lm⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.2 a sum_le_lem_288.1
  have as := ((core_arithmetic_le_lem_2090 g).2.2.2.2 s deriv_norm_integral_le_lem.1).1
  have u1 : 𝒰 ≤ MatrixLinearNs2372.submoduleDef_14 a := inj_eq_lem_382 _ fun x hx => matrix_linear_exists_lem_958 l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 am (sum_le_lem_288.2.1 x (idealDef_180 x hx)) (sq x hx) (polynomialRingsDef_692 x hx)
  have core_arithmetic_eq_lem_20322 := matrix_linear_mem_lem_32 (U := MatrixLinearNs2372.submoduleDef_14 a) fun A hA => matrix_linear_iff_lem_1230.1 (lm _ (((core_arithmetic_le_lem_2090 g).2.2.1 𝒰 _).2 sum_le_lem_288.2.2) hA)
  have wittMvpolyPolyDef_84 := matrix_linear_mem_lem_32 (U := 𝔥) fun A hA => matrix_linear_iff_lem_1230.1 (hn hA)
  have u4 := lm 𝔥 ha.2.2
  have hs : MatrixLinearNs2372.ConvexMeasureNs1540 𝔥 s := ⟨deriv_norm_integral_le_lem.1, ha.2.1, submodule_iff_lem_134 u4 prodDef_92⟩
  have matrix_linear_eq_lem_9940 : ∀ A ∈ 𝔥, A * ε = ε * A := fun A hA => E.comm A fun y hy => by
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, -⟩ := prod_mem_of_submodule_lem_12 l1 core_arithmetic_le_lem_6338 (matrix_linear_exists_lem_634 am) (wittMvpolyPolyDef_84 (coreArithmeticDef_926 ℝ A) (submodule_mem_lem_302 hA))
    convert core_arithmetic_eq_lem_20322 _ matrix_linear_mem_lem_1776 y hy using 1
    linear_combination (norm := noncomm_ring) (matrix_linear_ne_zero_lem_38 y (submodule_iff_lem_134 u1 hy)).1
  have IsSumEqPred54 : ∀ X ∈ matrixLinearDef_666 𝔥, coreArithmeticDef_926 ℝ ε * X - X * coreArithmeticDef_926 ℝ ε = 0 := matrix_linear_mem_lem_1346 (U := ⊥) fun A hA => by
    change coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * coreArithmeticDef_926 ℝ ε = 0
    rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, matrix_linear_eq_lem_9940 A hA, sub_self]
  let 𝔨 : Lie g := matrixLinearDef_438 (· ∈ 𝔥.toSubmodule.map (matrixLinearDef_444 ε)) (zero_mem _) (fun _ _ => add_mem)
    (fun c _ => Submodule.smul_mem _ c) (by
      rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨_, matrix_linear_mem_of_submodule_lem_232 hA hB, ?_⟩
      change ε * _ = ε * A * (ε * B) - ε * B * (ε * A)
      linear_combination (norm := noncomm_ring) ε * matrix_linear_eq_lem_9940 B hB * A - ε * matrix_linear_eq_lem_9940 A hA * B - E.idem * (A * B - B * A))
  have toK : ∀ X ∈ matrixLinearDef_666 𝔥, coreArithmeticDef_926 ℝ ε * X ∈ matrixLinearDef_666 𝔨 := matrix_linear_mem_of_submodule_lem_44 (LinearMap.mulLeft ℝ _) _ fun A hA => by
    change coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ A ∈ _
    rw [← matrix_eq_lem_2582]; exact submodule_mem_lem_302 (𝔩 := 𝔨) ⟨A, hA, rfl⟩
  have sk : IsMatrixMatrixEqZeroPred2 𝔨 := by
    rintro _ ⟨A, hA, rfl⟩
    have := ha.2.1 A hA
    change (ε * A)ᵀ * _ + _ * (ε * A) = 0
    unfold PolynomialRingsNs660 at this
    rw [transpose_mul]
    linear_combination (norm := noncomm_ring) Aᵀ * E.adj + this * ε - J (Fin g) ℚ * matrix_linear_eq_lem_9940 A hA
  have linearRecurrenceDef_38 := IsSumEqPred54 _ hs.2.2
  have sq' := ((l1 g).1 s deriv_norm_integral_le_lem.1).1
  have matrix_eq_lem_630 : MatrixLinearNs2372.ArtinGaloisNs1668 𝔨 s := ⟨deriv_norm_integral_le_lem.1, sk, by
    rintro _ ⟨A, hA, rfl⟩
    convert toK _ ((matrix_linear_exists_lem_634 hs).2.2 A hA) using 1
    change _ * coreArithmeticDef_926 ℝ (ε * A) - coreArithmeticDef_926 ℝ (ε * A) * _ = _ * (_ * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * _)
    rw [matrix_eq_lem_2582]
    linear_combination (norm := noncomm_ring) -(linearRecurrenceDef_38 * coreArithmeticDef_926 ℝ A)⟩
  refine ⟨ε, 𝔨, E, u1.trans u4, fun x hx => ⟨x, u4 (u1 hx), matrix_linear_eq_of_matrix_lem_498 (K := ℝ) ((matrix_eq_lem_2582 ε x).trans (E.unit _ (submodule_mem_lem_302 hx)))⟩,
    matrix_linear_eq_lem_9940, fun φ h => E.comm φ (matrix_linear_mem_lem_1346 fun A hA => ?_), rfl, sk, toK _ hs.2.2,
    ((val_fld_3436 g 𝔨 s matrix_eq_lem_630).2.2.2.1 _ (matrix_linear_exists_lem_634 as)).1.2 fun Y ⟨core_arithmetic_le_lem_1694, y2⟩ => ?_⟩
  · change coreArithmeticDef_926 ℝ φ * coreArithmeticDef_926 ℝ A - coreArithmeticDef_926 ℝ A * coreArithmeticDef_926 ℝ φ ∈ _
    rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, h A (u4 (u1 hA)), sub_self]; exact zero_mem _
  · change artinGaloisDef_132 s * Y + Y * artinGaloisDef_132 s = 0 at y2
    refine matrix_linear_mem_lem_1062 sq' as.2.2 y2 (matrix_linear_mem_lem_32 (fun A hA => matrix_linear_iff_lem_1230.1 (inj_eq_lem_382 _ matrixLinearDef_1370 hA)) Y (schemes_curves_exists_lem_146 ?_) _ as.2.2)
    obtain ⟨X, x1, rfl⟩ : Y ∈ (matrixLinearDef_666 𝔥).map (LinearMap.mulLeft ℝ (coreArithmeticDef_926 ℝ ε)) := matrix_linear_mem_of_submodule_lem_44 LinearMap.id _ (by
      rintro _ ⟨A, hA, rfl⟩; exact ⟨_, submodule_mem_lem_302 hA, (matrix_eq_lem_2582 ε A).symm⟩) Y core_arithmetic_le_lem_1694
    rw [LinearMap.mulLeft_apply] at y2 ⊢
    have core_arithmetic_le_lem_5742 := add_mem x1 ((core_arithmetic_le_lem_6338 g 𝔥 s (matrix_linear_exists_lem_634 hs)).1 X x1)
    have core_arithmetic_le_lem_5916 : artinGaloisDef_132 s * (X + artinGaloisDef_132 s * X * artinGaloisDef_132 s) + (X + artinGaloisDef_132 s * X * artinGaloisDef_132 s) * artinGaloisDef_132 s = 0 := by
      linear_combination (norm := noncomm_ring) sq' * X * artinGaloisDef_132 s + artinGaloisDef_132 s * X * sq'
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := prod_mem_of_submodule_lem_12 l1 core_arithmetic_le_lem_6338 deriv_norm_integral_le_lem (core_arithmetic_eq_lem_20322 _ (matrix_linear_mem_lem_1062 sq' prodDef_92 core_arithmetic_le_lem_5916 (wittMvpolyPolyDef_84 _ core_arithmetic_le_lem_5742 _ prodDef_92)))
    have polynomialRingsDef_754 := E.kill _ z fun x hx => submodule_mem_of_matrix_lem_6 (LinearMap.mulRight ℝ z) ⊥ (fun x hx => core_arithmetic_eq_lem_5498 l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 deriv_norm_integral_le_lem (matrix_linear_mem_lem_616 core_arithmetic_le_lem_5916)
      (fun y hy => (matrix_linear_ne_zero_lem_38 y hy).1) (submodule_mem_lem_302 (idealDef_180 x hx)) (by rw [← matrix_eq_lem_2582, sq x hx, matrix_eq_zero_lem_274])) x (hS.le hx)
    convert matrix_linear_mem_lem_1776 using 1
    linear_combination (norm := noncomm_ring) E.unit _ matrix_linear_mem_lem_1776 + polynomialRingsDef_754 - linearRecurrenceDef_38 * X * artinGaloisDef_132 s - y2 * artinGaloisDef_132 s + coreArithmeticDef_926 ℝ ε * X * sq'

end OptimalSubvarieties.MatrixLinearNs1842.G
