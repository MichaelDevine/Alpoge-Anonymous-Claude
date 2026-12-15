import Proofs.MatrixLinear.GGenMatrixLinearEq
set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.ComplexAnalyticNs108.G
open Matrix Complex Filter Topology Metric
open MatrixLinearNs2372.MatrixLinearNs1428 (PolynomialRingsNs1822 complexAnalyticDef_90 sym mvpolyPolySuppDef_10 ArtinGaloisNs2080 complexAnalyticDef_36 IsAbsExistsPred380 complexAnalyticDef_30 complexAnalyticDef_136 TensorLiouvilleUltraNs WittSubspaceNs134 IsAbsEqPred26 AnalyticMvpolyPolyStruct MatrixLinearNs4 ackermannBound PolynomialRingsNs74)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem matrix_linear_mem_of_submodule_lem_44 {𝔩 : Lie g} (f : AbelianHeightsNs14 g ℝ →ₗ[ℝ] AbelianHeightsNs14 g ℝ) (U : Submodule ℝ (AbelianHeightsNs14 g ℝ)) (h : ∀ A ∈ 𝔩, f (toR A) ∈ U) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, f Y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem matrix_linear_mem_lem_1346 {𝔩 : Lie g} {x : AbelianHeightsNs14 g ℝ} {U : Submodule ℝ (AbelianHeightsNs14 g ℝ)} (h : ∀ A ∈ 𝔩, x * toR A - toR A * x ∈ U) :
    ∀ Y ∈ matrixLinearDef_666 𝔩, x * Y - Y * x ∈ U := matrix_linear_mem_of_submodule_lem_44 (LinearMap.mulLeft ℝ x - LinearMap.mulRight ℝ x) U h
theorem matrix_linear_mem_lem_2134 {α : IsMultiplicativeSpectrumPoint g} {𝔩 h_step_hyp_27536 : Lie g} (h : ∀ A ∈ 𝔩, complexAnalyticDef_136 ℚ α A ∈ h_step_hyp_27536) : ∀ Y ∈ matrixLinearDef_666 𝔩, complexAnalyticDef_136 ℝ α Y ∈ matrixLinearDef_666 h_step_hyp_27536 :=
  matrix_linear_mem_of_submodule_lem_44 (LinearMap.mulRight ℝ (complexAnalyticDef_30 ℝ α⁻¹) ∘ₗ LinearMap.mulLeft ℝ (complexAnalyticDef_30 ℝ α)) _ fun A hA => by
    have := submodule_mem_lem_302 (h A hA)
    have e : ∀ β : IsMultiplicativeSpectrumPoint g, toR (complexAnalyticDef_30 ℚ β) = complexAnalyticDef_30 ℝ β := fun β => core_arithmetic_eq_lem_9436 β.1
    rwa [complexAnalyticDef_136, matrix_eq_lem_766, matrix_eq_lem_766, e, e] at this
theorem matrix_linear_eq_lem_2094 {R : Type} [CommRing R] {x y : AbelianHeightsNs14 g R} (h : PolynomialRingsNs660 x) (k : PolynomialRingsNs660 y) : PolynomialRingsNs660 (x * y - y * x) := by
  simp only [PolynomialRingsNs660, transpose_sub, transpose_mul] at h k ⊢
  linear_combination (norm := noncomm_ring) yᵀ * h - k * x - xᵀ * k + h * y
theorem matrix_linear_eq_lem_128 {𝔫 K : Lie g} {x : AbelianHeightsNs14 g ℚ}
    (pf : ∀ A ∈ 𝔫, A ∈ Submodule.span ℚ {C | ∃ A ∈ 𝔫, ∃ B ∈ 𝔫, C = A * B - B * A})
    (h : ∀ a ∈ 𝔫, x * a - a * x ∈ K.normalizer) (le : 𝔫 ≤ K) : ∀ y ∈ 𝔫, x * y - y * x ∈ K := fun y hy =>
  (Submodule.span_le (p := K.toSubmodule.comap (LinearMap.mulLeft ℚ x - LinearMap.mulRight ℚ x))).2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have := sub_mem ((LieSubalgebra.mem_normalizer_iff _ _).1 (h a ha) b (le hb))
      ((LieSubalgebra.mem_normalizer_iff _ _).1 (h b hb) a (le ha))
    change x * _ - _ * x ∈ K
    convert this using 1
    simp only [Ring.lie_def]; noncomm_ring) (pf y hy)

theorem matrix_linear_prop_of_matrix_lem (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) {G : Type} [Group G] {ρ : Bool → G →* IsMultiplicativeSpectrumPoint g} {𝒯}
    (F : ConvexMeasureNs1988 ρ 𝒯) (𝔪 : Lie g) {s} (hs : s ∈ 𝒯) (hm : artinGaloisDef_132 (s false) ∈ matrixLinearDef_666 𝔪) : ∃ 𝔫 : Lie g,
    (∀ Y, Y ∈ matrixLinearDef_666 𝔫 ↔ PolynomialRingsNs660 Y ∧ ∀ γ, complexAnalyticDef_136 ℝ (ρ false γ) Y ∈ matrixLinearDef_666 𝔪) ∧ ∀ t ∈ 𝒯, ArtinGaloisNs1668 𝔫 (t false) := by
  have ex : ∀ γ, ∃ 𝔩 : Lie g, ∀ Y, Y ∈ matrixLinearDef_666 𝔩 ↔ complexAnalyticDef_136 ℝ (ρ false γ) Y ∈ matrixLinearDef_666 𝔪 := fun γ => by
    obtain ⟨𝔩, h⟩ := (complex_analytic_eq_lem_634 g _ ((sqrtNormIntegralDef g).2.1 (ρ false γ)⁻¹).1).1 𝔪
    refine ⟨𝔩, fun Y => ⟨matrix_linear_mem_lem_2134 (fun A hA => (matrix_linear_iff_lem_1280 h _).2 (by rwa [core_arithmetic_eq_lem_5390])) Y, fun hY => ?_⟩⟩
    have := matrix_linear_mem_lem_2134 (fun A hA => (matrix_linear_iff_lem_1280 h A).1 hA) _ hY
    rwa [core_arithmetic_eq_lem_5390] at this
  choose f hf using ex
  obtain ⟨𝔰, s1, s2⟩ := (core_arithmetic_le_lem_2090 g).2.1
  have mem : ∀ Y, Y ∈ matrixLinearDef_666 (sInf (insert 𝔰 (Set.range f))) ↔ PolynomialRingsNs660 Y ∧ ∀ γ, complexAnalyticDef_136 ℝ (ρ false γ) Y ∈ matrixLinearDef_666 𝔪 := fun Y => by
    rw [(core_arithmetic_le_lem_2090 g).1]
    simp only [Submodule.mem_iInf, Set.forall_mem_insert, Set.forall_mem_range, s2, hf]
  refine ⟨_, mem, fun t ht => ⟨F.mem t ht _, fun A hA => (s1 A).1 ((SetLike.le_def.1 (sInf_le (Set.mem_insert _ _))) hA), fun A hA => ?_⟩⟩
  generalize sInf (insert 𝔰 (Set.range f)) = 𝔫 at *
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := F.split false
  have st : ∀ γ, ∀ x ∈ matrixLinearDef_666 𝔫, complexAnalyticDef_136 ℝ (ρ false γ) x ∈ matrixLinearDef_666 𝔫 := fun γ x hx =>
    (mem _).2 ⟨core_arithmetic_eq_lem_24092 _ _ ((mem x).1 hx).1, fun δ => by rw [← core_arithmetic_eq_lem_6512, ← map_mul]; exact ((mem x).1 hx).2 _⟩
  have le : ∀ x ∈ matrixLinearDef_666 𝔫, x ∈ matrixLinearDef_666 𝔪 := fun x hx => by
    have := ((mem x).1 hx).2 1
    rwa [map_one, core_arithmetic_eq_lem_23376] at this
  have e : ∀ x, Z * x - x * Z = (artinGaloisDef_132 (s false) * x - x * artinGaloisDef_132 (s false)) -
      ((artinGaloisDef_132 (s false) - Z) * x - x * (artinGaloisDef_132 (s false) - Z)) := fun x => by noncomm_ring
  have hx := submodule_mem_lem_302 hA
  have IsConvexMeasureExistsPred82 : Z * toR A - toR A * Z ∈ matrixLinearDef_666 𝔫 := (mem _).2 ⟨by
    rw [e]
    exact core_arithmetic_eq_lem_6976 (matrix_linear_eq_lem_2094 ((l1 g).1 _ (F.mem s hs _)).2.1 ((mem _).1 hx).1) ((mem _).1 (matrix_linear_ne_zero_lem_38 _ st s hs _ hx)).1,
    fun γ => by
    rw [core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_13320, matrix_linear_mem_lem_1776, e]
    exact sub_mem (((core_arithmetic_le_lem_1308 g).2.2 𝔪).2.2.1 _ hm _ (le _ (st γ _ hx))) (le _ (matrix_linear_ne_zero_lem_38 _ st s hs _ (st γ _ hx)))⟩
  convert add_mem IsConvexMeasureExistsPred82 (matrix_linear_ne_zero_lem_38 _ st t ht _ hx) using 1
  noncomm_ring

theorem matrix_linear_prop_lem_554 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_3436 : MatrixLinearNs2856) (val_fld_3346 : PolynomialRingsNs1912) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (polyIdealPrimeDef : CardStruct106) :
    IsPolynomialRingsEqPred1350 := fun g => by
  obtain ⟨c, polyIdealPrimeDef⟩ := polyIdealPrimeDef g
  refine ⟨c, fun G _ ρ 𝒯 𝔥 h_step_hyp_41076 N F s hs τ hτ ha ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ ha' hd hn => ?_⟩
  obtain ⟨𝔫, mem, matrix_linear_prop_lem_2132⟩ := matrix_linear_prop_of_matrix_lem l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 complex_analytic_eq_lem_634 F 𝔥.normalizer hs (submodule_iff_lem_134 𝔥.le_normalizer ha.1.2.2)
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (val_fld_3346 g 𝔫 _).1 (matrix_linear_prop_lem_2132 s hs)
  have pf := ((val_fld_3346 g 𝔨 _).2 linear_recurrence_eq_lem_500).2.1
  have matrix_eq_zero_lem_168 := ((l1 g).1 _ hn.1).1
  have matrix_linear_eq_lem_6810 : ∀ Y, Y ∈ norm_sum_le_lem (s false) ↔ artinGaloisDef_132 (s false) * Y + Y * artinGaloisDef_132 (s false) = 0 := fun Y => Iff.rfl
  have m1 : 𝔨 ≤ submoduleDef_14 (s false) := linear_recurrence_eq_lem_500.2 _ fun Y ⟨core_arithmetic_le_lem_1694, y2⟩ => by
    have h_val_hyp_172 := ((mem Y).1 (submodule_iff_lem_134 linear_recurrence_eq_lem_486 core_arithmetic_le_lem_1694)).2 1
    rw [map_one, core_arithmetic_eq_lem_23376] at h_val_hyp_172
    have IsWittSubspaceLtPred50 := matrix_linear_mem_lem_1346 (((core_arithmetic_le_lem_2090 g).2.2.1 𝔥 Y).1 h_val_hyp_172) _ ha.1.2.2
    have h_eventually_hyp_96 := matrix_linear_mem_lem_1346 (x := artinGaloisDef_132 (s false)) (U := matrixLinearDef_666 (submoduleDef_14 (s false))) (fun A hA => by
      have := matrix_linear_mem_lem_1346 (x := toR A) (U := matrixLinearDef_666 (submoduleDef_14 (s false))) (fun B hB => by
        have := submodule_mem_lem_302 (ha.2 A hA B hB)
        rwa [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766] at this) _ ha.1.2.2
      simpa only [neg_sub] using neg_mem this) _ IsWittSubspaceLtPred50
    have h_eq_hyp_5448 := (matrix_linear_eq_lem_6810 Y).1 y2
    refine ((matrixLinearDef_666 (submoduleDef_14 (s false))).smul_mem_iff (show ((4 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
    rw [Nat.cast_smul_eq_nsmul]
    convert h_eventually_hyp_96 using 1
    linear_combination (norm := noncomm_ring) matrix_eq_zero_lem_168 * Y + 3 * Y * matrix_eq_zero_lem_168 - 2 * h_eq_hyp_5448 * artinGaloisDef_132 (s false)
  obtain ⟨-, -, d1, d2, -⟩ := (val_fld_5530 g _).2.1 h_step_hyp_41076 ha'.1
  have log_sum_prod_exists_lem : 𝔨 ≤ h_step_hyp_41076 := m1.trans (((core_arithmetic_le_lem_2090 g).2.2.2.2 _ hn.1).2 _ ((d2 _).1 ((d1 _).2 hn)).2.2)
  have abelian_heights_eq_lem_2914 : submoduleDef_14 (τ false) ≤ 𝔫.normalizer :=
    ((core_arithmetic_le_lem_2090 g).2.2.2.2 _ ha'.1.1).2 _ (((core_arithmetic_le_lem_2090 g).2.2.1 𝔫 _).2 (matrix_linear_prop_lem_2132 τ hτ).2.2)
  obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := polyIdealPrimeDef h_step_hyp_41076 𝔨 _ N hn linear_recurrence_eq_lem_500.1 log_sum_prod_exists_lem (fun y hy => (LieSubalgebra.mem_normalizer_iff _ _).2
    (matrix_linear_eq_lem_128 pf (fun a h => linear_recurrence_eq_lem_844 (matrix_linear_eq_lem_128 pf (fun a h => abelian_heights_eq_lem_2914 (ha'.2 y hy a (log_sum_prod_exists_lem h))) linear_recurrence_eq_lem_486 a h)) le_rfl)) pf hd
  refine ⟨𝔨, N', fun h0 => core_arithmetic_le_lem_5916 ?_, linear_recurrence_eq_lem_500, m1, polynomial_rings_not_lem_24, by exact_mod_cast n1⟩
  have := (((val_fld_3436 g 𝔫 _ (matrix_linear_prop_lem_2132 s hs)).2.2.2.1 𝔨 linear_recurrence_eq_lem_500.1).1.1 linear_recurrence_eq_lem_320.symm.subset)
    ⟨matrix_linear_mem_lem_1346 (matrix_linear_prop_lem_2132 s hs).2.2 x ((mem x).2 ⟨x1, core_arithmetic_le_lem_5742⟩), (matrix_linear_eq_lem_6810 _).2 (by linear_combination (norm := noncomm_ring) matrix_eq_zero_lem_168 * x - x * matrix_eq_zero_lem_168)⟩
  have z := matrix_linear_mem_of_submodule_lem_44 (𝔩 := 𝔨) LinearMap.id ⊥ (fun A hA => by
    rw [h0, LieSubalgebra.mem_bot] at hA
    rw [hA, Submodule.mem_bot]; ext; simp [toR]) _ this
  exact (sub_eq_zero.1 z).symm

theorem polynomial_rings_eq_lem_1062 : IsMatrixLinearEqPred136 := fun l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 _ val_fld_3436 val_fld_3346 val_fld_5530 complex_analytic_eq_lem_634 polyIdealPrimeDef => matrix_linear_prop_lem_554 l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 val_fld_3436 val_fld_3346 val_fld_5530 complex_analytic_eq_lem_634 polyIdealPrimeDef

end MatrixLinearNs2372.ComplexAnalyticNs108.G
