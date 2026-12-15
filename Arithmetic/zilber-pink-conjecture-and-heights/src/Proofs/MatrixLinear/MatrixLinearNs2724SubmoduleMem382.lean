import Proofs.MatrixLinear.MatrixLinearNs2724ArtinGaloisNs636

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs2724
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.ArtinGaloisNs1838 Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : Sub r} {T T' : ArtinGaloisNs1088 (g + r)}
variable (l1 : coefficientNorm) (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) (hT : T ∈ absDef_574 g r)
include l1 m1 val_fld_1812 hT

theorem submodule_mem_lem_382 (core_arithmetic_le_lem_1406 : CoreArithmeticNs1968) (hd : ArtinGaloisNs636 𝔩 𝔥 B L) (hn : ArtinGaloisNs1668 𝔩 T) :
    2 * finrankDef_12 𝔩 T = 2 * MatrixLinearNs2372.finrankDef_12 𝔥 (tau_2 T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := matrix_linear_eq_lem_13886 l1 m1 val_fld_1812 hT hd hn
  have ge := matrix_linear_eq_zero_of_det_lem_6 (val_fld_1812 g r T hT).1
  obtain ⟨core_arithmetic_eq_lem_9840, h_step_hyp_36424, -⟩ := (l1 g).1 (tau_2 T) hT.2
  have matrix_linear_eq_lem_6810 : ∀ a, a ∈ norm_sum_le_lem (tau_2 T) ↔ artinGaloisDef_132 (tau_2 T) * a + a * artinGaloisDef_132 (tau_2 T) = 0 := fun a => .rfl
  have core_arithmetic_eq_lem_13466 : ∀ a, artinGaloisDef_132 (tau_2 T) * a - a * artinGaloisDef_132 (tau_2 T) ∈ norm_sum_le_lem (tau_2 T) := fun a => (matrix_linear_eq_lem_6810 _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, core_arithmetic_eq_lem_9840, mul_assoc a, core_arithmetic_eq_lem_9840]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(matrixLinearDef_666 𝔥 ⊓ norm_sum_le_lem (tau_2 T)) × submoduleMatrixSubmoduleDef ℝ B × submoduleMatrixSubmoduleDef ℂ L) →ₗ[ℝ] ArtinGaloisNs1088 (g + r),
      ∀ x, Φ x = polyDef_58 T (linearRecurrenceDef 0 (matrixMatrixDef_14 x.1.1) (matrixMatrixDef_14 x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => polyDef_58 T (linearRecurrenceDef 0 (matrixMatrixDef_14 x.1.1) (matrixMatrixDef_14 x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, matrix_linear_eq_lem_9472 _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [matrixMatrixDef_14]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, mul_zero]
      refine congrArg (polyDef_58 T) ?_
      congr 1 <;> ext <;> simp [matrixMatrixDef_14]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have polynomialRingsDef_692 := matrix_linear_eq_lem_11096 h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := matrix_linear_exists_lem_1234 l1 m1 val_fld_1812 hT 0 polynomialRingsDef_692 (matrixMatrixDef_14 b) S
      obtain ⟨X', Y', matrix_linear_eq_lem_9940⟩ := matrix_linear_exists_lem_1234 l1 m1 val_fld_1812 hT 0 (matrix_linear_eq_lem_2094 h_step_hyp_36424 polynomialRingsDef_692) X Y
      rw [e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1] at e1
      have matrix_linear_eq_lem_662 : artinGaloisDef_132 (tau_2 T) * a - a * artinGaloisDef_132 (tau_2 T) = 0 := by
        ext i j
        simpa [matrixMatrixDef_14, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have matrix_linear_eq_lem_8308 : (2 : ℝ) • (artinGaloisDef_132 (tau_2 T) * (artinGaloisDef_132 (tau_2 T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (artinGaloisDef_132 (tau_2 T)), ← (matrix_linear_eq_lem_6810 a).1 a2, ← sub_eq_zero.1 matrix_linear_eq_lem_662]
      simpa [← mul_assoc, core_arithmetic_eq_lem_9840] using matrix_linear_eq_lem_8308
    have k : ∀ (b : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ), ⁅matrixLinearDef_1292 T, linearRecurrenceDef 0 0 b S⁆ = linearRecurrenceDef 0 0 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * b - I • b)
        (matrixLinearDef_962 (I • matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) - matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T) * polynomial_rings_eq_lem_2610 T)) b - (2 * I) • S) := fun b S => by
      rw [(val_fld_1812 g r T hT).2.2.1, matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (a := matrixMatrixDef_14 _) (mvpoly_poly_coeff_lt_lem_20 ofRealHom h_step_hyp_36424) tendsto_sum_mem_lem_12]; simp
    simp only [matrix_eq_zero_lem_42, k, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, core_arithmetic_eq_lem_3184 _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← matrix_eq_lem_692, ← matrix_eq_lem_692, ← Matrix.mul_assoc, core_arithmetic_eq_lem_9840] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [matrixMatrixDef_14] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [matrix_eq_zero_lem_42, Matrix.mul_zero, smul_zero, sub_zero, matrix_linear_eq_zero_lem_1008, zero_sub] at e2
      ext i j
      have matrix_linear_eq_lem_9940 : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * matrix_linear_eq_lem_9940 + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ matrixLinearDef_666 𝔥, a ∈ norm_sum_le_lem (tau_2 T) → ∀ b ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ S ∈ submoduleMatrixSubmoduleDef ℂ L, polyDef_58 T (linearRecurrenceDef 0 (matrixMatrixDef_14 a) (matrixMatrixDef_14 b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ), a ∈ norm_sum_le_lem (tau_2 T) → linearRecurrenceDef 0 (matrixMatrixDef_14 a) b S ∈ core_arithmetic_le_lem 𝔩 → polyDef_58 T (linearRecurrenceDef 0 (matrixMatrixDef_14 a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.mvpoly_poly_eq_lem_10.1 hm
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_iff_lem_172 hb
      convert sub_mem (p1 a a1 a2 _ mvpoly_poly_eq_lem_1986 S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.coreArithmeticDef_96 polynomial_rings_eq_lem_4406) _
        (convex_measure_eq_of_measurable_lem_130.2 ⟨h.wittSubspaceDef_30 polynomial_rings_eq_lem_4406, h.norm_exists_lem_166 l1 hT polynomial_rings_eq_lem_4406⟩)) using 1
      have e := (ge (linearRecurrenceDef 0 (matrixMatrixDef_14 0) (matrixMatrixDef_14 (b.map im)) 0)).1
      rw [sum_eq_of_matrix_lem_116 l1 m1 val_fld_1812 hT tendsto_sum_mem_lem_12, ← map_smul, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1, matrix_eq_zero_lem_42, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [matrixMatrixDef_14, Complex.ext_iff]
      ring
  have polynomial_rings_eq_lem_3886 : LinearMap.range Φ = (submodule_abs_mem_lem_20 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ matrix_linear_mem_of_submodule_matrix_lem_28 (U := 𝔩.toSubmodule) (V := submodule_abs_mem_lem_20 𝔩 T) (polyDef_58 T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.mvpoly_poly_eq_lem_10.2 ⟨x.1.2.1, matrix_linear_iff_of_submodule_matrix_lem x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅matrixLinearDef_1292 T, toC A⁆ ∈ core_arithmetic_le_lem 𝔩 := hn.2.2 A hA
      have c2 : ⁅matrixLinearDef_1292 T, ⁅matrixLinearDef_1292 T, toC A⁆⁆ ∈ core_arithmetic_le_lem 𝔩 := matrix_linear_mem_of_submodule_matrix_lem_28 (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (matrixLinearDef_1292 T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅matrixLinearDef_1292 T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, polynomialRingsDef_692, -, eA⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, matrix_linear_eq_lem_9940⟩ := matrix_linear_exists_lem_1234 l1 m1 val_fld_1812 hT c (a := toR a) (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ) polynomialRingsDef_692) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 v)) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S))
      obtain ⟨X', Y', matrix_linear_eq_lem_662⟩ := matrix_linear_exists_lem_1234 l1 m1 val_fld_1812 hT 0 (matrix_linear_eq_lem_2094 h_step_hyp_36424 (b := toR a) (mvpoly_poly_coeff_lt_lem_20 (Rat.castHom ℝ) polynomialRingsDef_692)) X Y
      rw [← matrix_linear_eq_lem_10068, ← eA] at matrix_linear_eq_lem_9940
      rw [matrix_linear_eq_lem_9940] at c1 c2 e1 e2
      rw [matrix_linear_eq_lem_662] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (core_arithmetic_eq_lem_13466 _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (core_arithmetic_eq_lem_13466 _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [polynomial_rings_eq_lem_3886, finrank_prod, finrank_prod, f2 (submoduleMatrixSubmoduleDef ℂ L), finrank_eq_lem_54, finrank_eq_lem_54, ((core_arithmetic_le_lem_1406 g (tau_2 T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (submodule_abs_mem_lem_20 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem matrix_linear_eq_lem_10760 (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_1406 : CoreArithmeticNs1968) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) : IsMatrixLinearIffPred74 := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (val_fld_5106 g r).2.2 T hT
  have matrix_det_eq_lem_112 : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, IsTensorLiouvilleExistsPred10 A) → IsConvexMeasureLtPred g r ∈ 𝔩.normalizer → ArtinGaloisNs636 𝔩 (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) ∧
      CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) ∧ mk false (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) ≤ 𝔩 ∧
      (IsConvexMeasureLtPred g r ∈ 𝔩 → 𝔩 = mk true (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩)) := fun 𝔩 hp hw => by
    have hd : ArtinGaloisNs636 𝔩 (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) := fun a v S => ⟨fun h => (IsMatrixLinearIffPred80 m1 hp hw h).imp_left (matrix_linear_iff_lem_96 m1 hp).2,
      fun h => core_arithmetic_mem_lem_864 m1 ((matrix_linear_iff_lem_96 m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : IsMatrixMatrixEqZeroPred2 (tensorLiouvilleDef_20 𝔩) := fun a ha => (matrix_linear_exists_lem_386 m1 (hp _ ((matrix_linear_iff_lem_96 m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ tensorLiouvilleDef_20 𝔩) v (core_arithmetic_eq_lem_15176 : v ∈ submoduleAbsDef_2 𝔩) v' (hv' : v' ∈ submoduleAbsDef_2 𝔩) => (hd _ _ _).1
      (matrix_linear_eq_lem_6970 _ _ _ _ _ _ m1 (sp a ha) tendsto_sum_mem_lem_12 ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, core_arithmetic_eq_lem_15176, zero_mem _⟩) ((submodule_abs_iff_lem_8 m1).1 hv'))
    have ht : CoreArithmeticNs1322 (tensorLiouvilleDef_20 𝔩) (submoduleAbsDef_2 𝔩) (core_arithmetic_eq_lem_192 𝔩) := ⟨sp, fun S hS => (matrix_linear_exists_lem_386 m1 (hp _ ((submodule_abs_iff_lem_4 m1).1 hS))).2,
      fun a ha v core_arithmetic_eq_lem_15176 => by simpa using (k a ha 0 (zero_mem _) v core_arithmetic_eq_lem_15176).2.1,
      fun v core_arithmetic_eq_lem_15176 v' hv' => by simpa using (k 0 (zero_mem _) v core_arithmetic_eq_lem_15176 v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, core_arithmetic_eq_lem_15176, hS⟩
    have sh : ∀ c a v S, linearRecurrenceDef c a v S ∈ 𝔩 ↔ linearRecurrenceDef 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := linearRecurrenceDef c a v S) (𝔩.smul_mem c w)
      rw [IsConvexMeasureLtPred, matrix_linear_eq_lem_9388 _ _ _ _ _ m1, polynomial_rings_mem_lem_640 _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, core_arithmetic_eq_lem_15176, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (polynomial_rings_ne_zero_lem_164 m1).1 (hp A hA)
    obtain ⟨ha, core_arithmetic_eq_lem_15176, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨polynomial_rings_exists_lem_222 m1 val_fld_1812 hT ht, matrix_linear_eq_lem_13886 l1 m1 val_fld_1812 hT (matrix_linear_mem_lem_1860 m1 _ ht).1, matrix_linear_eq_lem_6372 l1 m1 val_fld_1812 hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have polynomial_rings_eq_lem_7434 : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, linearRecurrenceDef 1 0 v S ∈ submoduleDef_14 T := by
      have h := (submodule_abs_mem_of_matrix_lem_2 (U := (submoduleDef_14 T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(val_fld_1812 g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ submoduleDef_14 T) (matrix_linear_eq_lem_10452 (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from polynomial_rings_eq_lem_7434,
        show (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (matrix_linear_exists_lem_386 m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : ArtinGaloisNs1088 (g + r), tensorLiouvilleDef_70 ⊥ T = submoduleDef_14 T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, matrix_linear_eq_zero_lem_534 m1]
      exact zero_mem _
    have val_lt_lem_128 := (val_fld_2816 g r _ (matrix_linear_mem_lem_1944 log_sum_prod_exists_lem (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at val_lt_lem_128
    refine ⟨-v, _, hs, ?_⟩
    convert (val_lt_lem_128 _).1 h using 1
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem (one_mem _) (-v) hs, IsConvexMeasureLtPred]
    clear * -
    simp [core_arithmetic_eq_lem_25068, matrix_linear_eq_zero_lem_718, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := matrix_det_eq_lem_112 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := matrix_linear_eq_lem_13886 l1 m1 val_fld_1812 hT hd hn
    exact ⟨matrix_linear_eq_lem_6372 l1 m1 val_fld_1812 hT ht h, Set.ext fun T' => and_congr_right (matrix_linear_iff_lem_920 l1 m1 val_fld_1812 hT hd ht h),
      submodule_mem_lem_382 l1 m1 val_fld_1812 hT core_arithmetic_le_lem_1406 hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := matrix_det_eq_lem_112 (submoduleDef_14 T) ad.2.1 ((submoduleDef_14 T).le_normalizer w)
    obtain ⟨a, b⟩ := (polynomial_rings_exists_lem_222 m1 val_fld_1812 hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (core_arithmetic_le_lem_2090 g).2.2.2.2 (tau_2 T) hT.2
    have le := d _ a.2.2
    have ht' : CoreArithmeticNs1322 (MatrixLinearNs2372.submoduleDef_14 (tau_2 T)) (submoduleAbsDef_2 (submoduleDef_14 T)) (core_arithmetic_eq_lem_192 (submoduleDef_14 T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((matrix_linear_mem_lem_1860 m1 _ ht').1 x 0 0).1 (least _ ((polynomial_rings_exists_lem_222 m1 val_fld_1812 hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end OptimalSubvarieties.MatrixLinearNs2724
