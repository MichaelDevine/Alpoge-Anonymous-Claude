import Proofs.MatrixLinear.CoreArithmeticNs3312MatrixLinearMem
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_iff_lem_14 (m1 : IsMatrixLinearIffPred110) {𝔫 : Lie g} {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : Sub r} (h : CoreArithmeticNs1322 𝔫 B L) (A : AbelianHeightsNs14 (g + r) ℚ) :
    A ∈ mk false 𝔫 B L ↔ ∃ a ∈ 𝔫, ∃ v ∈ B, ∃ S ∈ L, A = linearRecurrenceDef 0 a v S := by
  rw [((m1 g r).2.2.2 false 𝔫 B L h).1]
  exact ⟨fun ⟨c, hc, h⟩ => hc rfl ▸ h, fun h => ⟨0, fun _ => rfl, h⟩⟩
theorem matrix_linear_eq_lem_3590 (a : AbelianHeightsNs14 g ℚ) (v : MatrixLinearNs2262 g r ℚ) (S : MatrixLinearNs1734 r ℚ) :
    OptimalSubvarieties.toC (linearRecurrenceDef 0 a v S) = linearRecurrenceDef 0 (OptimalSubvarieties.toC a) (v.map Rat.cast) (S.map Rat.cast) := by rw [matrix_linear_eq_lem_10068, Rat.cast_zero]
theorem matrix_eq_zero_lem_232 {m n : Type} : (0 : Matrix m n ℚ).map (Rat.cast : ℚ → ℂ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem matrix_linear_eq_zero_lem_104 : OptimalSubvarieties.toC (0 : AbelianHeightsNs14 g ℚ) = 0 := matrix_eq_zero_lem_232
theorem core_arithmetic_eq_lem_15990 {G : ℕ} (T : ArtinGaloisNs1088 G) (x y : AbelianHeightsNs14 G ℂ) : ev T (x - y) = ev T x - ev T y := by
  simp only [ev, Matrix.mul_sub, Matrix.sub_mul]

theorem matrix_linear_eq_zero_lem_238 (m1 : IsMatrixLinearIffPred110) (val_fld_1812 : IsDetIffPred6) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {ζ : AbelianHeightsNs14 g ℂ} (h1 : PolynomialRingsNs660 ζ)
    (h2 : ζ * matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * ζ) :
    ev T (linearRecurrenceDef 0 ζ (-(ζ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))) (-((2 : ℂ)⁻¹ • matrixLinearDef_962 (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (ζ * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T))))) = 0 := by
  obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500, -⟩ := val_fld_1812 g r T hT
  have matrix_eq_zero_lem_168 : PolynomialRingsNs660 (matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T))) := matrix_linear_eq_lem_11126 hT.2.1
  rw [matrix_eq_lem_692] at linear_recurrence_eq_lem_500
  generalize matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) = u at *
  generalize matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) = j at *
  have h3 : matrixLinearDef_962 (ζ * u) (j * u) = 0 := by
    have h4 : matrixLinearDef_962 (ζ * u) (j * u) = -matrixLinearDef_962 (ζ * u) (j * u) := by
      conv_lhs => rw [matrix_linear_eq_lem_13166 h1, ← Matrix.mul_assoc, h2, Matrix.mul_assoc, ← matrix_linear_eq_lem_13166 matrix_eq_zero_lem_168, matrix_linear_eq_zero_lem_84]
    exact (smul_eq_zero.1 ((two_smul ℂ _).trans (add_eq_zero_iff_eq_neg.2 h4))).resolve_left two_ne_zero
  have h4 : linearRecurrenceDef 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • matrixLinearDef_962 u (ζ * u))) * matrixLinearDef_1292 T =
      matrixLinearDef_1292 T * linearRecurrenceDef 0 ζ (-(ζ * u)) (-((2 : ℂ)⁻¹ • matrixLinearDef_962 u (ζ * u))) := by
    rw [← sub_eq_zero, linear_recurrence_eq_lem_500, matrix_linear_eq_lem_6970 m1 h1 matrix_eq_zero_lem_168, ← matrix_linear_eq_zero_lem_534]
    congr 1
    · rw [h2, sub_self]
    · rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h2]
      module
    · rw [matrix_linear_eq_zero_lem_84 u, ← matrix_linear_eq_lem_12076 (-(ζ * u)), map_sub, map_smul, map_neg, LinearMap.neg_apply, LinearMap.neg_apply,
        matrix_linear_eq_lem_12076, matrix_linear_eq_lem_12076, h3]
      module
  rw [poly_iff_lem_26 linear_recurrence_eq_lem_486, Matrix.sub_mul, ← h4, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_one (I • _), Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.mul_sub, Matrix.mul_assoc, matrix_linear_eq_zero_of_det_lem_22 linear_recurrence_eq_lem_486, Matrix.mul_zero]

theorem matrix_linear_mem_lem_406 : IsComplexAnalyticEqPred304 := by
  intro m1 val_fld_1812 val_fld_4138 prod_mem_of_submodule_lem_12 mvpoly_poly_iff_lem_174 g r 𝔫 B L T H det_eq_lem_342 hN abs_eq_lem_542 hH hUp hM
  have hT : T ∈ absDef_574 g r := hN.1
  obtain ⟨n0, -, polynomial_rings_not_lem_24⟩ := ((val_fld_4138 g r T hT).2.1 𝔫 B L det_eq_lem_342).2.1 hN
  have z0 : PolynomialRingsNs660 (0 : AbelianHeightsNs14 g ℂ) := tendsto_sum_mem_lem_12
  have h_mem_hyp_3090 : ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, PolynomialRingsNs660 a := fun a ha => matrix_linear_mem_lem_1566 det_eq_lem_342.1 ha
  have hA1 : ∀ A ∈ mk false 𝔫 B L, ∀ x ∈ H, OptimalSubvarieties.toC A * x - x * OptimalSubvarieties.toC A ∈ H := fun A hA x hx => by
    obtain ⟨a, v, S, h1, h2, rfl, -⟩ := hUp x hx
    exact hM A hA H 0 a v S h1 h2 hH fun y hy => hH y hy _ hx
  have hA2 : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, ∀ v ∈ B, linearRecurrenceDef 0 (OptimalSubvarieties.toC a * OptimalSubvarieties.toC a' - OptimalSubvarieties.toC a' * OptimalSubvarieties.toC a)
      (OptimalSubvarieties.toC a * v.map (Rat.cast : ℚ → ℂ)) 0 ∈ H := fun a ha a' ha' v core_arithmetic_eq_lem_15176 => by
    have h1 := hM _ ((matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).2 ⟨a, ha, 0, B.zero_mem, 0, L.zero_mem, rfl⟩) H 0 (OptimalSubvarieties.toC a')
      (v.map Rat.cast) 0 (submodule_le_lem_250 (det_eq_lem_342.1 a' ha')) isSymm_zero hH fun x hx => by
        have h2 := H.neg_mem (hA1 _ ((matrix_linear_iff_lem_14 m1 det_eq_lem_342 _).2 ⟨a', ha', v, core_arithmetic_eq_lem_15176, 0, L.zero_mem, rfl⟩) x hx)
        rwa [neg_sub, matrix_linear_eq_lem_3590, matrix_eq_zero_lem_232] at h2
    rwa [matrix_linear_eq_lem_3590, matrix_linear_eq_lem_6586 m1 (submodule_le_lem_250 (det_eq_lem_342.1 a ha)) (submodule_le_lem_250 (det_eq_lem_342.1 a' ha')), matrix_eq_zero_lem_232, Matrix.mul_zero, sub_zero,
      matrix_linear_eq_zero_lem_1576] at h1
  obtain ⟨H0, h_ne_zero_hyp_280⟩ : ∃ H0 : Submodule ℂ (AbelianHeightsNs14 g ℂ), ∀ a, a ∈ H0 ↔ linearRecurrenceDef 0 a (0 : MatrixLinearNs2262 g r ℂ) 0 ∈ H :=
    ⟨H.comap (matrixLinearDef_1478 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _), fun _ => Iff.rfl⟩
  obtain ⟨N, h_eq_hyp_1912⟩ : ∃ N : Submodule ℂ (MatrixLinearNs2262 g r ℂ), ∀ x, x ∈ N ↔ linearRecurrenceDef 0 0 x 0 ∈ H ∧
      ∀ y : MatrixLinearNs2262 g r ℂ, (∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0) → matrixLinearDef_962 x y = 0 :=
    ⟨H.comap (matrixLinearDef_1478 m1 ℂ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inr ℂ _ _ ∘ₗ LinearMap.inl ℂ _ _) ⊓
      ⨅ (y : MatrixLinearNs2262 g r ℂ) (_ : ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0), LinearMap.ker ((matrixDef_206 ℂ).flip y), fun x => by
        simp only [Submodule.mem_inf, Submodule.mem_iInf]; rfl⟩
  have hn : ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, linearRecurrenceDef 0 a (0 : MatrixLinearNs2262 g r ℂ) 0 ∈ H := fun a ha =>
    (h_ne_zero_hyp_280 a).1 (submodule_le_lem_38 H0 (fun A hA => matrix_linear_mem_of_submodule_matrix_lem_20 H0 (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      have h1 := hA2 a ha a' ha' 0 B.zero_mem
      rw [matrix_eq_zero_lem_232, Matrix.mul_zero, ← matrix_eq_lem_460, ← matrix_eq_lem_460, ← matrix_linear_eq_lem_13344] at h1
      exact (h_ne_zero_hyp_280 _).2 h1) (abs_eq_lem_542 A hA)) ha)
  have hact : ∀ (ζ : AbelianHeightsNs14 g ℂ) (v : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ), PolynomialRingsNs660 ζ →
      (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, ζ * b = b * ζ) → linearRecurrenceDef 0 ζ v S ∈ H → ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * v ∈ N := by
    intro ζ v S h1 h2 h3 a ha
    have h4 := hH _ (hn a ha) _ h3
    rw [matrix_linear_eq_lem_6586 m1 (h_mem_hyp_3090 a ha) h1, h2 a ha, sub_self, Matrix.mul_zero, sub_zero, matrix_linear_eq_zero_lem_1576] at h4
    exact (h_eq_hyp_1912 _).2 ⟨h4, fun y hy => by rw [matrix_linear_eq_lem_13166 (h_mem_hyp_3090 a ha), hy a ha, matrix_linear_eq_zero_lem_1008, neg_zero]⟩
  have hst : ∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, ∀ x ∈ N, a * x ∈ N := fun a ha x hx =>
    hact 0 x 0 z0 (fun _ _ => by rw [Matrix.zero_mul, Matrix.mul_zero]) ((h_eq_hyp_1912 x).1 hx).1 a ha
  have h_le_hyp_774 : ∀ x ∈ N, ∀ x' ∈ N, linearRecurrenceDef 0 0 (0 : MatrixLinearNs2262 g r ℂ) (matrixLinearDef_962 x x') ∈ H := fun x hx x' hx' => by
    have h1 := hH _ ((h_eq_hyp_1912 x).1 hx).1 _ ((h_eq_hyp_1912 x').1 hx').1
    rwa [matrix_linear_eq_lem_6586 m1 z0 z0, sub_self, Matrix.zero_mul, Matrix.zero_mul, sub_self] at h1
  have sum_exists_of_lin_indep_lem : ∀ h ∈ H, ∃ (n ζ : AbelianHeightsNs14 g ℂ) (x y : MatrixLinearNs2262 g r ℂ) (S : MatrixLinearNs1734 r ℂ),
      h = linearRecurrenceDef 0 (n + ζ) (x + y) S ∧ n ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫 ∧ PolynomialRingsNs660 ζ ∧
      ζ * matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) = matrixMatrixDef_14 (artinGaloisDef_132 (tau_2 T)) * ζ ∧ (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, ζ * b = b * ζ) ∧
      (∀ z : AbelianHeightsNs14 g ℂ, (∀ b ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, z * b = b * z) → ζ * z = z * ζ) ∧
      (∀ y : MatrixLinearNs2262 g r ℂ, (∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0) → ζ * y = 0) ∧ x ∈ N ∧ (∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0) ∧
      linearRecurrenceDef 0 ζ y S ∈ H ∧ ∀ x ∈ N, ζ * x ∈ N := by
    intro h hh
    obtain ⟨a, v, S, h1, -, rfl, h2, h3⟩ := hUp h hh
    obtain ⟨ζ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := mvpoly_poly_iff_lem_174 g 𝔫 _ a n0 h1 h2 h3
    have core_arithmetic_eq_lem_21820 : ∀ y : MatrixLinearNs2262 g r ℂ, (∀ a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔫, a * y = 0) → ζ * y = 0 := fun y hy => by
      ext i j
      exact congrFun (core_arithmetic_le_of_matrix_zmod_lem (fun k => y k j) fun b hb => funext fun i => congrFun (congrFun (hy b hb) i) j) i
    have h4 := H.sub_mem hh (hn _ linear_recurrence_eq_lem_486)
    rw [polynomial_rings_mem_lem_640 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h4
    obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := prod_mem_of_submodule_lem_12 g r 𝔫 _ N v n0 fun b hb => ⟨hact ζ v S linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 h4 b hb, hst b hb⟩
    have h5 := H.sub_mem h4 ((h_eq_hyp_1912 _).1 core_arithmetic_le_lem_1694).1
    rw [polynomial_rings_mem_lem_640 m1, sub_self, sub_sub_cancel, sub_zero, sub_zero] at h5
    refine ⟨a - ζ, ζ, v - y, y, S, by rw [sub_add_cancel, sub_add_cancel], linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_eq_lem_21820, core_arithmetic_le_lem_1694, y2, h5,
      fun x hx => ?_⟩
    have core_arithmetic_eq_lem_23628 := hH _ h5 _ ((h_eq_hyp_1912 x).1 hx).1
    rw [matrix_linear_eq_lem_6586 m1 linear_recurrence_eq_lem_500 z0, Matrix.mul_zero, Matrix.zero_mul, sub_self, Matrix.zero_mul, sub_zero, matrix_linear_eq_zero_lem_84,
      ((h_eq_hyp_1912 x).1 hx).2 y y2, neg_zero] at core_arithmetic_eq_lem_23628
    exact (h_eq_hyp_1912 _).2 ⟨core_arithmetic_eq_lem_23628, fun y hy => by rw [matrix_linear_eq_lem_13166 linear_recurrence_eq_lem_500, core_arithmetic_eq_lem_21820 y hy, matrix_linear_eq_zero_lem_1008, neg_zero]⟩
  have hw : ∀ (a : AbelianHeightsNs14 g ℂ) (v : MatrixLinearNs2262 g r ℂ) S, PolynomialRingsNs660 a →
      linearRecurrenceDef 0 a v S * linearRecurrenceDef 1 0 0 0 - linearRecurrenceDef 1 0 0 0 * linearRecurrenceDef 0 a v S = linearRecurrenceDef 0 0 v ((2 : ℂ) • S) := fun a v S ha => by
    rw [matrix_linear_eq_lem_6970 m1 ha z0]; simp [matrix_linear_eq_zero_lem_1008]
  obtain ⟨U, hU⟩ : ∃ U : Submodule ℂ (AbelianHeightsNs14 (g + r) ℂ), ∀ z, z ∈ U ↔
      ∃ h ∈ H, h * linearRecurrenceDef 1 0 (0 : MatrixLinearNs2262 g r ℂ) 0 - linearRecurrenceDef 1 0 0 0 * h = z :=
    ⟨H.map (LinearMap.mulRight ℂ (linearRecurrenceDef 1 0 0 0) - LinearMap.mulLeft ℂ (linearRecurrenceDef 1 0 0 0)), fun _ => Iff.rfl⟩
  intro A hA
  obtain ⟨h, hh, e⟩ := (hU _).1 (hM A hA U 1 0 0 0 z0 isSymm_zero (fun k hk z hz => by
    obtain ⟨h, hh, rfl⟩ := (hU z).1 hz
    obtain ⟨n, ζ, x, y, S, rfl, a1, a2, -, polynomial_rings_le_lem_1128, -, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554, artin_galois_le_lem_2288, -⟩ := sum_exists_of_lin_indep_lem h hh
    obtain ⟨n', ζ', x', y', S', rfl, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -, -, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, h_eq_hyp_6982, coreArithmeticDef_306, h_eq_hyp_9614⟩ := sum_exists_of_lin_indep_lem k hk
    have s1 : PolynomialRingsNs660 (n' + ζ') := (submoduleDef_240 g ℂ).add_mem (h_mem_hyp_3090 _ mvpoly_poly_eq_lem_1986) polynomial_rings_eq_lem_4406
    rw [hw _ _ _ ((submoduleDef_240 g ℂ).add_mem (h_mem_hyp_3090 _ a1) a2), matrix_linear_eq_lem_6586 m1 s1 z0]
    have h1 := hH _ coreArithmeticDef_306 _ artin_galois_le_lem_2288
    rw [matrix_linear_eq_lem_6586 m1 polynomial_rings_eq_lem_4406 a2, core_arithmetic_le_lem_4402 ζ polynomial_rings_le_lem_1128, sub_self, val_fld_2500 y core_arithmetic_le_lem_6554, polynomial_rings_exists_lem_148 y' h_eq_hyp_6982, sub_self] at h1
    refine (hU _).2 ⟨_, H.add_mem ((h_eq_hyp_1912 _).1 (N.add_mem (hst _ mvpoly_poly_eq_lem_1986 x a7) (h_eq_hyp_9614 x a7))).1
      (H.smul_mem (2 : ℂ)⁻¹ (H.add_mem (h_le_hyp_774 x' val_fld_2352 x a7) h1)), ?_⟩
    rw [matrix_linear_eq_lem_9472 m1, matrix_linear_eq_lem_9388 m1, matrix_linear_eq_lem_9472 m1]
    simp only [add_zero, mul_zero, smul_zero, zero_add]
    rw [hw _ _ _ z0, smul_inv_smul₀ two_ne_zero]
    congr 1
    · simp
    · simp [Matrix.mul_add, Matrix.add_mul, val_fld_2500 y core_arithmetic_le_lem_6554, core_arithmetic_le_lem_6554 n' mvpoly_poly_eq_lem_1986]
    · rw [← matrix_linear_eq_lem_12076 (x' + y'), map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, matrix_linear_eq_lem_12076, matrix_linear_eq_lem_12076,
        matrix_linear_eq_lem_12076, matrix_linear_eq_lem_12076, matrix_linear_eq_zero_lem_84 y' x, ((h_eq_hyp_1912 x).1 a7).2 y' h_eq_hyp_6982, ((h_eq_hyp_1912 x').1 val_fld_2352).2 y core_arithmetic_le_lem_6554, neg_zero, add_zero,
        zero_add]) fun x hx => (hU _).2 ⟨x, hx, rfl⟩)
  obtain ⟨a, ha, v, core_arithmetic_eq_lem_15176, S, hS, rfl⟩ := (matrix_linear_iff_lem_14 m1 det_eq_lem_342 A).1 hA
  obtain ⟨n, ζ, x, y, S', rfl, a1, a2, a3, -, -, polynomial_rings_exists_lem_148, a7, -, artin_galois_le_lem_2288, h_step_hyp_32394⟩ := sum_exists_of_lin_indep_lem h hh
  rw [matrix_linear_eq_lem_3590, hw _ _ _ (submodule_le_lem_250 (det_eq_lem_342.1 a ha)), hw _ _ _ ((submoduleDef_240 g ℂ).add_mem (h_mem_hyp_3090 _ a1) a2)] at e
  obtain ⟨-, e1, e2⟩ := core_arithmetic_eq_lem_3184 m1 e
  have matrix_linear_eq_lem_9940 := smul_right_injective _ (two_ne_zero (α := ℂ)) e2
  have hB : ∀ a ∈ 𝔫, ∀ a' ∈ 𝔫, OptimalSubvarieties.toC a * (OptimalSubvarieties.toC a' * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) ∈ N := fun a ha a' ha' => by
    have h1 := matrix_linear_iff_of_submodule_matrix_lem (polynomial_rings_not_lem_24 a' ha')
    rw [matrix_eq_lem_692, toR, matrix_linear_exists_of_matrix_lem_26] at h1
    refine matrix_linear_le_of_submodule_matrix_lem (N.comap (mulLeftLinearMap (Fin r) ℂ (OptimalSubvarieties.toC a))) (fun w hw => (h_eq_hyp_1912 _).2 ⟨?_, fun y hy => ?_⟩) h1
    · have h2 := hA2 a ha 0 𝔫.zero_mem w hw
      rwa [matrix_linear_eq_zero_lem_104, Matrix.mul_zero, Matrix.zero_mul, sub_self] at h2
    · rw [mulLeftLinearMap_apply, matrix_linear_eq_lem_13166 (submodule_le_lem_250 (det_eq_lem_342.1 a ha)), hy _ (submodule_mem_lem_172 ha), matrix_linear_eq_zero_lem_1008, neg_zero]
  obtain ⟨y₀, core_arithmetic_le_lem_1694, y2⟩ := prod_mem_of_submodule_lem_12 g r 𝔫 _ N (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) n0 fun b hb => ⟨submodule_le_lem_38
    (N.comap (mulRightLinearMap (artinGaloisDef_1040 g) ℂ (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)))) (fun A hA => matrix_linear_mem_of_submodule_matrix_lem_20 _ (by
      rintro _ ⟨a, ha, a', ha', rfl⟩
      change OptimalSubvarieties.toC (a * a' - a' * a) * matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) ∈ N
      rw [matrix_linear_eq_lem_13344, matrix_eq_lem_460, matrix_eq_lem_460, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      exact N.sub_mem (hB a ha a' ha') (hB a' ha' a ha)) (abs_eq_lem_542 A hA)) hb, hst b hb⟩
  have h1 := h_step_hyp_32394 _ core_arithmetic_le_lem_1694
  rw [Matrix.mul_sub, polynomial_rings_exists_lem_148 y₀ y2, sub_zero] at h1
  have h2 := h_le_hyp_774 _ core_arithmetic_le_lem_1694 _ h1
  rw [← matrix_linear_eq_lem_12076, map_sub, LinearMap.sub_apply, matrix_linear_eq_lem_12076, matrix_linear_eq_lem_12076, matrix_linear_eq_zero_lem_84 y₀, ((h_eq_hyp_1912 _).1 h1).2 y₀ y2, neg_zero,
    sub_zero] at h2
  refine ⟨_, H.sub_mem (H.add_mem (H.add_mem (hn _ (submodule_mem_lem_172 ha)) ((h_eq_hyp_1912 x).1 a7).1) artin_galois_le_lem_2288)
    (H.add_mem ((h_eq_hyp_1912 _).1 h1).1 (H.smul_mem (2 : ℂ)⁻¹ h2)), ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← core_arithmetic_eq_lem_15990, ← matrix_linear_eq_zero_lem_238 m1 val_fld_1812 hT a2 a3, matrix_linear_eq_lem_3590, matrix_linear_eq_lem_9388 m1, matrix_linear_eq_lem_9472 m1, matrix_linear_eq_lem_9472 m1, matrix_linear_eq_lem_9472 m1,
    polynomial_rings_mem_lem_640 m1, polynomial_rings_mem_lem_640 m1, ← e1, ← matrix_linear_eq_lem_9940]
  congr 2 <;> simp

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
