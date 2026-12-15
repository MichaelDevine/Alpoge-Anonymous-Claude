import Proofs.CoreArithmetic.MatrixLinearNs1698MatrixEq202
import Proofs.MatrixLinear.GSubmoduleAbsSubmodule
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1698
open Matrix Complex MatrixLinearNs2372 NumberField
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs2078 IsCoreArithmeticExistsPred424 IsCoreArithmeticExistsPred482 CoreArithmeticStruct472 IsAbelianHeightsExistsPred290 IsFinrankExistsPred144 CardStruct submoduleAbsDef_24 ht ConvexMeasureNs1494 IsAbelianHeightsExistsPred94 ArtinGaloisNs1728 PolynomialRingsNs1702 IsCoreArithmeticExistsPred458 CoreArithmeticNs3752 IsValExistsPred86 WittSubspaceNs24 CombinatoricsGraphNs978 injDef_100)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 IsMvpolyPolyCardExistsPred10 Ext AbelianHeightsNs24 IsMatrixMemPred2 MatrixLinearNs1506 IsFinrankExistsPred62 IsAbsExistsPred278)
open OptimalSubvarieties.MatrixLinearNs1842.G (coreArithmeticDef_926 submodule_matrix_mem_lem_40 matrix_linear_mem_of_submodule_matrix_lem_44 matrix_eq_lem_2582 matrix_eq_lem_1316 matrix_eq_lem_770 abs_lt_lem_436 matrixLinearDef_438 matrix_linear_mem_of_submodule_lem_232 IsSubmoduleAbsSubmoduleExistsPred10 MatrixLinearNs1146 IsMatrixLinearSubsetPred2 MatrixLinearNs718 matrixLinearDef_444 submodule_iff_lem_122 matrix_abs_lt_lem_74)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

structure CoreArithmeticNs3552 (N : ℕ) (ε : AbelianHeightsNs14 g ℚ) (𝔨 : Lie g) (B : Submodule ℚ (OptimalSubvarieties.MatrixLinearNs2262 g r ℚ)) (T : ArtinGaloisNs1088 (g + r)) : Prop where
  adj : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε
  det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)
  s1 : MatrixLinearNs1724 𝔨.toSubmodule N
  s2 : MatrixLinearNs1724 B N
  linear_recurrence_eq_lem_486 : ∀ a ∈ 𝔨, ε * a = a
  linear_recurrence_eq_lem_500 : ∀ b ∈ B, ε * b = b
  det_deriv_eq_lem_6 : coreArithmeticDef_926 ℝ ε * artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔨
  core_arithmetic_eq_lem_15176 : coreArithmeticDef_926 ℝ ε * polynomial_rings_eq_lem_2610 T ∈ submoduleMatrixSubmoduleDef ℝ B
  matrix_linear_prop_of_submodule_lem_68 : IsMatrixLinearSubsetPred2 ⊥ (mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B)) T

theorem matrix_linear_mem_of_submodule_matrix_lem_26 {m n : Type} [Fintype m] {U : Submodule ℚ (Matrix m n ℚ)} {ε : Matrix m m ℚ} (h : ∀ b ∈ U, ε * b = b) :
    ∀ Y ∈ submoduleMatrixSubmoduleDef ℝ U, coreArithmeticDef_926 ℝ ε * Y = Y := fun _ y => LinearMap.eqOn_span (f := matrixLinearDef_444 (coreArithmeticDef_926 ℝ ε)) (g := LinearMap.id) (by
  rintro _ ⟨b, hb, rfl⟩; exact (matrix_eq_lem_2582 ε b).symm.trans (congrArg (coreArithmeticDef_926 ℝ) (h b hb))) y
theorem matrix_linear_exists_lem_574 (E : Ext) (F : MatrixLinearNs718) {N : ℕ} {T : ArtinGaloisNs1088 (g + r)} (m : T ∈ absDef_574 g r) (h : MatrixLinearNs1842.CutOutInWeight N T) :
    ∃ β ε 𝔨 B, IsMatrixLinearMemPred2 β ∧ CoreArithmeticNs3878 (2 * N * N) β ∧ CoreArithmeticNs3798 (N ^ 2) ε ∧ ε * ε = ε ∧ ε ≠ 0 ∧ CoreArithmeticNs3552 N ε 𝔨 B (artinGaloisDef_1512 β T) := by
  obtain ⟨e, 𝔨, B, v₀, MatrixLinearNs996, e1, e2, be, -, sk, s1, s2, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, det_deriv_eq_lem_6, core_arithmetic_eq_lem_15176, abelianHeightsDef_260, complexAnalyticDef_38⟩ := h
  have det_eq_lem_342 : CoreArithmeticNs1322 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B) := ⟨sk, fun S hS => MatrixLinearNs1842.G.submodule_abs_mem_lem_10 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (linear_recurrence_eq_lem_486 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, PolynomialRingsNs498, MatrixLinearNs2180⟩ := F.matrixLinearDef_936 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := MatrixLinearNs2180 T m
  have WittSubspaceWeightNs10 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have un : ∀ {κ : Type} (b : Matrix (artinGaloisDef_1040 g) κ ℚ), combinatoricsGraphDef_32 e * b = N • b → ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) * b = b := fun b k => by
    rw [Matrix.smul_mul, k, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ WittSubspaceWeightNs10]
  have complexAnalyticDef_42 : ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) * ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) = (N : ℚ)⁻¹ • combinatoricsGraphDef_32 e := by
    rw [Matrix.mul_smul, un (combinatoricsGraphDef_32 e) (by rw [← PolynomialRingsNs244.matrix_eq_lem_772, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e)]
  have ad : ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e)ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) := by
    have := congrArg combinatoricsGraphDef_32 e2
    rw [PolynomialRingsNs244.matrix_eq_lem_772, PolynomialRingsNs244.matrix_eq_lem_772, show combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ from map_J (Fin g) (Int.castRingHom ℚ)] at this
    rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this
  have matrix_linear_le_lem_2338 : CoreArithmeticNs3798 (N ^ 2) ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) := ⟨N, e, MatrixLinearNs996, Nat.le_self_pow two_ne_zero N,
    MatrixLinearNs1842.G.val_abs_le_lem_4.1 (by exact_mod_cast be), (smul_inv_smul₀ WittSubspaceWeightNs10 _).symm⟩
  have mvpolyPolyDef_950 : coreArithmeticDef_926 ℝ ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) * artinGaloisDef_132 (tau_2 T) ∈ matrixLinearDef_666 𝔨 := by
    rw [matrix_eq_lem_1316, smul_mul_assoc]; exact Submodule.smul_mem _ _ det_deriv_eq_lem_6
  have v1 : coreArithmeticDef_926 ℝ ((N : ℚ)⁻¹ • combinatoricsGraphDef_32 e) * polynomial_rings_eq_lem_2610 T - submoduleMatrixMatrixDef_2 ((N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ)) ∈ submoduleMatrixSubmoduleDef ℝ B := by
    convert Submodule.smul_mem _ (((N : ℚ)⁻¹ : ℚ) : ℝ) core_arithmetic_eq_lem_15176 using 1
    rw [matrix_eq_lem_1316, smul_sub, Matrix.smul_mul]
    congr 1
    ext; simp [submoduleMatrixMatrixDef_2]
  have mvpoly_poly_eq_lem_1986 := fun a ha => un a (linear_recurrence_eq_lem_486 a ha).1
  have polynomial_rings_eq_lem_4406 := fun a ha => un a (linear_recurrence_eq_lem_500 a ha).1
  generalize (N : ℚ)⁻¹ • combinatoricsGraphDef_32 e = ε at complexAnalyticDef_42 ad matrix_linear_le_lem_2338 mvpolyPolyDef_950 v1 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  have u1 : ∀ Y ∈ matrixLinearDef_666 𝔨, coreArithmeticDef_926 ℝ ε * Y = Y := matrix_linear_mem_of_submodule_matrix_lem_26 (U := 𝔨.toSubmodule) mvpoly_poly_eq_lem_1986
  have core_arithmetic_eq_lem_20322 : ∀ b ∈ submoduleMatrixSubmoduleDef ℝ B, coreArithmeticDef_926 ℝ ε * b = b := matrix_linear_mem_of_submodule_matrix_lem_26 polynomial_rings_eq_lem_4406
  have v2 : coreArithmeticDef_926 ℝ ε * polynomial_rings_eq_lem_2610 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 ((N : ℚ)⁻¹ • v₀.map Int.cast) 0)⁻¹ T) ∈ submoduleMatrixSubmoduleDef ℝ B := by
    rwa [← core_arithmetic_eq_lem_20322 _ v1, Matrix.mul_sub, ← Matrix.mul_assoc, ← matrix_eq_lem_2582, complexAnalyticDef_42, ← Matrix.mul_sub, ← matrix_linear_lt_lem_352] at v1
  refine ⟨_, ε, 𝔨, B, (F.val_fld_2816 g r _ p).1, (core_arithmetic_prop_lem_1646 (matrix_eq_lem_2446 MatrixLinearNs996) (by simpa using (CoreArithmeticNs3878.int v₀).core_arithmetic_eq_lem_300 MatrixLinearNs996) (matrix_lt_lem_132 MatrixLinearNs996)).core_arithmetic_eq_lem_90 p.1,
    matrix_linear_le_lem_2338, complexAnalyticDef_42, fun z => ?_, ad, det_eq_lem_342, s1, s2, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, matrix_linear_le_lem_2088.symm ▸ mvpolyPolyDef_950, v2, F.matrix_linear_prop_of_submodule_lem_68 E.fr.val_fld_1586 E.artin_galois_le_lem_818.2.2.2.2.2.2 t1
      (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) det_eq_lem_342 (ε := coreArithmeticDef_926 ℝ ε) (by
        have := congrArg (coreArithmeticDef_926 ℝ) ad
        rwa [matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436] at this) u1 core_arithmetic_eq_lem_20322 (fun b hb => ?_) (matrix_linear_le_lem_2088.symm ▸ mvpolyPolyDef_950) v2 (matrix_linear_le_lem_2088 ▸ abelianHeightsDef_260) (matrix_linear_le_lem_2088 ▸ complexAnalyticDef_38)⟩
  · obtain ⟨τ', x, y⟩ := complexAnalyticDef_38
    have := u1 _ x.2
    rw [z, MatrixLinearNs1842.G.matrix_eq_zero_lem_274, zero_mul] at this
    exact y ((F.l1 g).2.1 x.1 m.2 (sub_eq_zero.1 this.symm))
  · rw [(F.val_fld_2816 g r _ p).2.2.1 _ _ t1, t2, PolynomialRingsNs498 _ _ _ MatrixLinearNs1842.G.tendsto_sum_mem_lem_12]
    have := add_mem (linear_recurrence_eq_lem_500 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : OptimalSubvarieties.subsetEqualIndicator g _ ≤ tensorLiouvilleDef_70 (submoduleAbsDef_24 r) T)
      (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
        ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
    rw [F.matrix_linear_eq_lem_3628] at this
    generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
    simpa [show matrixLinearDef_962 b₀ 0 = 0 by simp [matrixLinearDef_962]] using this

theorem matrix_linear_prop_of_abs_lem_10 {m n m' n' : Type} (φ : Matrix m n ℚ →ₗ[ℚ] Matrix m' n' ℚ) {U : Submodule ℚ (Matrix m n ℚ)}
    {V : Submodule ℚ (Matrix m' n' ℚ)} {N K : ℕ} (h : MatrixLinearNs1724 U N) (e : ∀ x, x ∈ V ↔ ∃ a ∈ U, φ a = x) {t : ℚ} (t0 : t ≠ 0)
    (b : ∀ a, MatrixLinearNs1146 N a → MatrixLinearNs1146 K (t • φ a)) : MatrixLinearNs1724 V K := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := (e x).1 hx
  refine submodule_mem_lem_272 φ (fun y z => (Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span ?_)) (h ha)
  exact ⟨V.smul_mem t ((e _).2 ⟨y, z.1, rfl⟩), b y z.2⟩
theorem matrix_linear_eq_lem_11168 {R : Type} [CommRing R] {ε Y : AbelianHeightsNs14 g R} (e : εᵀ * J (Fin g) R = J (Fin g) R * ε) (a : PolynomialRingsNs660 Y)
    (b : PolynomialRingsNs660 (ε * Y)) : Y * ε = ε * Y := by
  unfold PolynomialRingsNs660 at a b
  rw [transpose_mul] at b
  linear_combination (norm := noncomm_ring) J_squared (Fin g) R * (Y * ε - ε * Y) - J (Fin g) R * a * ε
    + J (Fin g) R * b - J (Fin g) R * Yᵀ * e

theorem matrix_linear_exists_of_card_lem_4 (E : Ext) (F : MatrixLinearNs718) (hD : IsMvpolyPolyExistsPred176) {N P D : ℕ} {ε α : AbelianHeightsNs14 (g₀ + g₁) ℚ} {𝔨 B} {T : ArtinGaloisNs1088 ((g₀ + g₁) + r)}
    (C : CoreArithmeticNs3552 N ε 𝔨 B T) (s : α ∈ symplecticGroup (Fin (g₀ + g₁)) ℚ) (e : α * ε = up (Fin.natAdd g₀) 1 * α) (CoreArithmeticNs646 : 0 < D)
    (hα : MatrixLinearNs1146 (P ^ 1) ((D : ℚ) • α)) (BinaryPolynomial : 2 ≤ P) (hn : Fintype.card (artinGaloisDef_1040 (g₀ + g₁)) ≤ P) (hN : N ≤ P ^ 1) :
    ∃ T₀ ∈ absDef_574 g₀ r, ∃ T₁ ∈ absDef_574 g₁ r, ∃ h_step_hyp_8440 B₁, artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 α 0 0) T = core_arithmetic_eq_lem_10620 T₀ T₁ ∧ IsSubmoduleSubmoduleEqPred (P ^ 9) h_step_hyp_8440 B₁ (IsSubmoduleAbsSubmoduleExistsPred10 B) ∧
      MatrixLinearNs2372.ConvexMeasureNs1540 h_step_hyp_8440 (tau_2 T₁) ∧ polynomial_rings_eq_lem_2610 T₁ ∈ submoduleMatrixSubmoduleDef ℝ B₁ ∧ CoreArithmeticNs1380 h_step_hyp_8440 B₁ (IsSubmoduleAbsSubmoduleExistsPred10 B) (core_arithmetic_eq_lem_10620 T₀ T₁) := by
  have hh := Fin.natAdd_injective g₁ g₀
  have m := C.matrix_linear_prop_of_submodule_lem_68.1.1
  have d := SymplecticGroup.symplectic_det s
  have u : ∀ {a b : ℕ}, a ≤ b → P ^ a ≤ P ^ b := Nat.pow_le_pow_right (by omega)
  have D1 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs646.ne'
  have ii : MatrixLinearNs1146 (P ^ 0) (convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀)) := ⟨convexMeasureDef_4 ℤ _, fun x y => by
    simp only [convexMeasureDef_4, submatrix_apply, one_apply]; split_ifs <;> simp, matrix_inj_abs_le_lem (Int.castRingHom ℚ) _⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Matrix (artinGaloisDef_1040 g₁) (artinGaloisDef_1040 (g₀ + g₁)) ℚ, (convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀))ᵀ * α = ψ := ⟨_, rfl⟩
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : Matrix (artinGaloisDef_1040 (g₀ + g₁)) (artinGaloisDef_1040 g₁) ℚ, α⁻¹ * convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀) = ψ' := ⟨_, rfl⟩
  have core_arithmetic_le_lem_4728 : MatrixLinearNs1146 (P ^ 2) ((D : ℚ) • ψ) := by rw [← hψ, ← Matrix.mul_smul]; exact ii.mvpoly_poly_eq_lem_4.mul hn hα
  have core_arithmetic_le_lem_2850 : MatrixLinearNs1146 (P ^ 4) ((D : ℚ) • ψ') := by
    have := ((matrix_abs_lt_lem_74.mvpoly_poly_eq_lem_14.mul hn hα.mvpoly_poly_eq_lem_4).mul hn matrix_abs_lt_lem_74).mul hn ii
    rwa [transpose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, ← SymplecticGroup.inv_eq_symplectic_inv _ s,
      hψ'] at this
  have core_arithmetic_ne_zero_lem_70 : convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀) * ψ = α * ε := by rw [e, ← hψ, up, Matrix.mul_one, Matrix.mul_assoc]
  have p1 : ψ' * ψ = ε := by rw [← hψ', Matrix.mul_assoc, core_arithmetic_ne_zero_lem_70, nonsing_inv_mul_cancel_left _ _ d]
  have p2 : ψ * ε = ψ := by
    nth_rewrite 1 [← hψ]
    rw [Matrix.mul_assoc, ← core_arithmetic_ne_zero_lem_70, ← Matrix.mul_assoc, core_arithmetic_eq_of_inj_lem_44 hh, Matrix.one_mul]
  have matrix_linear_le_lem_512 : ψ' * (convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀))ᵀ = ε * α⁻¹ := by
    rw [← p1, ← hψ, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ d, Matrix.mul_one]
  have core_arithmetic_iff_lem_736 : ψᵀ * J (Fin g₁) ℚ = J (Fin (g₀ + g₁)) ℚ * ψ' := by
    rw [← hψ, ← hψ', transpose_mul, transpose_transpose, Matrix.mul_assoc, ← matrix_eq_lem_804, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    nth_rewrite 2 [← SymplecticGroup.mem_iff'.1 s]
    rw [mul_nonsing_inv_cancel_right _ _ d]
  have matrix_linear_eq_lem_10522 : J (Fin g₁) ℚ * ψ = ψ'ᵀ * J (Fin (g₀ + g₁)) ℚ := by simpa [J_transpose] using congrArg transpose core_arithmetic_iff_lem_736
  have linear_recurrence_eq_lem_844 : ∀ a ∈ 𝔨, a * ε = a := fun a h =>
    (matrix_linear_eq_lem_11168 C.adj (C.det_eq_lem_342.1 a h) ((C.linear_recurrence_eq_lem_486 a h).symm ▸ C.det_eq_lem_342.1 a h)).trans (C.linear_recurrence_eq_lem_486 a h)
  have mm : ∀ {κ : Type} (a : AbelianHeightsNs14 (g₀ + g₁) ℚ) (x : Matrix (artinGaloisDef_1040 (g₀ + g₁)) κ ℚ), ε * x = x →
      ψ * a * ψ' * (ψ * x) = ψ * (a * x) := fun a x h => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1, h, Matrix.mul_assoc]
  obtain ⟨h_step_hyp_8440, h_step_hyp_46028⟩ : ∃ h_step_hyp_8440 : Lie g₁, ∀ x, x ∈ h_step_hyp_8440 ↔ ∃ a ∈ 𝔨, ψ * a * ψ' = x :=
    ⟨matrixLinearDef_438 _ ⟨0, zero_mem _, by simp⟩
      (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, by rw [Matrix.mul_add, Matrix.add_mul]⟩)
      (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔨.smul_mem c x, by rw [Matrix.mul_smul, Matrix.smul_mul]⟩)
      (by
        rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩
        refine ⟨_, matrix_linear_mem_of_submodule_lem_232 x y, ?_⟩
        rw [← Matrix.mul_assoc _ (ψ * b), ← Matrix.mul_assoc _ (ψ * a), mm a b (C.linear_recurrence_eq_lem_486 b y), mm b a (C.linear_recurrence_eq_lem_486 a x),
          Matrix.mul_sub, Matrix.sub_mul]), fun _ => Iff.rfl⟩
  have matrix_det_ne_zero_of_lin_indep_lem_4 : ∀ b ∈ B, ∀ b' : OptimalSubvarieties.MatrixLinearNs2262 (g₀ + g₁) r ℚ, (ψ * b')ᵀ * J (Fin g₁) ℚ * (ψ * b) = b'ᵀ * J (Fin (g₀ + g₁)) ℚ * b :=
    fun b h b' => by
    rw [transpose_mul, Matrix.mul_assoc b'ᵀ, core_arithmetic_iff_lem_736, ← Matrix.mul_assoc b'ᵀ, Matrix.mul_assoc, ← Matrix.mul_assoc ψ', p1,
      C.linear_recurrence_eq_lem_500 b h]
  have det_eq_lem_342 : CoreArithmeticNs1322 h_step_hyp_8440 (B.map (matrixLinearDef_444 ψ)) (IsSubmoduleAbsSubmoduleExistsPred10 B) := ⟨fun x h => by
      obtain ⟨a, y, rfl⟩ := (h_step_hyp_46028 x).1 h
      have := congrArg (ψ'ᵀ * · * ψ') (C.det_eq_lem_342.1 a y)
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at this
      rw [PolynomialRingsNs660, transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, core_arithmetic_iff_lem_736, ← Matrix.mul_assoc (J _ ℚ),
        ← Matrix.mul_assoc (J _ ℚ), matrix_linear_eq_lem_10522]
      simpa only [Matrix.mul_assoc] using this, C.det_eq_lem_342.2.1, fun x h _ ⟨b, y, z⟩ => by
      obtain ⟨a, w, rfl⟩ := (h_step_hyp_46028 x).1 h
      exact ⟨_, C.det_eq_lem_342.2.2.1 a w b y, z ▸ (mm a b (C.linear_recurrence_eq_lem_500 b y)).symm⟩, by
      rintro _ ⟨b, x, rfl⟩ _ ⟨b', y, rfl⟩
      exact Submodule.subset_span ⟨b, x, b', y, congrArg₂ _ (matrix_det_ne_zero_of_lin_indep_lem_4 b x b') (matrix_det_ne_zero_of_lin_indep_lem_4 b' y b)⟩⟩
  obtain ⟨a1, a2, a3, -⟩ := matrix_linear_eq_lem_11750 E s (0 : OptimalSubvarieties.MatrixLinearNs2262 _ r ℚ) isSymm_zero m
  have core_arithmetic_iff_lem_206 : coreArithmeticDef_926 ℝ α⁻¹ * coreArithmeticDef_926 ℝ α = 1 := by rw [← matrix_eq_lem_2582, nonsing_inv_mul _ d, MatrixLinearNs1842.G.matrix_eq_lem_2794]
  have h_step_hyp_44016 : artinGaloisDef_132 (tau_2 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 α 0 0) T)) = coreArithmeticDef_926 ℝ α * artinGaloisDef_132 (tau_2 T) * coreArithmeticDef_926 ℝ α⁻¹ := by
    rw [a2, (((F.sqrtNormIntegralDef _).2.2.2 α s).2 (tau_2 T) m.2).2.1, ← inv_eq_left_inv core_arithmetic_iff_lem_206]; rfl
  have ir : coreArithmeticDef_926 ℝ (convexMeasureDef_4 ℚ (@Fin.natAdd g₁ g₀)) = convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀) := matrix_inj_abs_le_lem (Rat.castHom ℝ) _
  have witt_subspace_eq_lem_336 : (convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀))ᵀ * coreArithmeticDef_926 ℝ α = coreArithmeticDef_926 ℝ ψ * coreArithmeticDef_926 ℝ ε := by rw [← matrix_eq_lem_2582, p2, ← hψ, matrix_eq_lem_2582, ← ir]; rfl
  obtain ⟨T₀, m₀, T₁, m₁, eT⟩ := (hD g₀ g₁ r).2 _ a1 (by
    have x : up (Fin.natAdd g₀) (1 : AbelianHeightsNs14 g₁ ℝ) = coreArithmeticDef_926 ℝ α * coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ α⁻¹ := by
      rw [← matrix_eq_lem_2582, ← matrix_eq_lem_2582, e, mul_nonsing_inv_cancel_right _ _ d]
      exact ((matrix_eq_lem_1210 (Rat.castHom ℝ) 1).trans (congrArg _ MatrixLinearNs1842.G.matrix_eq_lem_2794)).symm
    have y := matrix_linear_eq_lem_11168 (ε := coreArithmeticDef_926 ℝ ε) (by
      have := congrArg (coreArithmeticDef_926 ℝ) C.adj
      rwa [matrix_eq_lem_2582, matrix_eq_lem_2582, abs_lt_lem_436] at this) ((F.l1 _).1 (tau_2 T) m.2).2.1 (ComplexAnalyticNs108.G.submodule_abs_mem_lem_8 E.fr.val_fld_1586 C.det_eq_lem_342.1 C.det_deriv_eq_lem_6)
    rw [h_step_hyp_44016, x]
    linear_combination (norm := noncomm_ring) coreArithmeticDef_926 ℝ α * artinGaloisDef_132 (tau_2 T) * core_arithmetic_iff_lem_206 * coreArithmeticDef_926 ℝ ε * coreArithmeticDef_926 ℝ α⁻¹ + coreArithmeticDef_926 ℝ α * y * coreArithmeticDef_926 ℝ α⁻¹
      - coreArithmeticDef_926 ℝ α * coreArithmeticDef_926 ℝ ε * core_arithmetic_iff_lem_206 * artinGaloisDef_132 (tau_2 T) * coreArithmeticDef_926 ℝ α⁻¹)
  obtain ⟨-, c1, c2, -⟩ := (hD g₀ g₁ r).1 _ m₀ _ m₁
  replace c2 : polynomial_rings_eq_lem_2610 (core_arithmetic_eq_lem_10620 T₀ T₁) = convexMeasureDef_4 ℝ (@Fin.castAdd g₀ g₁) * polynomial_rings_eq_lem_2610 T₀ + convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀) * polynomial_rings_eq_lem_2610 T₁ := c2
  have sum_eq_lem_1946 := abs_eq_zero_lem_196 (R := ℝ) fun (x : Fin g₁) (y : Fin g₀) => (zmod_ne_lem_10 y x).symm
  refine ⟨T₀, m₀, T₁, m₁, h_step_hyp_8440, _, eT, ⟨det_eq_lem_342, matrix_linear_prop_of_abs_lem_10 (submodule_iff_lem_122 ψ' ∘ₗ matrixLinearDef_444 ψ) C.s1 h_step_hyp_46028 (mul_ne_zero D1 D1) fun a h => ?_,
    matrix_linear_prop_of_abs_lem_10 (matrixLinearDef_444 ψ) C.s2 (fun _ => Iff.rfl) D1 fun a h => ?_, fun S h => submodule_mem_lem_272 .id ?_ h⟩, ⟨m₁.2, det_eq_lem_342.1, ?_⟩, ?_,
    fun X x => ⟨x.1, ?_⟩⟩
  · have := (core_arithmetic_le_lem_4728.mul hn (h.up hN)).mul hn core_arithmetic_le_lem_2850
    rwa [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at this
  · have := (core_arithmetic_le_lem_4728.mul hn (h.up hN)).up (u (show _ ≤ 9 by omega))
    rwa [Matrix.smul_mul] at this
  · rintro _ ⟨b, x, b', y, rfl⟩
    change (matrixDef_206 ℚ).flip b' b ∈ _
    refine submodule_mem_lem_272 _ (fun b z => ?_) (C.s2 x)
    change matrixDef_206 ℚ b b' ∈ _
    refine submodule_mem_lem_272 _ (fun b' z' => Submodule.subset_span ?_) (C.s2 y)
    exact ⟨Submodule.subset_span ⟨b, z.1, b', z'.1, rfl⟩, ((MatrixLinearNs1146.up z.2 hN).matrixLinearDef_962 BinaryPolynomial hn (MatrixLinearNs1146.up z'.2 hN)).up (u (by omega))⟩
  · have := congrArg ((convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀))ᵀ * · * convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀)) (c1.symm.trans (eT ▸ h_step_hyp_44016))
    beta_reduce at this
    rw [Matrix.mul_add, Matrix.add_mul, matrix_inj_eq_lem_46 hh, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sum_eq_lem_1946, Matrix.zero_mul,
      Matrix.zero_mul, Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, witt_subspace_eq_lem_336, Matrix.mul_assoc, ← ir,
      ← matrix_eq_lem_2582 α⁻¹, hψ', Matrix.mul_assoc (coreArithmeticDef_926 ℝ ψ) (coreArithmeticDef_926 ℝ ε)] at this
    rw [this]
    exact matrix_linear_mem_of_submodule_matrix_lem_44 (U := 𝔨.toSubmodule) (submodule_iff_lem_122 (coreArithmeticDef_926 ℝ ψ') ∘ₗ matrixLinearDef_444 (coreArithmeticDef_926 ℝ ψ)) (submoduleMatrixSubmoduleDef ℝ h_step_hyp_8440.toSubmodule) (fun a h => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (U := h_step_hyp_8440.toSubmodule) ((h_step_hyp_46028 _).2 ⟨a, h, rfl⟩)
      rwa [matrix_eq_lem_2582, matrix_eq_lem_2582] at this) _ C.det_deriv_eq_lem_6
  · have := congrArg ((convexMeasureDef_4 ℝ (@Fin.natAdd g₁ g₀))ᵀ * ·) (c2.symm.trans (eT ▸ a3))
    beta_reduce at this
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sum_eq_lem_1946, core_arithmetic_eq_of_inj_lem_44 hh, Matrix.zero_mul, zero_add, Matrix.one_mul,
      show submoduleMatrixMatrixDef_2 (0 : OptimalSubvarieties.MatrixLinearNs2262 _ r ℚ) = 0 from MatrixLinearNs1842.G.matrix_eq_zero_lem_274, add_zero, ← Matrix.mul_assoc, show toR α = coreArithmeticDef_926 ℝ α from rfl, witt_subspace_eq_lem_336,
      Matrix.mul_assoc] at this
    rw [this]
    exact matrix_linear_mem_of_submodule_matrix_lem_44 (matrixLinearDef_444 (coreArithmeticDef_926 ℝ ψ)) _ (fun a h => by
      have := submodule_matrix_mem_lem_40 (K := ℝ) (U := B.map (matrixLinearDef_444 ψ)) (A := ψ * a) ⟨a, h, rfl⟩
      rwa [matrix_eq_lem_2582] at this) _ C.core_arithmetic_eq_lem_15176
  · have p := matrix_linear_mem_lem_1944 E s (0 : OptimalSubvarieties.MatrixLinearNs2262 _ r ℚ) isSymm_zero
    obtain ⟨𝔫, c⟩ := MatrixLinearNs1842.G.matrix_linear_exists_of_det_lem_2 (SymplecticGroup.symplectic_det p.1) (mk false 𝔨 B (IsSubmoduleAbsSubmoduleExistsPred10 B))
    have i := (F.matrix_linear_prop_lem_2406 p c C.matrix_linear_prop_of_submodule_lem_68).2.1
    rw [eT] at i
    refine linear_recurrence_iff_lem_90 (sup_le le_rfl fun A h => ?_) (i ⟨x.1, linear_recurrence_iff_lem_90 (fun A h => ?_) x.2⟩).2
    · obtain ⟨S, y, rfl⟩ := (core_arithmetic_iff_lem_988 E).1 h
      rw [(Submodule.mem_bot ℚ).1 y, matrix_linear_eq_zero_lem_534 E.artin_galois_le_lem_818.1]
      exact zero_mem _
    · obtain ⟨_, y, rfl⟩ := (matrix_linear_iff_of_inj_lem_6 (inj_lt_lem_26 hh)).1 h
      obtain ⟨_, core_arithmetic_le_lem_1694, _, ⟨v, y2, rfl⟩, S, h_val_hyp_172, rfl⟩ := (matrix_linear_iff_lem_86 E det_eq_lem_342).1 y
      obtain ⟨a, IsWittSubspaceLtPred50, rfl⟩ := (h_step_hyp_46028 _).1 core_arithmetic_le_lem_1694
      have := (c _).1 ((matrix_linear_iff_lem_86 E C.det_eq_lem_342).2 ⟨a, IsWittSubspaceLtPred50, v, y2, S, h_val_hyp_172, rfl⟩)
      rw [core_arithmetic_eq_lem_15342 E s 0 isSymm_zero 0 (C.det_eq_lem_342.1 a IsWittSubspaceLtPred50)] at this
      change up _ (linearRecurrenceDef 0 _ (ψ * v) S) ∈ _
      rw [core_arithmetic_eq_lem_22468, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, core_arithmetic_ne_zero_lem_70, Matrix.mul_assoc _ ψ', matrix_linear_le_lem_512,
        Matrix.mul_assoc α ε a, C.linear_recurrence_eq_lem_486 a IsWittSubspaceLtPred50, Matrix.mul_assoc α ε v, C.linear_recurrence_eq_lem_500 v y2, ← Matrix.mul_assoc, Matrix.mul_assoc α a ε,
        linear_recurrence_eq_lem_844 a IsWittSubspaceLtPred50]
      simpa [matrixLinearDef_962] using this

theorem matrix_linear_eq_lem_13982 (val_fld_3294 : IsMatrixLinearIffPred28) (val_fld_146 : IsMatrixLinearIffPred48) : IsMatrixLinearEqPred1156 := by
  intro E hS _ hD _ g r
  have F : MatrixLinearNs718 := ⟨E.fr.val_fld_5668, E.fr.hL2, E.artin_galois_le_lem_818.1, E.artin_galois_le_lem_818.2.1, E.artin_galois_le_lem_818.2.2.1, E.artin_galois_le_lem_818.2.2.2.1, E.artin_galois_le_lem_818.2.2.2.2.1, E.artin_galois_le_lem_818.2.2.2.2.2.1, val_fld_3294, val_fld_146⟩
  obtain ⟨cS, hS⟩ := hS g
  have polynomial_rings_eq_lem_3520 := (((CoreArithmeticInjNs2.const (Fintype.card (artinGaloisDef_1040 g))).add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).add (((CoreArithmeticInjNs2.polynomial_rings_eq_lem_6.pow 2).add CoreArithmeticInjNs2.IsCoreArithmeticEqPred2).pow cS)).add CoreArithmeticInjNs2.polynomial_rings_eq_lem_6
  obtain ⟨c, hc⟩ := (polynomial_rings_eq_lem_3520.pow 9).add (((CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul polynomial_rings_eq_lem_3520).mul polynomial_rings_eq_lem_3520).mul ((CoreArithmeticInjNs2.IsCoreArithmeticEqPred2.mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6).mul CoreArithmeticInjNs2.polynomial_rings_eq_lem_6))
  refine ⟨c, fun X T m ⟨γ, N, hγ, hN, matrix_linear_le_lem_368⟩ => ?_⟩
  obtain ⟨β, ε, 𝔨, B, pβ, h_step_hyp_31182, matrix_linear_le_lem_2338, complexAnalyticDef_42, e0, C⟩ := matrix_linear_exists_lem_574 E F (F.matrix_linear_mem_lem_830 m hγ).1 matrix_linear_le_lem_368
  obtain ⟨k, convex_measure_eq_lem_6468, α, s, ⟨D, A, CoreArithmeticNs646, PolynomialRingsNs2250, mvpoly_poly_card_le_lem_30, eA⟩, e⟩ := hS _ ε matrix_linear_le_lem_2338 complexAnalyticDef_42 C.adj
  obtain ⟨g₁, rfl⟩ := Nat.exists_eq_add_of_le convex_measure_eq_lem_6468
  have dg : (diagonal fun i : artinGaloisDef_1040 (k + g₁) => if k ≤ ((Sum.elim id id i : Fin (k + g₁)) : ℕ) then (1 : ℚ) else 0) =
      up (Fin.natAdd k) 1 := by
    rw [← Matrix.mul_one (diagonal _), ← core_arithmetic_eq_lem_9026 k g₁, mul_add, tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _), tensor_liouville_le_lem_250 (core_arithmetic_lt_lem_838 _ _), mul_one,
      mul_one]
    refine (congrArg₂ _ ((congrArg _ ?_).trans tensor_liouville_eq_lem_944) (congrArg _ ?_)).trans (zero_add _)
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_neg a.isLt.not_ge))).trans diagonal_zero
    · exact (congrArg diagonal (funext (by rintro (a | a) <;> exact if_pos (Nat.le_add_right _ _)))).trans diagonal_one
  rw [dg] at e
  obtain ⟨P, hP⟩ : ∃ P, Fintype.card (artinGaloisDef_1040 (k + g₁)) + 2 + (N ^ 2 + 2) ^ cS + N = P := ⟨_, rfl⟩
  obtain ⟨T₀, m₀, T₁, m₁, h_step_hyp_8440, B₁, eT, t, r1⟩ := matrix_linear_exists_of_card_lem_4 E F hD (P := P) C s e CoreArithmeticNs646
    (MatrixLinearNs1146.up (show MatrixLinearNs1146 ((N ^ 2 + 2) ^ cS) _ from ⟨A, mvpoly_poly_card_le_lem_30, eA⟩) (by rw [pow_one]; omega)) (by omega) (by omega)
    (by rw [pow_one]; omega)
  have p := matrix_linear_mem_lem_1944 E s (0 : OptimalSubvarieties.MatrixLinearNs2262 _ r ℚ) isSymm_zero
  refine ⟨k, g₁, P ^ 9 + 2 * P * P * (2 * N * N), rfl, Nat.pos_of_ne_zero fun z => e0 ?_, ?_, combinatorics_graph_eq_lem_20 α 0 0 * β * combinatoricsGraphDef_32 γ.1,
    _, T₀, m₀, T₁, m₁, h_step_hyp_8440, B₁, _, matrix_linear_eq_lem_7362 (matrix_linear_eq_lem_7362 p pβ) (F.polynomialRingsDef_1072 hγ),
    ((core_arithmetic_prop_lem_1646 ⟨CoreArithmeticNs646, A, eA⟩ (matrix_lt_lem_132 CoreArithmeticNs646) (matrix_lt_lem_132 CoreArithmeticNs646)).mul h_step_hyp_31182).mul (CoreArithmeticNs3878.int γ.1), ?_, ?_, matrix_linear_prop_of_submodule_lem_6 t (Nat.le_add_right _ _), r1⟩
  · subst z
    rw [Subsingleton.elim (1 : AbelianHeightsNs14 0 ℚ) 0, tensor_liouville_eq_lem_944, zero_mul] at e
    rw [← nonsing_inv_mul_cancel_left _ ε (SymplecticGroup.symplectic_det s), e, mul_zero]
  · have MatrixLinearNs996 := Nat.cast_nonneg (α := ℝ) N
    refine le_trans ?_ ((hc (N + 2) (by linarith)).2.trans (pow_le_pow_left₀ (by linarith) (by linarith) c))
    have : (N : ℝ) ≤ N + 2 := by linarith
    generalize (N : ℝ) + 2 = W at this
    have CoreArithmeticNs2152 := MatrixLinearNs996.trans this
    rw [← hP]
    push_cast
    gcongr
  · have : D ≤ P := by omega
    rw [mul_one]
    exact le_add_left (by gcongr)
  · change artinGaloisDef_1512 _ T = _
    rw [((F.val_fld_1812 _ r T m).2.2.2 _ (F.polynomialRingsDef_1072 hγ)).2.2 _ (matrix_linear_eq_lem_7362 p pβ), ← F.matrix_linear_eq_lem_6006,
      ((F.val_fld_1812 _ r _ (F.matrix_linear_mem_lem_830 m hγ).1).2.2.2 _ pβ).2.2 _ p, eT]
end OptimalSubvarieties.MatrixLinearNs1698
