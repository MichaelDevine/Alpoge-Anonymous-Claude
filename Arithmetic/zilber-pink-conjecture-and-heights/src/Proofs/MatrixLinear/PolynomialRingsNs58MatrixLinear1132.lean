import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearEq
import Proofs.PolynomialRings.PolynomialRingsNs58AbsSubset32

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial ArtinGaloisNs298.PolynomialRingsNs58
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem matrix_linear_prop_lem_1132 (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (pu : IsMatrixLePred6) (tr : AbsStruct106)
    (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hb : ConvexMeasureNs1604) (mvpolyPolyDef_182 : OptimalSubvarieties.ArtinGaloisStruct8) (core_arithmetic_eq_lem_23704 : AbsStruct78) (matrixDef_896 : IsDiffOnDiffMatrixLePred) {g r M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
    (G : CoreArithmeticNs3170 g M c 𝒯) (MatrixLinearNs996 : 0 < N) (val_iff_lem_160 : N ∣ M) (D : TensorLiouvilleNs16 g r M ⊥)
    (sp : F.Spec (absDef_574 g r) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))}
    (h1 : ∀ γ ∈ Γ, MatrixLinearNs1276 γ) (hN : ∀ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) :
    F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 = F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) ∧ IsPolynomialRingsPropPred52 (absDef_574 g r) (absDef_574 g r) (co M) (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹)
      D.PolynomialRingsNs272 (IsMatrixAbsSumExistsPred4 Γ) (IsMatrixLinearExistsPred438 Γ) (IsMatrixLinearExistsPred106 Γ) {Y | ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ Y = submoduleAbsDef 𝔥 T} := by
  have H : MatrixLinearNs44 := ⟨linear_recurrence_eq_lem_96.val_fld_4024, linear_recurrence_eq_lem_96.val_fld_3636, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩
  have hΓ : IsMatrixLinearExistsPred32 Γ := ⟨h1, N, MatrixLinearNs996, hN⟩
  have hM : 0 < M := G.polynomial_rings_prop_lem_952.1
  have s0 := D.symm
  have coreArithmeticDef_2492 := hb g r M c 𝒯 G
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := mvpolyPolyDef_182 g r M c 𝒯 G
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have core_arithmetic_le_lem_4728 := polynomial_rings_eq_lem_7350 (g := g) (r := r) (inv_mul_cancel₀ n)
  have core_arithmetic_le_lem_2850 := polynomial_rings_eq_lem_7350 (g := g) (r := r) (mul_inv_cancel₀ n)
  have matrix_linear_le_lem_2338 := fun t T (h : T ∈ absDef_574 g r) => (H.polynomial_rings_mem_lem_494 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), subsetEqualIndicator g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  have mvpoly_poly_eq_lem_1066 : F.Closed2 (absDef_574 g r) D.polynomial_rings_iff_lem_218 = F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) := (funext fun W => propext (by
    have := ((core_arithmetic_eq_lem_23704 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((val_fld_5106 g r).2.2 T (computable_eq_lem_108 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [submoduleMatrixSubmoduleDef] using h
    simpa [IsMatrixCoeffMatrixEqZeroPred] using t))
  obtain ⟨-, e2, -⟩ := matrix_linear_eq_lem_10164 mvpoly_poly_eq_lem_1066 D.PolynomialRingsNs272
  have mvpoly_poly_le_of_submodule_lem : ∀ δ ∈ artin_galois_eq_lem_4852 g r M, ∃ γ ∈ Γ, ∀ T ∈ absDef_574 g r, matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) = arithmeticAction δ.1 (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := by
    have k : ∀ δ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 δ → TensorLiouvilleNs68 (2 * M) (artin_galois_mem_lem_1100 δ.1) 1 →
        ∃ γ ∈ Γ, ∀ T ∈ absDef_574 g r, matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) = arithmeticAction δ.1 (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := fun δ p h => by
      obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 p
      obtain ⟨γ, e, k⟩ := H.lift N d
      exact ⟨γ, hN γ e.prop_fld_1120 (k (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (val_iff_lem_160.mul_left 2) (H.matrix_linear_exists_lem_938 d ▸ h))), fun T t => H.core_arithmetic_eq_of_matrix_zmod_lem MatrixLinearNs996 d e t⟩
    intro δ hδ
    rcases (coreArithmeticDef_2492.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ hδ).1 with h | ⟨rfl, h⟩
    · exact k δ ((coreArithmeticDef_2492.mem δ).1 hδ).1 h
    · let m : IsMultiplicativeSpectrumPoint (g + 0) := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
      obtain ⟨γ, x, y⟩ := k (m * δ) (fun j => j.elim0) fun i j => by
        have e : (artin_galois_mem_lem_1100 (m * δ).1 - 1) i j = -(artin_galois_mem_lem_1100 δ.1 - -1) i j := by
          simp [m, artin_galois_mem_lem_1100]; ring
        rw [e]; exact (h i j).neg_right
      refine ⟨γ, x, fun T t => ?_⟩
      rw [y T t, H.linear_recurrence_eq_lem_954 (fun j => j.elim0) (fun j => j.elim0) (matrix_linear_le_lem_2338 _ T t), matrix_linear_eq_lem_6006 m.1,
        show combinatoricsGraphDef_32 m.1 = -1 by rw [← PolynomialRingsNs244.matrix_eq_lem_1702, ← PolynomialRingsNs244.polynomial_rings_eq_lem_2668]]
      exact ((H.sqrtNormIntegralDef _).2.2.1 _).2
  have artin_galois_mem_lem_526 : ∃ S : Set (IsMultiplicativeSpectrumPoint (g + r)), S.Finite ∧ ∀ γ ∈ Γ, ∃ γ' ∈ S, γ' ∈ Γ ∧
      γ'⁻¹ * γ ∈ polynomial_rings_exists_lem H fun T => co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := by
    obtain ⟨S, IsCoreArithmeticEqPred1338, IsMvpolyPolyCoeffEventuallyPred⟩ := abelian_heights_eq_lem_8 (g := g) (r := r) (N * N) (Nat.mul_pos MatrixLinearNs996 MatrixLinearNs996) MatrixLinearNs1276
    obtain ⟨S', rp'⟩ := coreArithmeticDef_2492.fin
    have : ∀ δ : IsMultiplicativeSpectrumPoint (g + r), ∃ γ : IsMultiplicativeSpectrumPoint (g + r), MatrixLinearNs1276 δ → MatrixLinearNs1276 γ ∧
        ∀ T ∈ absDef_574 g r, matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) = arithmeticAction δ.1 (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T) := fun δ => by
      by_cases p : MatrixLinearNs1276 δ
      · obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 p
        obtain ⟨γ, e, -⟩ := H.lift N d
        exact ⟨γ, fun _ => ⟨e.prop_fld_1120, fun T t => H.core_arithmetic_eq_of_matrix_zmod_lem MatrixLinearNs996 d e t⟩⟩
      · exact ⟨1, fun q => absurd q p⟩
    choose u hu using this
    refine polynomial_rings_exists_lem_764 (IsCoreArithmeticEqPred1338.image2 (fun a b => a * u b) S'.finite_toSet) fun γ m => ?_
    obtain ⟨γ', a, b, d, -⟩ := IsMvpolyPolyCoeffEventuallyPred γ (hΓ.1 γ m)
    have combinatorics_graph_eq_lem_5482 := MatrixLinearNs1276.mul (MatrixLinearNs1276.core_arithmetic_eq_lem_90 b) (hΓ.1 γ m)
    obtain ⟨δ, p, k⟩ := H.drop MatrixLinearNs996 combinatorics_graph_eq_lem_5482 d
    obtain ⟨δ', x, y, w⟩ := (rp' δ p).2
    refine ⟨_, Set.mem_image2_of_mem a x, ?_⟩
    rw [_root_.mul_inv_rev, mul_assoc]
    refine ⟨MatrixLinearNs1276.mul (MatrixLinearNs1276.core_arithmetic_eq_lem_90 (hu δ' y).1) combinatorics_graph_eq_lem_5482, fun T t => ?_⟩
    have t1 := H.mvpoly_poly_val_exists_lem_10 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 (hu δ' y).1) (H.mvpoly_poly_val_exists_lem_10 combinatorics_graph_eq_lem_5482 t)
    have := (hu δ' y).2 _ t1
    rw [(H.linear_recurrence_eq_lem_872 (hu δ' y).1 (H.mvpoly_poly_val_exists_lem_10 combinatorics_graph_eq_lem_5482 t)).1, k T t] at this
    have q := ((coreArithmeticDef_2492.mem _).1 w).2 _ (matrix_linear_le_lem_2338 (N : ℚ)⁻¹ T t)
    rwa [H.linear_recurrence_eq_lem_954 p (MatrixLinearNs1276.core_arithmetic_eq_lem_90 y) (matrix_linear_le_lem_2338 _ T t), this, (H.linear_recurrence_eq_lem_872 y (matrix_linear_le_lem_2338 _ _ t1)).2, ← H.linear_recurrence_eq_lem_954 combinatorics_graph_eq_lem_5482 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 (hu δ' y).1) t] at q
  obtain ⟨e, e0, core_arithmetic_eq_lem_15206⟩ := wt H linear_recurrence_eq_lem_96.val_fld_528 G.polynomial_rings_prop_lem_952 (θ := fun T => co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T)) fun T t x => by
    rw [matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 (matrix_linear_le_lem_2338 _ T t), (H.polynomial_rings_mem_lem_494 _ t).2.1]
  have s1 : ∀ S', D.PolynomialRingsNs272 S' ↔ ∃ Y ∈ {Y | ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ Y = submoduleAbsDef 𝔥 T}, S' = up (absDef_574 g r) (co M) (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹) Y := by
    intro S'
    constructor
    · rintro ⟨𝔥, T, a, -, rfl⟩
      obtain ⟨h_step_hyp_41076, x, y⟩ := matrix_linear_exists_lem_1438 H val_fld_5106 pu N a
      refine ⟨_, ⟨h_step_hyp_41076, _, x, rfl⟩, ?_⟩
      rw [matrix_linear_eq_lem_1632 H coreArithmeticDef_2492 fun T t => matrix_linear_le_lem_2338 _ T t.1, ← y, Set.image_image]
      simp only [core_arithmetic_le_lem_4728, Set.image_id']
    · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
      obtain ⟨h_step_hyp_41076, x, y⟩ := matrix_linear_exists_lem_1438 H val_fld_5106 pu (N : ℚ)⁻¹ a
      exact ⟨h_step_hyp_41076, _, x, u0 _, by rw [matrix_linear_eq_lem_1632 H coreArithmeticDef_2492 fun T t => matrix_linear_le_lem_2338 _ T t.1, y]⟩
  obtain ⟨τ, hτ⟩ := (linear_recurrence_eq_lem_96.val_fld_574 g).2.2.2
  obtain ⟨𝔭, -, hp⟩ := (val_fld_5106 g r).2.1
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70⟩ := hp _ (H.convex_measure_mem_lem_12 hτ 0 isSymm_zero)
  refine ⟨mvpoly_poly_eq_lem_1066, polynomial_rings_prop_lem_388 linear_recurrence_eq_lem_96.val_fld_2810 linear_recurrence_eq_lem_96.val_fld_1230 tr (a := fun γ : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction γ.1) (Γ := Γ) (σ := matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹) (R := IsMatrixLinearExistsPred106 Γ)
    (linear_recurrence_eq_lem_96.val_fld_4112 _ _ _ _ _ md').1 (e2 (linear_recurrence_eq_lem_96.val_fld_6206 _ _ _ _ _ _ _ _ _ D.model sp).1) md'.ne
    (matrix_linear_le_lem_2338 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩)
    (fun T t => ⟨PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef T, fun γ a => ⟨H.mvpoly_poly_val_exists_lem_10 (hΓ.1 γ a) t, fun δ b => H.linear_recurrence_eq_lem_954 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => abs_mem_lem_54 H mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 hM val_iff_lem_160 (hΓ.1 γ a) h)
    (artin_galois_mem_lem_526.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ Y = submoduleAbsDef 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'⟩
  · obtain ⟨δ, x, y⟩ := coreArithmeticDef_2492.sep _ (matrix_linear_le_lem_2338 _ p a) _ (matrix_linear_le_lem_2338 _ q b) h
    obtain ⟨γ, u, w⟩ := mvpoly_poly_le_of_submodule_lem δ x
    exact ⟨γ, u, by rw [← core_arithmetic_le_lem_2850 q, y, ← w p a, core_arithmetic_le_lem_2850]⟩
  · rintro _ ⟨k, s, f, hf, rfl⟩
    have core_arithmetic_iff_lem_206 : MatrixLinearNs92 Γ k (∑ μ ∈ s, f μ) := fun γ a T t => by
      simp only [Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ m => (hf μ m).inv γ a T t
    refine ⟨?_, fun γ a T t h => by rw [core_arithmetic_iff_lem_206 γ a T t, h, mul_zero]⟩
    have w := matrix_linear_mem_lem_1442 matrix_linear_mem_lem_1470 (d := 0) (matrix_linear_mem_lem_644 (Q := Set.univ) (LinearMap.funLeft ℂ ℂ (matrix_linear_eq_of_mvpoly_poly_lem_4 N))
      (fun μ _ f h => (h.matrix_linear_eq_of_mvpoly_poly_lem_4 H N).submoduleAbsDef trivial)
      (Submodule.sum_mem _ fun μ m => (matrix_linear_prop_lem_2574 H G hΓ (hf μ m)).submoduleAbsDef trivial)) e
    generalize ∑ μ ∈ s, f μ = F at core_arithmetic_iff_lem_206 w
    have := ideal_prime_eq_zero_lem (σ := matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹) (matrix_linear_le_lem_2338 _) (abs_eq_zero_lem_416 mvpoly_poly_eq_lem_1986 matrixDef_896 G coreArithmeticDef_2492 w fun T t T' t' s hs => by
      obtain ⟨δ, x, rfl⟩ := coreArithmeticDef_2492.sep T t T' t' ⟨s, fun z => md'.ne T' t' (by rw [hs, z, zero_smul]), hs⟩
      obtain ⟨γ, u, y⟩ := mvpoly_poly_le_of_submodule_lem δ x
      have core_arithmetic_le_lem_1694 := y _ (matrix_linear_le_lem_2338 N T t)
      rw [core_arithmetic_le_lem_4728] at core_arithmetic_le_lem_1694
      have := core_arithmetic_eq_lem_15206 γ (hΓ.1 γ u) (fun T t => by rw [y T t]; exact ((coreArithmeticDef_2492.mem δ).1 x).2 _ (matrix_linear_le_lem_2338 _ T t)) _ (matrix_linear_le_lem_2338 N T t) s
        (by rw [core_arithmetic_le_lem_1694, core_arithmetic_le_lem_4728, hs])
      change F _ ^ e = _ * F _ ^ e
      rw [← core_arithmetic_le_lem_1694, core_arithmetic_le_lem_2850, core_arithmetic_iff_lem_206 γ u _ (matrix_linear_le_lem_2338 N T t), mul_pow, ← pow_mul, mul_comm k, pow_mul, ← this, ← pow_mul]
      congr 2; ring)
    convert this using 1
    refine Set.ext fun T => and_congr_right fun t => ?_
    simp [matrix_linear_le_lem_2338 _ T t, core_arithmetic_le_lem_2850, e0.ne']
  · rintro _ ⟨k, P, hP, -, rfl⟩
    have w := matrix_linear_mem_lem_1442 matrix_abs_eq_lem_42 (d := 0) (matrix_linear_mem_of_mvpoly_poly_lem_86 matrix_abs_eq_lem_42 (d := 0) (x := fun T => co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T))
      (fun x => ((matrix_linear_eq_lem_2390 H mvpoly_poly_eq_lem_1986 G coreArithmeticDef_2492 x).matrix_linear_eq_of_mvpoly_poly_lem_4 H _).submoduleAbsDef (matrix_eq_lem_2012 _ _)) hP) (2 * e)
    rw [mul_one, mul_assoc] at w
    obtain ⟨j, F, a, b, d⟩ := exp_norm_eq_lem_4 H G.polynomial_rings_prop_lem_952 hΓ.1 artin_galois_mem_lem_526 matrix_abs_eq_lem_42 (d := 0) w fun γ m T t => by
      obtain ⟨s, -, hs⟩ : ConvexMeasureNs1122 (co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T)) (co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T))) := m.2 T t
      have := PolynomialRingsNs244.artin_galois_le_of_mvpoly_poly_lem_74 hP (RingHom.id ℂ) s (co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T))
      change eval _ P ^ _ = _ * eval _ P ^ _
      rw [pow_mul _ e, ← core_arithmetic_eq_lem_15206 γ m.1 m.2 T t s hs, hs, ← pow_mul, mul_comm _ k, pow_mul s, ← mul_pow]
      exact congrArg (· ^ _) this
    obtain ⟨s, u, x, rfl⟩ := split H hΓ.1 a (fun μ h => h.1) b
    exact ⟨_, ⟨_, s, u, fun μ m => (x μ m).2.1.sum_eq_lem_32 H linear_recurrence_eq_lem_96.val_fld_3590 G.polynomial_rings_prop_lem_952 (x μ m).1 (x μ m).2.2, rfl⟩,
      fun T t => (d T t).trans (by simp [e0.ne'])⟩
  · rintro _ ⟨𝔥, T, a, rfl⟩
    exact ⟨fun _ h => h.1, fun γ m => let ⟨h_step_hyp_41076, x, y⟩ := matrix_linear_iff_lem_200 H linear_recurrence_eq_lem_96.val_fld_6048 val_fld_2816 (hΓ.1 γ m) a; ⟨h_step_hyp_41076, _, x, y⟩⟩
  · rintro ⟨𝔥, ⟨T, t⟩, rfl⟩
    obtain ⟨-, -, x, -, y, -⟩ := (val_fld_5106 g r).2.2 T t.1
    obtain ⟨h_step_hyp_41076, a, b⟩ := y 𝔥 t
    exact ⟨_, ⟨h_step_hyp_41076, T, a, rfl⟩, by rw [(x h_step_hyp_41076 a).2, b]⟩
  · rintro ⟨_, ⟨𝔥, T, a, rfl⟩, rfl⟩
    have := (((val_fld_5106 g r).2.2 T a.1).2.2.1 𝔥 a).2
    exact ⟨𝔥, ⟨T, this ▸ ⟨a.1, by rw [sub_self]; exact zero_mem _⟩⟩, by rw [this]⟩

end OptimalSubvarieties.PolynomialRingsNs58
