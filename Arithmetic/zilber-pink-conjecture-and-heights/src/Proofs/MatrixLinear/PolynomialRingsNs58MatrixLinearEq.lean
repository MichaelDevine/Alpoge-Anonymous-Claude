import Proofs.PolynomialRings.PolynomialRingsNs58MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

theorem matrix_linear_eq_lem_10164 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.Closed2 X 𝓕 = F.Closed2 X 𝓕') (PolynomialRingsNs272 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ (F.IsAbsExistsPred300 X 𝓕 PolynomialRingsNs272 → F.IsAbsExistsPred300 X 𝓕' PolynomialRingsNs272) ∧ (F.IsAbsEqPred30 X 𝓕 PolynomialRingsNs272 → F.IsAbsEqPred30 X 𝓕' PolynomialRingsNs272) := by
  have a : F.Subvariety X 𝓕 = F.Subvariety X 𝓕' := by unfold F.Subvariety; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.chains_2; rw [a]
  refine ⟨b, ?_, ?_⟩
  · unfold F.IsAbsExistsPred300; rw [a]; exact id
  · unfold F.IsAbsEqPred30 F.Optimal F.defect; rw [a, b]; exact id

theorem abs_mem_lem_418 (H : MatrixLinearNs44) (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ) {W} (h : F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W) :
    F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) {T ∈ absDef_574 g r | arithmeticAction γ.1 T ∈ W} := by
  obtain ⟨e, e0, mvpolyPolyDef_182⟩ := coreArithmeticDef_2492.mono
  obtain ⟨π, ζ, -, -, k⟩ := mvpolyPolyDef_182 γ p
  refine abs_mem_lem_338 (fun T t => H.mvpoly_poly_val_exists_lem_10 p t) (fun x => ζ (x.1, (π x.1).symm x.2)) (fun x => (x.1, (π x.1).symm x.2))
    (fun T t => ?_) h
  obtain ⟨s, s1, s2⟩ := k T t
  refine ⟨s, fun z => pow_ne_zero e (H.lin_indep_det_exists_of_matrix_lem p t) (by rw [← s1, z, zero_pow (by omega)]), funext fun x => ?_⟩
  simpa [mul_assoc] using s2 (x.1, (π x.1).symm x.2)

theorem abs_mem_lem_54 (H : MatrixLinearNs44) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (coreArithmeticDef_2492 : DetStruct g r M 𝒯) (hM : 0 < M) {N : ℕ} (val_iff_lem_160 : N ∣ M) {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ)
    {W} (h : F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 (co M)) W) :
    F.Closed2 (absDef_574 g r) (F.polynomial_rings_iff_lem_218 fun T => co M (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ T)) {T ∈ absDef_574 g r | matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ (arithmeticAction γ.1 T) ∈ W} := by
  obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 p
  obtain ⟨δ, e⟩ := H.PolynomialRingsStruct354 γ₀ (0 : MatrixLinearNs2262 g r ℤ) (c := 0) isSymm_zero fun i j => ⟨0, by simp [matrixLinearDef_836]⟩
  obtain ⟨L, rfl⟩ := val_iff_lem_160
  have n0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_right hM).ne'
  have convexMeasureDef_642 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_mul_pos_left hM).ne'
  have core_arithmetic_iff_lem_206 : ∀ (o : complexAnalyticDef_96 r) j, ∃ n : ℤ, suppCoeffDef o j = n := fun o j => by
    rcases o with _ | o
    · exact ⟨0, rfl⟩
    · simp only [suppCoeffDef, Option.elim]; split_ifs
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩]
  choose m hm using core_arithmetic_iff_lem_206
  have primeSpectrumIdealPrimeSpectrumDef_10 : ∀ o, (submoduleMatrixMatrixDef_2 ((N : ℚ)⁻¹ • matrixLinearDef_836 b) *ᵥ fun j => (suppCoeffDef o j : ℝ)) =
      fun i => ((L * (b *ᵥ m o) i : ℤ) : ℝ) / (N * L : ℕ) := fun o => by
    funext i
    simp only [Matrix.mulVec, dotProduct, hm, submoduleMatrixMatrixDef_2, matrixLinearDef_836, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  choose π ζ hπ using fun x : tensorLiouvilleDef_74 g r (N * L) => polynomial_rings_exists_lem_264 hM (fun i => L * (b *ᵥ m x.1) i) x.2
  have IsMatrixSumEqPred2 := fun v => matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 1 ((N : ℚ)⁻¹ • matrixLinearDef_836 b) (d.IsMatrixSumEqPred2.smul ((N : ℚ)⁻¹ * (N : ℚ)⁻¹)) v)
  have t1 : toR (1 : AbelianHeightsNs14 g ℚ) = 1 := by simp [toR]
  have c1 := abs_mem_lem_338 (a := fun T => IsConvexMeasureExistsPred2 (tau_2 T) (polynomial_rings_eq_lem_2610 T + submoduleMatrixMatrixDef_2 ((N : ℚ)⁻¹ • matrixLinearDef_836 b))
    (matrixLinearDef_1370 T + matrixMatrixDef_14 (mvpolyPolyDef_12 1 ((N : ℚ)⁻¹ • matrixLinearDef_836 b) (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ) (polynomial_rings_eq_lem_2610 T))))
    (fun T t => H.convex_measure_mem_lem_12 t.2 _ (((H.abelian_heights_eq_lem_2914 g r).1 T t).2.1.add (IsMatrixSumEqPred2 _)))
    (fun x => ζ x * matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 x.1) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) (fun x => (x.1, π x)) (fun T t => by
      obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
      rw [H.matrix_linear_mem_lem_1160 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v hs, H.matrix_linear_eq_lem_4888 hτ v hs]
      have u := hs.add (IsMatrixSumEqPred2 v)
      refine ⟨1, one_ne_zero, funext fun x => ?_⟩
      rw [one_smul, complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 (H.convex_measure_mem_lem_12 hτ _ u), complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 t, H.matrix_linear_mem_lem_1160 hτ v hs, H.matrix_linear_eq_lem_10856 hτ v hs, H.matrix_linear_eq_lem_4888 hτ v hs,
        H.matrix_linear_mem_lem_1160 hτ _ u, H.matrix_linear_eq_lem_10856 hτ _ u, H.matrix_linear_eq_lem_4888 hτ _ u, mvpolyPolyDef_12, t1, Matrix.one_mul, matrixMatrixDef_14, Matrix.map_add _ ofReal_add,
        matrix_eq_lem_1172, matrix_eq_lem_1172, ← matrixMatrixDef_14, ← matrixMatrixDef_14, polynomial_rings_eq_lem_5528, Matrix.add_mulVec, primeSpectrumIdealPrimeSpectrumDef_10]
      linear_combination (matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 x.1) s * matrix_linear_eventually_lem_106 (core_arithmetic_le_lem_90 x.1) (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (((N : ℚ)⁻¹ * (N : ℚ)⁻¹) • κ)))) * hπ x τ _) h
  convert ideal_prime_eq_zero_lem (σ := matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹) (fun T t => (H.polynomial_rings_mem_lem_494 _ t).1) (abs_mem_lem_418 H coreArithmeticDef_2492 e.prop_fld_1120 c1) using 1
  refine Set.ext fun T => and_congr_right fun t => ?_
  have a1 := (H.polynomial_rings_mem_lem_494 (N : ℚ)⁻¹ t).1
  simp only [Set.mem_ofPred_eq, a1, H.mvpoly_poly_val_exists_lem_10 e.prop_fld_1120 a1, true_and]
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep t
  have z : ∀ v : MatrixLinearNs2262 g r ℝ, matrixMatrixDef_14 (mvpolyPolyDef_12 (combinatoricsGraphDef_32 γ₀.1) (matrixLinearDef_836 0) 0 v) = 0 ∧ submoduleMatrixMatrixDef_2 (matrixLinearDef_836 (0 : MatrixLinearNs2262 g r ℤ)) = 0 := fun v => by
    simp [mvpolyPolyDef_12, matrixLinearDef_962, submoduleMatrixMatrixDef_2, matrixLinearDef_836, matrixMatrixDef_14]
  have a2 := PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ
  rw [H.polynomial_rings_eq_lem_7184 _ d hτ v hs, polynomial_rings_eq_lem_1258, H.polynomial_rings_mem_lem_434 hτ _ (hs.smul _) e, (z _).1, (z v).2, add_zero, add_zero,
    H.matrix_linear_mem_lem_1160 a2 _ (hs.smul _), H.matrix_linear_eq_lem_10856 a2 _ (hs.smul _), H.matrix_linear_eq_lem_4888 a2 _ (hs.smul _), mvpolyPolyDef_12, mvpolyPolyDef_12, t1, Matrix.one_mul]

theorem matrix_linear_eq_lem_1632 (H : MatrixLinearNs44) (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {σ : ArtinGaloisNs1088 (g + r) → ArtinGaloisNs1088 (g + r)} {D} (m : ∀ T ∈ D, σ T ∈ absDef_574 g r) :
    up (absDef_574 g r) (co M) σ D = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (σ '' D) := by
  ext T; constructor
  · rintro ⟨t, p, hp, e⟩
    obtain ⟨γ, a, b⟩ := coreArithmeticDef_2492.sep _ (m p hp) T t e
    exact ⟨γ, a, _, ⟨p, hp, rfl⟩, b⟩
  · rintro ⟨γ, a, _, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨H.mvpoly_poly_val_exists_lem_10 ((coreArithmeticDef_2492.mem γ).1 a).1 (m p hp), p, hp, ((coreArithmeticDef_2492.mem γ).1 a).2 _ (m p hp)⟩
theorem matrix_linear_exists_lem_1438 (H : MatrixLinearNs44) (val_fld_5106 : IsMatrixLinearIffPred6) (pu : IsMatrixLePred6) (t : ℚ) {𝔥 : Lie (g + r)} {T} (a : ConvexMeasureNs1540 𝔥 T) :
    ∃ h_step_hyp_41076, ConvexMeasureNs1540 h_step_hyp_41076 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) ∧ matrix_linear_eq_of_mvpoly_poly_lem_4 t '' submoduleAbsDef 𝔥 T = submoduleAbsDef h_step_hyp_41076 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) := by
  obtain ⟨x, y, -, -, z⟩ := (pu g r r (t • 1)).1 T a.1
  obtain ⟨-, le, ad, -⟩ := (val_fld_5106 g r).2.2 T a.1
  obtain ⟨n, e, -⟩ := z 𝔥 (ad 𝔥 a).1
  rw [(H.polynomial_rings_mem_lem_494 t a.1).2.2.2.1, Set.image_congr fun T' (h : T' ∈ submoduleAbsDef 𝔥 T) => (H.polynomial_rings_mem_lem_494 t h.1).2.2.2.1]
  refine ⟨_, ⟨x, n.2.1, Submodule.span_mono (Set.image_mono ?_) ((val_fld_5106 g r).2.2 _ x).1.2.2⟩, e⟩
  rw [y]
  exact LieSubalgebra.lieSpan_mono fun A ⟨c, a', v, S, h, k⟩ => ⟨c, a', v, S, le 𝔥 a.2.2 h, k⟩
theorem matrix_linear_iff_lem_200 (H : MatrixLinearNs44) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (val_fld_2816 : IsMatrixLinearMemPred62) {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ) {𝔥 : Lie (g + r)} {T} (a : ConvexMeasureNs1540 𝔥 T) :
    ∃ h_step_hyp_41076, ConvexMeasureNs1540 h_step_hyp_41076 (arithmeticAction γ.1 T) ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔥 T = submoduleAbsDef h_step_hyp_41076 (arithmeticAction γ.1 T) := by
  obtain ⟨h_step_hyp_41076, j⟩ := (complex_analytic_eq_lem_634 _ _ (H.matrix_linear_mem_lem_2392 γ)).1 𝔥
  obtain ⟨-, x, y, -⟩ := ((val_fld_2816 g r _ ((H.log_sum_prod_exists_lem g r).2.2.1 γ p).1).2.2.2 𝔥 h_step_hyp_41076 j).2.2 T a.1
  rw [show arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) from funext (matrix_linear_eq_lem_6006 _)]
  exact ⟨h_step_hyp_41076, x a, y⟩

theorem matrix_linear_prop_lem_1742 (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (pu : IsMatrixLePred6) (tr : AbsStruct106)
    (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (go : IsAbelianHeightsLtPred4) (hb : ConvexMeasureNs1604) (mvpolyPolyDef_182 : OptimalSubvarieties.ArtinGaloisStruct8) (mu' : IsTensorLiouvilleMemPred10) (core_arithmetic_eq_lem_23704 : AbsStruct78) (al : IsFinrankLePred20) (matrixDef_896 : IsDiffOnDiffMatrixLePred) : IsMatrixLinearEqPred968 := by
  intro z g r Γ hΓ
  have H : MatrixLinearNs44 := ⟨linear_recurrence_eq_lem_96.val_fld_4024, linear_recurrence_eq_lem_96.val_fld_3636, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩
  obtain ⟨N, MatrixLinearNs996, hN⟩ := hΓ.2
  obtain ⟨M₀, p₀, h⟩ := (((go g).core_arithmetic_eq_lem_264 (mu' g)).core_arithmetic_eq_lem_264 (al g)).core_arithmetic_eq_lem_264 (z g)
  have hM := Nat.mul_pos p₀ MatrixLinearNs996
  have val_iff_lem_160 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ hM (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  have s0 : ∀ S ∈ (⊥ : Sub r), S.IsSymm := fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero
  obtain ⟨D⟩ := mu' r ⊥ s0
  have coreArithmeticDef_2492 := hb g r M c 𝒯 G
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := mvpolyPolyDef_182 g r M c 𝒯 G
  obtain ⟨sp, matrixLinearDef_510⟩ := al r ⊥ D
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 MatrixLinearNs996.ne'
  have core_arithmetic_le_lem_4728 := polynomial_rings_eq_lem_7350 (g := g) (r := r) (inv_mul_cancel₀ n)
  have core_arithmetic_le_lem_2850 := polynomial_rings_eq_lem_7350 (g := g) (r := r) (mul_inv_cancel₀ n)
  have matrix_linear_le_lem_2338 := fun t T (h : T ∈ absDef_574 g r) => (H.polynomial_rings_mem_lem_494 t h).1
  have u0 : ∀ 𝔥 : Lie (g + r), subsetEqualIndicator g ⊥ ≤ 𝔥 := fun 𝔥 => LieSubalgebra.lieSpan_le.2 (by
    rintro _ ⟨S, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 h]; simp)
  obtain ⟨e1, e2, h_sum_hyp_146⟩ := matrix_linear_eq_lem_10164 (X := absDef_574 g r) (𝓕 := D.polynomial_rings_iff_lem_218) (𝓕' := F.polynomial_rings_iff_lem_218 (co M)) (funext fun W => propext (by
    have := ((core_arithmetic_eq_lem_23704 g r M c 𝒯 G ⊥ D).2.1 ⊤).2.1 W
    rw [Subfield.coe_top] at this
    refine this.trans (and_iff_left_of_imp fun cl T t => ?_)
    rw [(((val_fld_5106 g r).2.2 T (computable_eq_lem_108 cl t)).2.2.2.2.2 ⊥ s0).2.2.2]
    rintro _ ⟨S, h, rfl⟩
    obtain rfl : S = 0 := by simpa [submoduleMatrixSubmoduleDef] using h
    simpa [IsMatrixCoeffMatrixEqZeroPred] using t)) D.PolynomialRingsNs272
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
  refine fin linear_recurrence_eq_lem_96.val_fld_2810 linear_recurrence_eq_lem_96.val_fld_1030 linear_recurrence_eq_lem_96.val_fld_1230 linear_recurrence_eq_lem_96.val_fld_5568 tr (a := fun γ : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction γ.1) (Γ := Γ) (σ := matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹)
    (linear_recurrence_eq_lem_96.val_fld_4112 _ _ _ _ _ md').1 (e2 (linear_recurrence_eq_lem_96.val_fld_6206 _ _ _ _ _ _ _ _ _ D.model sp).1) (h_sum_hyp_146 fun V h => z r ⊥ D V h trivial) md'.ne
    (matrix_linear_le_lem_2338 _) ((s1 _).2 ⟨_, ⟨𝔭, _, p1, p2.symm⟩, rfl⟩) ?_
    (fun T t => ⟨PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef T, fun γ a => ⟨H.mvpoly_poly_val_exists_lem_10 (hΓ.1 γ a) t, fun δ b => H.linear_recurrence_eq_lem_954 (hΓ.1 γ a) (hΓ.1 δ b) t⟩⟩)
    (fun _ _ _ => Iff.rfl) (fun γ a W h => abs_mem_lem_54 H mvpoly_poly_eq_lem_1986 coreArithmeticDef_2492 hM val_iff_lem_160 (hΓ.1 γ a) h)
    (artin_galois_mem_lem_526.imp fun S h => ⟨h.1, fun γ a => (h.2 γ a).imp fun _ b => ⟨b.1, b.2.1, b.2.2.2⟩⟩) (fun p a q b h => ?_) ?_ ?_
    {Y | ∃ 𝔥 T, ConvexMeasureNs1540 𝔥 T ∧ Y = submoduleAbsDef 𝔥 T} ?_ (fun S => ⟨?_, ?_⟩) fun S' _ => s1 S'
  · have := matrixLinearDef_510 𝔭 _ p1 (u0 _)
    rw [finrank_bot, add_zero, p2, core_arithmetic_ne_zero_lem_70, e1] at this
    rw [matrix_linear_eq_lem_1632 H coreArithmeticDef_2492 (matrix_linear_le_lem_2338 _), ← this]
    congr 2
    exact Set.Subset.antisymm (by rintro _ ⟨T, t, rfl⟩; exact matrix_linear_le_lem_2338 _ T t) fun T t => ⟨_, matrix_linear_le_lem_2338 N T t, core_arithmetic_le_lem_4728 T⟩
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
