import Proofs.ArtinGalois.PolynomialRingsNs1678NormLeMatrix
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs806MatrixLinearMem
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K PureShimura.L PureShimura.CoreArithmeticNs1968.Q Filter Topology
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open Lie (MatrixLinearNs34)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {q c : CoreArithmeticNs1920 s.s.N ℂ} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {Z a z : IsPolynomialRingsEqPred490 s.s.N ℂ} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs s.l}
  {U : MatrixLinearNs1520 D.n} {t : IsPolynomialRingsEqPred490 D.n ℤ} {N M : ℕ} {θ : CoreArithmeticNs1920 D.n ℚ} {K : IntermediateField ℚ ℂ} {g : CoreArithmeticNs3762.MatrixDetStruct4 C s.s K N} {ξ : g.R →+* ℂ}
  {σ : ℂ ≃+* ℂ} {u : ℕ → CoreArithmeticNs1920 D.n ℤ}

theorem IsConvexMeasureIffPred14 (f : FiniteDimensional ℚ K) (on : g.ArtinGaloisNs2186 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) : ∀ b ∈ K, σ b = b := fun b m => by
  have : NumberField K := ⟨⟩
  obtain ⟨p, r, -, e⟩ := IsFractionRing.div_surjective (NumberField.RingOfIntegers K) (⟨b, m⟩ : K)
  have k := (g.all ξ).1 ⟨y, E, on⟩
  rw [show b = ξ (g.o p) / ξ (g.o r) by rw [k, k]; exact congrArg Subtype.val e.symm, map_div₀, h, h]
theorem core_arithmetic_eq_lem_14220 (on : g.ArtinGaloisNs2186 ξ y E) (h : ∀ r, σ (ξ r) = ξ r) (e : σ (C.ζ 3) = C.ζ 3) : ∃ u, C.SchemesCurvesNs244 σ y y u := by
  obtain ⟨⟨x, u, m, c⟩, k⟩ := (C.ex 3 σ three_pos dvd_rfl e).imp_left (· y (artin_galois_ne_zero_lem_16 on).1)
  obtain ⟨core_arithmetic_le_lem_1694, x1, r, abelianHeightsDef_526, k⟩ := k y x u m c
  have n := (artin_galois_ne_zero_lem_332 on).1
  have n' := mul_ne_zero abelianHeightsDef_526 (σ.map_ne_zero_iff.2 n)
  obtain ⟨γ, l, rfl⟩ := ((polynomial_rings_eq_lem_3516 C).sep x x1 y core_arithmetic_le_lem_1694).1 ⟨_, div_ne_zero n n', funext fun b => by
    rw [k, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← (g.fr _ _ _ on).2.2.1 b, map_mul, h, mul_left_comm r,
      mul_left_comm, div_mul_cancel₀ _ n']⟩
  exact ⟨_, ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ _ x u m).2.2.1 γ l).1⟩
theorem artin_galois_eq_lem_10126 {w} (a : MatrixLinearNs34 s.H.L q) (f : CoreArithmeticNs3732 s.H s.μ q) (h : CoreArithmeticNs1946 s (q * E) (q *ᵥ Z) w) : CoreArithmeticNs1946 s E Z w := by
  refine ⟨a.1.mul_left_cancel (((show SemiconjBy _ _ _ from a.2 Z).pow_right 3).eq.trans (by rw [h.1, zero_mul, mul_zero])),
    h.2.mono fun z p => matrix_iff_lem_108.1 ?_⟩
  have := complex_analytic_eq_lem_24 (matrix_iff_lem_108.2 p) (linear_recurrence_eq_lem_872 (polynomial_rings_exists_lem_10 a)).1 (det_eq_lem f (det_eq_of_matrix_lem_126 (polynomial_rings_exists_lem_10 a)))
  rwa [← mulVec_smul, ← mulVec_neg, ← Matrix.mul_assoc _ q, show ex s.H _ * q = q * ex s.H (-(z • Z)) by
    rw [ex, ex, mul_add, mul_add, add_mul, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, pow_two, ← mul_assoc, a.2,
      mul_assoc _ q, a.2, mul_assoc], ← Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_exists_lem_10 a))] at this
theorem artin_galois_eq_lem_2446 (σ : ℂ ≃+* ℂ) (h : AbelianHeightsNs112 s.H s.μ Λ Z) : AbelianHeightsNs112 s.H s.μ Λ (σ ∘ Z) := fun i e => h i (σ.map_ne_zero_iff.1 e)
theorem artin_galois_eq_lem_2422 (σ : ℂ ≃+* ℂ) (h : MatrixLinearNs1736 s Λ a) : MatrixLinearNs1736 s Λ (σ ∘ a) := fun Z l i w e => h _ (artin_galois_eq_lem_2446 σ.symm l) i w fun k => e (by
  have := congrFun (linear_recurrence_eq_lem_50 σ.toRingHom (ex s.H (-(σ.symm ∘ Z))) a) i
  rw [(tac_step_4 s).linear_recurrence_eq_lem_504, show σ.toRingHom ∘ (-(σ.symm ∘ Z)) = -Z from funext fun j => by simp] at this
  exact this.trans ((congrArg σ k).trans (map_zero σ)))
theorem polynomial_rings_subset_lem_52 {S : WittSubspaceNs1120} (val_lt_lem_128 : IsFinrankExistsPred106) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (m : (S.C D).SchemesCurvesNs244 σ y y u) (T : D.CoreArithmeticNs236 U y) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) :
    MatrixLinearNs2372.F.IsAbsExistsPred156 ((S.C D).IsMatrixLinearExistsPred124 σ u M) (abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) ⊆ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) := by
  obtain ⟨U', -, matrix_deriv_coeff_eq_lem, rk, -, h⟩ := (val_lt_lem_128 S D σ y y u m).2.2 U T
  obtain ⟨⟨u', w, -⟩, -, -, k⟩ := MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 _) σ y y u m
  obtain rfl : U = U' := Submodule.eq_of_le_of_finrank_le (inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left
    (MatrixLinearNs806.k D u u' w _ _ (inf_idem U ▸ ((MatrixLinearNs806.k D u u' w _ _ (core_arithmetic_eq_lem_19620 D _ σ y u U m T)).2.1 _ _ matrix_deriv_coeff_eq_lem).1 :)).1)) rk.le
  rintro z ⟨_, ⟨β, b, x, n, rfl⟩, r⟩
  obtain ⟨x', n', v, mv, h⟩ := h x n
  obtain ⟨γ, l, e, c⟩ := h M M0
  obtain ⟨x₁, n₁, rfl⟩ := e.ge n'
  have := ((MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 _) σ _ _ v mv).2.2.1 _ (inv_mem l)).1
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248] at this
  obtain ⟨δ, d, _, rfl, rfl⟩ := ((k M x x₁ M0 LinearRecurrenceNs110 ⟨_, this, by
    simpa only [Units.inv_mul_cancel_left] using artin_galois_prop_lem_720 γ⁻¹.1 c⟩).2 _ z r).1 ⟨β, b, x, rfl, rfl⟩
  exact ⟨δ, d, _, n₁, rfl⟩
theorem artin_galois_subset_lem_10 (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (T : D.CoreArithmeticNs236 U y) {B : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (m : y ∈ B)
    (h : ∀ M, 0 < M → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, B ⊆ arithmeticAction γ '' D.submoduleAbsDef U y) : B ⊆ D.submoduleAbsDef U y := by
  have f := (matrix_linear_le_lem_842 D U y T.1).1 {y} (Set.singleton_subset_iff.2 T.1.1) isCompact_singleton
  obtain ⟨Y, r⟩ : ∃ Y, ∀ M, 0 < M → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, B ⊆ Y ∧ arithmeticAction γ '' D.submoduleAbsDef U y = Y := by
    by_contra! c
    choose M p k using c
    obtain ⟨γ, l, b⟩ := h _ (Finset.prod_pos fun a (_ : a ∈ f.toFinset) => p a)
    exact k _ γ (core_arithmetic_le_lem_6248 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 ⟨⟨γ, (core_arithmetic_iff_lem_334.1 l).1, rfl⟩, y, b m, rfl⟩)) l) b rfl
  have k := fun {M γ} (l : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) => complex_analytic_eq_lem_634 D D _ U y (core_arithmetic_eq_lem_7758 (matrix_linear_mem_lem_924 l)) T.1
  simp only [show ∀ γ : matrixLinearDef_768 D.n, (submoduleMatrixMatrixDef_2 (submoduleDef_162 γ)).mulVec = arithmeticAction γ from fun γ => funext (core_arithmetic_eq_lem_4192 γ)] at k
  obtain ⟨δ, d, b, rfl⟩ := r 1 one_pos
  have c : CombinatoricsGraphNs26 (fun _ => 1) U (U.map (submoduleDef_162 δ).mulVecLin) := fun M p v n => by
    obtain ⟨γ, l, -, e⟩ := r M p
    exact ⟨γ.1 *ᵥ v, ((val_fld_3346 D _ _).2 ((k l).2.2.2.2 T)).2.2 _ _ (k d).1 ((k l).2.1.symm.trans (e.trans (k d).2.1)).le
      ⟨_, n, (MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, MatrixLinearNs806.core_arithmetic_dvd_lem_190 (MatrixLinearNs806.matrix_eq_lem_450 (core_arithmetic_iff_lem_334.1 l).2) v⟩
  rw [(k d).2.1, ← Submodule.eq_of_le_of_finrank_le (fun v n => MatrixLinearNs806.matrix_linear_iff_lem_934.1 (by
    simpa [MatrixLinearNs806.core_arithmetic_eq_lem_19852] using (MatrixLinearNs806.matrix_linear_iff_lem_410 (.const 1)).1 c _ (MatrixLinearNs806.matrix_linear_iff_lem_934.2 n))) (Submodule.finrank_map_le _ U)] at b
  exact fun v n => ⟨(b n).1, sub_sub_sub_cancel_right v y _ ▸ sub_mem (b n).2 (b m).2⟩

theorem artin_galois_prop_lem_2230 (val_lt_lem_128 : IsFinrankExistsPred106) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (core_arithmetic_eq_lem_17194 : IsMatrixLinearEqPred1402) (complex_analytic_eq_lem_432 : ArtinGaloisStruct436) (matrixDef_896 : MvpolyPolyCoeffStruct26) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (ta : IsAbsExistsPred252)
    (ln : IsPolynomialRingsExistsPred156) (matrix_linear_le_of_matrix_lem_2 : IsPolyExistsPred36) (matrixLinearDef_580 : IsPolynomialRingsEventuallyPred30) (subsetLogPrice : IsArtinGaloisExistsPred88) (gt : IsArtinGaloisIffPred64) (kt : IsMvpolyPolyExistsPred252) (IsCoreArithmeticLtPred24 : IsArtinGaloisEventuallyPred2) (S : WittSubspaceNs1120) : IsArtinGaloisMemPred44 S := by
  intro D G IsCoreArithmeticExistsPred526 g hg ξ y E U t σ on ge hσ z hz
  have convexMeasureDef_662 := G.tac_step_26.2.2.2
  have p := artin_galois_ne_zero_lem_16 (s := G.toPolynomialRingsNs1658) on
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, Λ, A⟩ := subsetLogPrice D _ E y p U t ge
  have witt_subspace_eq_lem_336 := complex_analytic_eq_lem_578 witt_subspace_eq_lem_336
  refine (matrix_linear_mem_of_submodule_lem_186 gt A witt_subspace_eq_lem_336.1).2 ⟨?_, ?_⟩
  · obtain ⟨θ, N, -, T⟩ := (ta D).choose_spec y p.1 t (∑ i, (t i).natAbs) (fun i => by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (by simp) (Finset.mem_univ i)) (mvpoly_poly_coeff_ne_zero_lem_2 ge)
    obtain ⟨f, c, -, -, e, k⟩ := mvpolyPolyDef_720 T p (mvpoly_poly_coeff_ne_zero_lem_2 ge)
    have hK := IsConvexMeasureIffPred14 convexMeasureDef_662.fin.2.1 on hσ
    obtain ⟨u, m⟩ := core_arithmetic_eq_lem_14220 on hσ (hK _ convexMeasureDef_662.fin.2.2)
    obtain ⟨u', w, -⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 _) σ y y u m).1
    obtain ⟨Q, rfl⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ (ad D.L ℚ (submoduleDef_248 t)) ▸ T.2.1
    have matrixDef_400 : σ.toRingHom.comp ξ = ξ := RingHom.ext hσ
    have := matrix_linear_eq_of_ideal_lem p (e.symm.trans (convexMeasureDef_662.galois_mem_lem_4 g hg g hg σ N _ _ ξ ξ y y E E E E u u c hK T.1 m (f.symm ▸ m) ((MatrixLinearNs806.abs_exists_lem_148 D u u' w).2.2.2 _ _ Q
      ((MatrixLinearNs806.abs_exists_lem_148 D u u' w).1 _ _ ⟨1, t, t, one_pos, by simp, by simp, fun N p i => core_arithmetic_eq_lem_17194 D _ σ y u m t (mvpoly_poly_coeff_ne_zero_lem_2 ge) N i p⟩).2.2.2.2.1)
      on (f.symm ▸ on) (matrixDef_400.symm ▸ on) (f.symm ▸ matrixDef_400.symm ▸ on) e))
    have h := (k z).1 ((matrix_linear_mem_of_submodule_lem_186 gt A witt_subspace_eq_lem_336.1).1 hz).1
    rw [sub_mulVec, sub_eq_zero, one_mulVec] at h
    rw [k, sub_mulVec, sub_eq_zero, one_mulVec, this]
    exact (linear_recurrence_eq_lem_50 σ.toRingHom c z).trans (congrArg _ h)
  have hτ : ∀ r, σ.symm (ξ r) = ξ r := fun r => σ.symm_apply_eq.2 (hσ r).symm
  have ζ := IsConvexMeasureIffPred14 convexMeasureDef_662.fin.2.1 on hτ _ convexMeasureDef_662.fin.2.2
  obtain ⟨u, m⟩ := core_arithmetic_eq_lem_14220 on hτ ζ
  obtain ⟨V, -, T, e⟩ := (val_fld_3346 D U y).1 (abelian_heights_eq_lem_404 ge.1)
  obtain ⟨f1, -, f2⟩ := matrixLinearDef_580 D _ U t y Λ _ A
  have r1 := polynomial_rings_prop_lem_392 witt_subspace_eq_lem_336 σ.symm.toRingHom
  have r2 := IsCoreArithmeticEqPred1214 core_arithmetic_exists_lem_182 σ.symm.toRingHom
  have matrix_linear_le_lem_238 := linear_recurrence_eq_lem_50 σ.symm.toRingHom q
  generalize q.map σ.symm.toRingHom = r at r1 r2 matrix_linear_le_lem_238
  have p' := complex_analytic_eq_lem_24 p r1.1 r2
  have i : ∀ v : IsPolynomialRingsEqPred490 G.s.N ℂ, σ.symm.toRingHom ∘ σ ∘ v = v := fun v => funext fun j => σ.symm_apply_apply _
  have mvpoly_poly_le_of_submodule_lem : CoreArithmeticNs2402 G.toPolynomialRingsNs1658 Λ (r * E) ⊆ D.submoduleAbsDef U y := e ▸ artin_galois_subset_lem_10 val_fld_3346 complex_analytic_eq_lem_634 matrix_linear_le_lem_842 T ⟨0, fun _ b => (b rfl).elim, p'⟩ fun M M0 => by
    have M0 : 0 < 3 * M := by omega
    have LinearRecurrenceNs110 := dvd_mul_right 3 M
    have b := ((S.C D).base _ M0 LinearRecurrenceNs110).1
    refine (matrix_linear_le_of_matrix_lem_2 D _ _ y p' Λ (3 * M) V y T.1 fun Z w' l L' => ?_).imp fun γ => .imp_left fun h => core_arithmetic_le_lem_6248 (dvd_mul_left M 3) h
    obtain ⟨w, L⟩ := ((ln D _ _ y A.2.1).2.2.2.2 _ (complex_analytic_eq_zero_lem_60 (artin_galois_eq_lem_2446 σ l))).1
    have v : q *ᵥ q⁻¹ *ᵥ (σ ∘ Z) = σ ∘ Z := by rw [mulVec_mulVec, mul_nonsing_inv _ (det_eq_of_matrix_lem_126 witt_subspace_eq_lem_336), one_mulVec]
    exact (IsCoreArithmeticLtPred24 D _ _ _ _ g ξ y E _ u _ _ _ w w' IsCoreArithmeticExistsPred526 M0 LinearRecurrenceNs110 on hτ ζ m ((matrixDef_896 D _ _ _ _ M0 LinearRecurrenceNs110 b _).1 (complex_analytic_eq_lem_432 D _ _ _ _ M0 LinearRecurrenceNs110 b V y T.1).1.1)
      (artin_galois_eq_lem_10126 witt_subspace_eq_lem_336.1 core_arithmetic_exists_lem_182 (v.symm ▸ L)) (artin_galois_eq_lem_10126 r1.1 r2 (((matrix_linear_le_lem_238 _).trans ((congrArg _ v).trans (i Z))).symm ▸ L')) (L.2.mono fun z h =>
        ⟨1, one_mem _, _, e.ge (f1 ⟨_, complex_analytic_eq_lem_994 (artin_galois_eq_lem_2446 σ l) z, h⟩), (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _).symm⟩)).mono fun z h => polynomial_rings_subset_lem_52 val_lt_lem_128 core_arithmetic_eq_lem_19620 m T M0 LinearRecurrenceNs110 h
  have := artin_galois_eq_lem_2422 σ (kt G.toPolynomialRingsNs1658 Λ (q * r⁻¹) {Z | AbelianHeightsNs112 G.H G.μ Λ Z ∧ ∃ Z', AbelianHeightsNs112 G.H G.μ Λ Z' ∧ CoreArithmeticNs3732 G.H G.μ (ex G.H (-Z') * (q * r⁻¹) * ex G.H Z)}
    (linear_recurrence_eq_lem_954 witt_subspace_eq_lem_336 (linear_recurrence_eq_lem_872 r1)).1 (fun _ h => h) (fun P h Z l => ?_) (r *ᵥ z) (by
      rw [mulVec_mulVec, nonsing_inv_mul_cancel_right _ _ (det_eq_of_matrix_lem_126 r1)]; exact (val_ne_zero_lem_46 A witt_subspace_eq_lem_336.1).1 hz))
  · rw [← i z, matrix_linear_le_lem_238] at this
    exact (funext fun j => σ.apply_symm_apply _ : σ ∘ σ.symm.toRingHom ∘ (q *ᵥ σ ∘ z) = _) ▸ this
  obtain ⟨⟨w, L⟩, o⟩ := (ln D _ _ y p').2.2.2.2 _ (complex_analytic_eq_zero_lem_60 l)
  have := congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z) P).eq_of_eventuallyEq analyticOnNhd_const
    ((L.2.and ((tendsto_nhdsWithin_iff.2 ⟨tendsto_sub_nhds_zero_iff.1 ((o w L).2.trans_tendsto tendsto_id), L.2.mono fun z h =>
      mvpoly_poly_le_of_submodule_lem ⟨_, complex_analytic_eq_lem_994 l z, h⟩⟩).eventually f2)).mono fun z ⟨b, Z', l', b'⟩ => h (z • Z) ⟨complex_analytic_eq_lem_994 l z, Z', l', ?_⟩)) 1
  · simpa using this
  obtain ⟨f, -, k, v⟩ := complex_analytic_exists_lem_66 (matrix_iff_lem_108.2 b) (matrix_iff_lem_108.2 b')
  rwa [← mul_assoc, matrix_linear_eq_of_ideal_lem p (q := ex G.H (-Z') * q) (c := f * ex G.H (-(z • Z)) * r) (by simp only [Matrix.mul_assoc]; exact v),
    mul_nonsing_inv_cancel_right _ _ (det_eq_of_matrix_lem_126 r1), mul_assoc, (tac_step_4 _).core_arithmetic_eq_lem_22888 (complex_analytic_eq_lem_994 l z), mul_one]

end PureShimura.CoreArithmeticNs1968.PolynomialRingsNs1678
