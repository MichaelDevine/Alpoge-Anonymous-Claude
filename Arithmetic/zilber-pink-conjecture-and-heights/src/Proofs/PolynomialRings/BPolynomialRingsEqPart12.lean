import Proofs.CoreArithmetic.BCoreArithmetic42
import Proofs.PolynomialRings.SchemeSettingLevelPolynomialRingsEq
import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrix
import Proofs.CombinatoricsGraph.AbelianHeightsSumEqMatrixPart2
import Proofs.CombinatoricsGraph.AbelianHeightsExpAbsSum
import Proofs.CombinatoricsGraph.AbelianHeightsSumEq670

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.B
open Arithmetic2.AbelianHeights Matrix Complex MvPolynomial MatrixLinearNs2372
open MatrixLinearNs2372.SchemeSetting (complex_analytic_eq_lem_4 artinGaloisDef_26 toCoreArithmeticNs812)

variable {g M : ℕ}

theorem polynomial_rings_eq_lem_7030 (τ : ArtinGaloisNs1088 g) (x : artinGaloisDef_1040 g → ℝ) (z : Fin g → ℂ) :
    witt_subspace_prop_lem_328 τ x z = ex (IsCoreArithmeticLePred4 x ⬝ᵥ coreArithmeticDef_42 x / 2) * matrixSumMatrixDef_30 0 τ (fun j => -x (.inr j)) (coreArithmeticDef_42 x + z) := by
  rw [witt_subspace_prop_lem_328, matrixSumMatrixDef_30, ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have hu : (fun j => (((n j : ℝ) + -x (.inr j) : ℝ) : ℂ)) = torusFourierDef n - IsCoreArithmeticLePred4 x := by
    funext j; simp [torusFourierDef, IsCoreArithmeticLePred4, sub_eq_add_neg]
  rw [matrixDef_272, Multiset.map_zero, Multiset.prod_zero, one_mul, matrixDef_738, hu, coreArithmeticDef_2226, ex, ex, ← exp_add]
  congr 1; ring

theorem polynomial_rings_eq_lem_3656 [NeZero M] (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (z : Fin g → ℂ) :
    witt_subspace_prop_lem_328 τ (fun i => ((c i : ℕ) : ℝ) / M) z = artinGaloisDef_26 c * matrixDef_362 M τ z (complex_analytic_eq_lem_4 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => -(((c (.inr i) : ℕ) : ℝ) / M)) = fun i => (((complex_analytic_eq_lem_4 c).1 i : ℕ) : ℝ) / M +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else -1) i : ℤ) := by
    funext i
    show _ = (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M + _
    rcases SchemeSetting.polynomial_rings_eq_zero_lem_484 (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination -h'
  rw [polynomial_rings_eq_lem_7030, e, combinatorics_graph_eq_of_matrix_lem_72]
  congr 1
  · rw [artinGaloisDef_26]
    congr 1
    simp only [dotProduct, coreArithmeticDef_42, IsCoreArithmeticLePred4]
    push_cast
    rw [Finset.sum_div, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  · refine tsum_congr fun n => ?_
    have hb : coreArithmeticDef_42 (fun i => ((c i : ℕ) : ℝ) / M) + z = fun j => z j + (((complex_analytic_eq_lem_4 c).2 j : ℕ) : ℂ) / M := by
      funext j
      show _ = z j + ((c (.inl j) : ℕ) : ℂ) / M
      simp [coreArithmeticDef_42, add_comm]
    rw [hb]
    simp [matrixDef_272, matrixDef_738]

theorem polynomial_rings_eq_lem_4612 [NeZero M] {τ : ArtinGaloisNs1088 g} (hτ : τ.IsSymm) (y : artinGaloisDef_1040 g → ℝ) :
    toCoreArithmeticNs812 (convex_measure_eq_lem_120 M τ y) = ex (-(IsCoreArithmeticLePred4 y ⬝ᵥ mvpolyPolyDef_626 τ y) / 2) • matrixMatrixDef_128 M τ (mvpolyPolyDef_626 τ y) := by
  ext c
  obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
  refine mul_left_cancel₀ (SchemeSetting.artin_galois_ne_zero_lem_426 i) ?_
  rw [SchemeSetting.polynomial_rings_eq_lem_3766, convex_measure_eq_lem_120, convex_measure_eq_lem_46 hτ, polynomial_rings_eq_lem_3656, mul_left_comm]; rfl

theorem deriv_eq_zero_lem_26 (hM : 0 < M) (h2 : 2 ∣ M) {τ : ArtinGaloisNs1088 g} (hτ : Siegel τ) : ContDiff ℂ 1 (matrixMatrixDef_128 M τ) ∧
    ∀ (z : Fin g → ℂ) (s : ℂ) (v : Fin g → ℂ),
      s • matrixMatrixDef_128 M τ z + fderiv ℂ (matrixMatrixDef_128 M τ) z v = 0 → s = 0 ∧ v = 0 := by
  have hd := fun c => matrix_linear_eq_lem_3716 g M τ c hτ
  refine ⟨?_, fun z s v core_arithmetic_eq_lem_15176 => ?_⟩
  · obtain ⟨ε, hε, -, hs⟩ := matrix_linear_eq_lem_914 g M τ hτ
    refine contDiff_pi.2 fun c => ?_
    have h1 : ContDiff ℂ 1 fun z : Fin g → ℂ => ((0 : matrixDef_580 g → ℂ), z) := by fun_prop
    have := (hs c).comp_contDiff h1 fun z => ⟨Metric.mem_ball_self hε, Set.mem_univ _⟩
    simpa [Function.comp_def, matrixSumMatrixDef_22, matrixMatrixDef_128] using this
  · have hl := Fintype.linearIndependent_iff.1 (Arithmetic2.AbelianHeights.WittSubspaceNs1154.witt_subspace_eq_lem_2102 g M τ z hM h2 hτ)
      (fun o => o.elim s v) (by
        rw [Fintype.sum_option, ← core_arithmetic_eq_lem_15176]
        congr 1
        ext c
        have e1 : fderiv ℂ (matrixMatrixDef_128 M τ) z v c =
            fderiv ℂ (fun w => matrixDef_362 M τ w c) z v := by
          have := fderiv_pi (𝕜 := ℂ) (x := z) (φ := fun c w => matrixDef_362 M τ w c) fun c => hd c z
          exact congrFun (congrArg (fun L : (Fin g → ℂ) →L[ℂ] CoreArithmeticNs3768 g M → ℂ => L v) this) c
        have e2 : v = ∑ j, v j • (Pi.single j 1 : Fin g → ℂ) := by
          ext j; simp [Pi.single_apply]
        rw [e1]
        conv_rhs => rw [e2]
        simp)
    exact ⟨hl none, funext fun j => hl (some j)⟩

theorem polynomial_rings_exists_of_mvpoly_poly_lem_60 (hF : MvpolyPolyIdealStruct116) (hM : 0 < M) (h2 : 2 ∣ M) {τ : ArtinGaloisNs1088 g} (hτ : Siegel τ) (x : CoreArithmeticNs3768 g M → ℂ)
    (hx : x ≠ 0) (h : ∀ k (P : MvPolynomial (CoreArithmeticNs3768 g M) ℂ), P.IsHomogeneous k →
      (∀ z, eval (matrixMatrixDef_128 M τ z) P = 0) → eval x P = 0) :
    ∃ (s : ℂ) (z : Fin g → ℂ), x = s • matrixMatrixDef_128 M τ z := by
  classical
  obtain ⟨hs, h_step_hyp_35612⟩ := deriv_eq_zero_lem_26 hM h2 hτ
  obtain ⟨k, hrel⟩ := SchemeSetting.mvpoly_poly_sum_exists_lem_16 g M hM
  replace hrel := hrel τ hτ
  have coeff_ne_zero_of_val_lem := fun z => WittSubspaceNs1154.witt_subspace_eq_lem_2032 g M τ z hM h2 hτ
  have hper : ∀ z, ∃ y ∈ Set.Icc (0 : artinGaloisDef_1040 g → ℝ) fun _ => 2 * M, ∃ κ : ℂ,
      matrixMatrixDef_128 M τ z = κ • matrixMatrixDef_128 M τ (mvpolyPolyDef_626 τ y) := by
    intro z
    obtain ⟨y, rfl⟩ := core_arithmetic_exists_lem_1058 hτ z
    have hM' : (0 : ℝ) < 2 * M := by positivity
    let l : artinGaloisDef_1040 g → ℤ := fun i => ⌊y i / (2 * M)⌋
    refine ⟨fun i => y i - l i * (2 * M), ⟨fun i => Int.sub_floor_div_mul_nonneg _ hM',
      fun i => (Int.sub_floor_div_mul_lt _ hM').le⟩, ?_⟩
    have e : mvpolyPolyDef_626 τ y = mvpolyPolyDef_626 τ (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • matrixDef_858 (fun j => l (.inl j)) +
        (2 * M : ℂ) • τ *ᵥ matrixDef_858 fun j => -l (.inr j) := by
      have e1 : coreArithmeticDef_42 y = coreArithmeticDef_42 (fun i => y i - l i * (2 * M)) + (2 * M : ℂ) • matrixDef_858 fun j => l (.inl j) := by
        funext j; simp [coreArithmeticDef_42, matrixDef_858]; ring
      have e2 : IsCoreArithmeticLePred4 y = IsCoreArithmeticLePred4 (fun i => y i - l i * (2 * M)) - (2 * M : ℂ) • matrixDef_858 fun j => -l (.inr j) := by
        funext j; simp [IsCoreArithmeticLePred4, matrixDef_858]; ring
      rw [mvpolyPolyDef_626, mvpolyPolyDef_626, e1, e2, mulVec_sub, mulVec_smul]; abel
    exact ⟨_, funext fun c => by
      rw [e, matrixMatrixDef_128, SchemeSetting.matrix_linear_eq_of_matrix_lem_674 hM hτ.1, SchemeSetting.matrix_linear_eq_of_matrix_lem_684 hM hτ.1]; rfl⟩
  have deriv_card_coeff_prop_lem : Continuous (mvpolyPolyDef_626 τ) := by unfold mvpolyPolyDef_626 coreArithmeticDef_42 IsCoreArithmeticLePred4; fun_prop
  generalize matrixMatrixDef_128 M τ = φ at *
  have hd : Differentiable ℂ φ := hs.differentiable one_ne_zero
  have hcd : Differentiable ℂ (ComplexAnalyticAnalysisNs.cone_2 φ) := by unfold ComplexAnalyticAnalysisNs.cone_2; fun_prop
  have polynomial_rings_eq_lem_148 : IsClosed (Set.range (ComplexAnalyticAnalysisNs.cone_2 φ)) := by
    haveI : CompactSpace (Set.Icc (0 : artinGaloisDef_1040 g → ℝ) fun _ => 2 * M) := isCompact_iff_compactSpace.1 isCompact_Icc
    have hc := hd.continuous
    have := isClosedMap_fst_of_compactSpace (X := CoreArithmeticNs3768 g M → ℂ)
      {p : (CoreArithmeticNs3768 g M → ℂ) × Set.Icc (0 : artinGaloisDef_1040 g → ℝ) fun _ => 2 * M |
        ∀ a b, φ (mvpolyPolyDef_626 τ p.2) a * p.1 b = φ (mvpolyPolyDef_626 τ p.2) b * p.1 a}
      (by simp only [Set.setOf_forall]
          exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_eq (by fun_prop) (by fun_prop))
    convert this using 1
    ext w
    constructor
    · rintro ⟨⟨s, z⟩, rfl⟩
      obtain ⟨y, hy, κ, e⟩ := hper z
      exact ⟨(_, ⟨y, hy⟩), fun a b => by simp only [ComplexAnalyticAnalysisNs.cone_2, e, Pi.smul_apply, smul_eq_mul]; ring, rfl⟩
    · rintro ⟨⟨w, y⟩, hp, rfl⟩
      obtain ⟨a, ha⟩ := Function.ne_iff.1 (coeff_ne_zero_of_val_lem (mvpolyPolyDef_626 τ y))
      exact ⟨(_, _), (ComplexAnalyticAnalysisNs.polynomial_rings_eq_lem_6126 ha (hp a)).symm⟩
  have hmem : ∀ P, P ∈ vanishingIdeal ℂ (Set.range (ComplexAnalyticAnalysisNs.cone_2 φ)) ↔ ∀ q, eval (ComplexAnalyticAnalysisNs.cone_2 φ q) P = 0 := fun P =>
    ⟨fun h q => h _ ⟨q, rfl⟩, by rintro h _ ⟨q, rfl⟩; exact h q⟩
  generalize hP : vanishingIdeal ℂ (Set.range (ComplexAnalyticAnalysisNs.cone_2 φ)) = P at hmem
  haveI hprime : P.IsPrime := ⟨fun h1 => by simpa using (hmem 1).1 (h1 ▸ Submodule.mem_top) 0, fun {p q} hpq => by
    by_contra hc
    rw [not_or, hmem, hmem, not_forall, not_forall] at hc
    obtain ⟨w, hw⟩ := ComplexAnalyticAnalysisNs.prod_exists_of_diff_lem Finset.univ (fun (b : Bool) w => eval (ComplexAnalyticAnalysisNs.cone_2 φ w) (cond b p q))
      (fun b => by
        have := (ComplexAnalyticAnalysisNs.mvpoly_poly_eq_lem_712 (cond b p q)).comp hcd
        exact this) (by rintro (_ | _); exacts [hc.2, hc.1])
    exact hw (by simpa using (hmem _).1 hpq w)⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hx
  obtain ⟨q, e⟩ := hF _ P (X c₀) (g + 1) _ hprime hP
    (fun q => by
      by_contra hc
      push Not at hc
      have hi : AlgebraicIndependent ℂ fun i => Ideal.Quotient.mkₐ ℂ P (q i) := by
        rw [algebraicIndependent_iff]
        intro R hR
        by_contra h_step_hyp_14068
        refine hc R h_step_hyp_14068 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
        rw [← comp_aeval] at hR
        exact hR
      haveI : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
          (MvPolynomial (CoreArithmeticNs3768 g M) ℂ ⧸ P) := ⟨fun d => by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ P d
        refine isAlgebraic_algebraMap (⟨_, ?_⟩ : Algebra.adjoin ℂ (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c)))
        rw [Algebra.adjoin_range_eq_range_aeval]
        exact ⟨f, (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ ℂ P)) f).symm⟩⟩
      haveI : FaithfulSMul ℂ (MvPolynomial (CoreArithmeticNs3768 g M) ℂ ⧸ P) :=
        (faithfulSMul_iff_algebraMap_injective _ _).2 hi.algebraMap_injective
      obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := ℂ)
        (Set.range fun c => Ideal.Quotient.mkₐ ℂ P (X c))
      have hle : Cardinal.mk (Option (Option (Fin g))) ≤ Cardinal.mk t := by
        rw [hb.cardinalMk_eq_trdeg]
        exact le_trans (by simp) hi.cardinalMk_le_trdeg
      obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hle
      choose j hj using fun o => ht (ι o).2
      obtain ⟨R, MatrixLinearNs1918, h_step_hyp_7844, ComplexAnalyticNs166⟩ := hrel (LinearMap.funLeft ℂ ℂ j)
      refine MatrixLinearNs1918 (algebraicIndependent_iff.1 (hb.1.comp ι ι.injective) R ?_)
      rw [show (Subtype.val ∘ ι) = fun o => Ideal.Quotient.mkₐ ℂ P (X (j o)) from funext fun o => (hj o).symm,
        ← comp_aeval]
      refine Ideal.Quotient.eq_zero_iff_mem.2 ((hmem _).2 fun w => ?_)
      have := ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_38 h_step_hyp_7844 w.1 (LinearMap.funLeft ℂ ℂ j (φ w.2))
      rw [ComplexAnalyticNs166, mul_zero] at this
      rw [← this]
      change eval (ComplexAnalyticAnalysisNs.cone_2 φ w) (aeval (fun o => X (j o)) R) = _
      rw [show aeval (fun o => X (j o)) R = rename j R from DFunLike.congr_fun (rename_eq_aeval j).symm R,
        eval_rename]
      rfl)
    (fun w hw _ => polynomial_rings_eq_lem_148.closure_subset hw)
    (by
      rintro _ ⟨q, rfl⟩ h0
      have hq : q.1 ≠ 0 := fun e => h0 (by simp [ComplexAnalyticAnalysisNs.cone_2, e])
      let e : (Fin (g + 1) → ℂ) ≃L[ℂ] ℂ × (Fin g → ℂ) := ContinuousLinearEquiv.ofFinrankEq (by simp [add_comm])
      have h3 := (hasFDerivAt_fst (𝕜 := ℂ) (p := q)).smul ((hd q.2).hasFDerivAt.comp q hasFDerivAt_snd)
      have h4 : HasFDerivAt (fun w => q + e w) (e : (Fin (g + 1) → ℂ) →L[ℂ] ℂ × (Fin g → ℂ)) 0 :=
        e.hasFDerivAt.const_add q
      have h5 := HasFDerivAt.comp (g := ComplexAnalyticAnalysisNs.cone_2 φ) 0 (by rw [map_zero, add_zero]; exact h3) h4
      refine ⟨ComplexAnalyticAnalysisNs.cone_2 φ ∘ fun w => q + e w, 1, one_pos, by simp,
        (hcd.comp (e.differentiable.const_add q)).differentiableOn, ?_, fun w _ => ⟨_, rfl⟩⟩
      rw [h5.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v core_arithmetic_eq_lem_15176 => ?_
      have hv' : (e v).1 • φ q.2 + fderiv ℂ φ q.2 (q.1 • (e v).2) = 0 := by
        rw [map_smul, add_comm]
        simpa using core_arithmetic_eq_lem_15176
      obtain ⟨e1, e2⟩ := h_step_hyp_35612 _ _ _ hv'
      exact e.map_eq_zero_iff.1 (Prod.ext e1 ((smul_eq_zero.1 e2).resolve_left hq)))
    x (fun p hp => by
      show eval x p = 0
      rw [← sum_homogeneousComponent p, map_sum]
      exact Finset.sum_eq_zero fun k _ => h k _ (homogeneousComponent_isHomogeneous k p) fun z =>
        SchemeSetting.coeff_eq_of_mvpoly_poly_lem_320 p _ (fun s => by simpa only [ComplexAnalyticAnalysisNs.cone_2] using (hmem p).1 hp (s, z)) k)
    (by simpa using hc₀)
  exact ⟨q.1, q.2, e.symm⟩

theorem complex_analytic_eq_lem_152 (hF : MvpolyPolyIdealStruct116) : MvpolyPolyIdealStruct148 := by
  intro g M hM h2 τ hτ
  haveI : NeZero M := ⟨hM.ne'⟩
  have e := polynomial_rings_eq_lem_4612 (M := M) hτ.1
  refine ⟨fun y h0 => ?_, fun y y' ⟨s, hs, sum_eq_lem_1098⟩ => ?_, fun y η s hd => ?_, fun x hx h => ?_⟩
  · have := e y
    rw [h0, map_zero] at this
    exact WittSubspaceNs1154.witt_subspace_eq_lem_2032 g M τ _ hM h2 hτ ((smul_eq_zero.1 this.symm).resolve_left (torus_fourier_ne_zero_lem_4 _))
  · have h1 := congrArg toCoreArithmeticNs812 sum_eq_lem_1098
    rw [map_smul, e, e, ← eq_inv_smul_iff₀ (torus_fourier_ne_zero_lem_4 _), smul_smul, smul_smul] at h1
    obtain ⟨p, q, h3⟩ := core_arithmetic_eq_lem_8680 WittSubspaceNs1154.core_arithmetic_eq_lem_19734
      WittSubspaceNs1154.witt_subspace_eq_lem_2032 g M τ _ _ hM h2 hτ
      ⟨_, mul_ne_zero (mul_ne_zero (inv_ne_zero (torus_fourier_ne_zero_lem_4 _)) hs) (torus_fourier_ne_zero_lem_4 _), h1⟩
    refine ⟨Sum.elim q (-p), matrix_linear_eq_lem_1214 hτ ?_⟩
    rw [h3, core_arithmetic_eq_lem_18502]
    congr 1
    funext j
    simp [mvpolyPolyDef_626, coreArithmeticDef_42, IsCoreArithmeticLePred4, matrixMatrixDef_236, mulVec, dotProduct, Finset.mul_sum, mul_add, add_comm, mul_left_comm]
  · obtain ⟨hs, h_step_hyp_35612⟩ := deriv_eq_zero_lem_26 hM h2 hτ
    have d0 : HasDerivAt (fun t : ℂ => mvpolyPolyDef_626 τ y + t • mvpolyPolyDef_626 τ η) (mvpolyPolyDef_626 τ η) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (mvpolyPolyDef_626 τ η)).const_add (mvpolyPolyDef_626 τ y)
    have d1 := HasFDerivAt.comp_hasDerivAt (l := matrixMatrixDef_128 M τ) (0 : ℂ)
      (by rw [zero_smul, add_zero]; exact (hs.differentiable one_ne_zero (mvpolyPolyDef_626 τ y)).hasFDerivAt) d0
    have d2 : DifferentiableAt ℂ (fun t : ℂ => ex (-((IsCoreArithmeticLePred4 y + t • IsCoreArithmeticLePred4 η) ⬝ᵥ (mvpolyPolyDef_626 τ y + t • mvpolyPolyDef_626 τ η)) / 2)) 0 := by
      unfold ex dotProduct; fun_prop
    obtain ⟨κ, d3⟩ : ∃ κ, HasDerivAt (fun t : ℂ => ex (-((IsCoreArithmeticLePred4 y + t • IsCoreArithmeticLePred4 η) ⬝ᵥ (mvpolyPolyDef_626 τ y + t • mvpolyPolyDef_626 τ η)) / 2)) κ 0 :=
      ⟨_, d2.hasDerivAt⟩
    refine core_arithmetic_eq_zero_lem_160 hτ ((smul_eq_zero.1 (h_step_hyp_35612 (mvpolyPolyDef_626 τ y) (κ - s * ex (-(IsCoreArithmeticLePred4 y ⬝ᵥ mvpolyPolyDef_626 τ y) / 2))
      (ex (-(IsCoreArithmeticLePred4 y ⬝ᵥ mvpolyPolyDef_626 τ y) / 2) • mvpolyPolyDef_626 τ η) (funext fun c => ?_)).2).resolve_left (torus_fourier_ne_zero_lem_4 _))
    obtain ⟨i, rfl⟩ := complex_analytic_eq_lem_4.surjective c
    have core_arithmetic_le_lem_3474 := ((d3.mul (hasDerivAt_pi.1 d1 (complex_analytic_eq_lem_4 i))).const_mul (artinGaloisDef_26 i)).comp_ofReal (z := 0)
    have e1 : ∀ w, convex_measure_eq_lem_120 M τ w i = artinGaloisDef_26 i * (ex (-(IsCoreArithmeticLePred4 w ⬝ᵥ mvpolyPolyDef_626 τ w) / 2) * matrixMatrixDef_128 M τ (mvpolyPolyDef_626 τ w) (complex_analytic_eq_lem_4 i)) :=
      fun w => by rw [← SchemeSetting.polynomial_rings_eq_lem_3766 (convex_measure_eq_lem_120 M τ w), e]; rfl
    have combinatorics_graph_eq_lem_3330 := hd i
    simp only [e1, core_arithmetic_eq_lem_14616, core_arithmetic_eq_lem_14098, core_arithmetic_eq_lem_18502, core_arithmetic_eq_lem_8338] at combinatorics_graph_eq_lem_3330
    have matrix_eq_zero_lem_198 := combinatorics_graph_eq_lem_3330.unique core_arithmetic_le_lem_3474
    simp only [Function.comp_apply, zero_smul, add_zero] at matrix_eq_zero_lem_198
    refine mul_left_cancel₀ (SchemeSetting.artin_galois_ne_zero_lem_426 i) ?_
    simp only [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    linear_combination -matrix_eq_zero_lem_198
  · obtain ⟨s, z, h1⟩ := polynomial_rings_exists_of_mvpoly_poly_lem_60 hF hM h2 hτ (toCoreArithmeticNs812 x) (fun h0 => hx (SchemeSetting.inj_prod_mem_lem (by rw [h0, map_zero])))
      fun k P hP core_arithmetic_eq_lem_15176 => by
        obtain ⟨Q, hQ, coreArithmeticDef_482⟩ := ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_26 hP (toCoreArithmeticNs812 (g := g) (M := M))
        refine (coreArithmeticDef_482 x).trans (h k Q hQ fun y => (coreArithmeticDef_482 _).symm.trans ?_)
        show eval (toCoreArithmeticNs812 (convex_measure_eq_lem_120 M τ y)) P = 0
        rw [e, ComplexAnalyticAnalysisNs.complex_analytic_eq_of_mvpoly_poly_lem_38 hP, core_arithmetic_eq_lem_15176, mul_zero]
    obtain ⟨y, rfl⟩ := core_arithmetic_exists_lem_1058 hτ z
    have h3 : x = (s / ex (-(IsCoreArithmeticLePred4 y ⬝ᵥ mvpolyPolyDef_626 τ y) / 2)) • convex_measure_eq_lem_120 M τ y :=
      SchemeSetting.inj_prod_mem_lem (by rw [map_smul, e, smul_smul, div_mul_cancel₀ _ (torus_fourier_ne_zero_lem_4 _), h1])
    exact ⟨y, _, fun h0 => hx (by rw [h3, h0, zero_smul]), h3⟩

end OptimalSubvarieties.B
