import Proofs.WittSubspace.TAbelianHeightsNs22

namespace SchemesCurvesNs286.T

open CategoryTheory AlgebraicGeometry Matrix ArtinGaloisNs790 CoreArithmeticNs1168.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : AlgClosureLoc10} {e : AlgebraicNumbers →+* ℂ} {B : SchemesCurvesNs602 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ SchemesCurvesNs36.ArtinGaloisNs1088 B (e.comp (algebraMap M AlgebraicNumbers))} {σ : RingAut ℂ}

theorem schemes_curves_exists_lem_94 (k : AbelianHeightsNs22 Λ) : ∃ r : ℝ, ∀ z, ∃ l ∈ Λ, z + l ∈ Metric.closedBall (0 : Fin g → ℂ) r := by
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := exists_linearIndependent ℝ (Λ : Set (Fin g → ℂ))
  have := polynomial_rings_eq_lem_3516.setFinite.fintype
  refine ⟨∑ x : b, ‖x.1‖, fun z => ?_⟩
  have : z ∈ Submodule.span ℝ (Set.range ((↑) : b → _)) := by
    rw [Subtype.range_coe, polynomial_rings_eq_lem_4406, k.2]; trivial
  obtain ⟨t, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  refine ⟨∑ x : b, -⌊t x⌋ • x.1, sum_mem fun x _ => zsmul_mem (mvpoly_poly_eq_lem_1986 x.2) _, ?_⟩
  rw [mem_closedBall_zero_iff, ← Finset.sum_add_distrib]
  refine norm_sum_le_of_le _ fun x _ => ?_
  rw [← Int.cast_smul_eq_zsmul ℝ, ← add_smul, norm_smul, Int.cast_neg, ← sub_eq_add_neg,
    Int.self_sub_floor, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

theorem norm_abs_le_lem_68 (k : AbelianHeightsNs22 Λ) (r : ℝ) : {l : Λ | ‖l.1‖ ≤ r}.Finite := by
  have := (Λ.tendsto_coe_cofinite_of_discrete (isDiscrete_iff_discreteTopology.2 k.1)).eventually
    (isCompact_closedBall (0 : Fin g → ℂ) r).compl_mem_cocompact
  simpa [Filter.eventually_cofinite] using this

theorem schemes_curves_ne_zero_of_diff_on_diff_lem (h : SchemesCurvesNs156 Λ R) {W W' q q'} (a : R W q) (b : R W' q') {c : (Fin g → ℂ) → ℂ}
    (c1 : DifferentiableOn ℂ c (W ∩ W')) (c2 : ∀ z ∈ W ∩ W', q' z = c z • q z) {z}
    (hz : z ∈ W ∩ W') : c z ≠ 0 := fun c0 => by
  obtain ⟨d, d1, d2⟩ := h.rel _ _ _ _ b a
  rw [Set.inter_comm] at d1 d2
  have o := ((h.artin_galois_prop_lem_1672 _ _ a).1.inter (h.artin_galois_prop_lem_1672 _ _ b).1).mem_nhds hz
  have matrix_linear_le_lem_368 := (d1.continuousOn.continuousAt o).mul (c1.continuousOn.continuousAt o)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := (((h.artin_galois_prop_lem_1672 _ _ a).2.2 z hz.1).and_eventually
    ((matrix_linear_le_lem_368.eventually_ne (y := 1) (by simp [c0])).and o)).exists
  have := d2 y h_val_hyp_172
  rw [c2 y h_val_hyp_172, smul_smul] at this
  exact y2 (smul_left_injective ℂ core_arithmetic_le_lem_1694 (this.symm.trans (one_smul _ _).symm))

theorem SchemesCurvesNs156.schemes_curves_exists_lem_122 (h : SchemesCurvesNs156 Λ R) (k : AbelianHeightsNs22 Λ) : ∃ φ, WittSubspaceStruct190 Λ R φ := by
  classical
  choose W₀ q₀ abelianHeightsDef_260 complexAnalyticDef_38 using h.ex
  choose ρ IsCoreArithmeticExistsPred468 hρ using fun x => Metric.nhds_basis_closedBall.mem_iff.1
    ((h.artin_galois_prop_lem_1672 _ _ (complexAnalyticDef_38 x)).1.mem_nhds (abelianHeightsDef_260 x))
  obtain ⟨r, hr⟩ := schemes_curves_exists_lem_94 k
  obtain ⟨T, -, hT⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).elim_nhds_subcover
    (fun x => Metric.ball x (ρ x)) fun x _ => Metric.ball_mem_nhds x (IsCoreArithmeticExistsPred468 x)
  choose! c c1 c2 using fun (i : T × Λ) W q (a : R W q) =>
    h.rel _ _ _ _ (h.convex_measure_exists_lem_240 i.2.1 i.2.2 _ _ (complexAnalyticDef_38 i.1.1)) a
  let χ : T × Λ → (Fin g → ℂ) → ℝ := fun i z => max 0 (ρ i.1.1 - dist (z + i.2.1) i.1.1)
  have h_cont_hyp_200 : ∀ i, Continuous (χ i) := fun i => by fun_prop
  have h_ne_zero_hyp_962 : ∀ i z, χ i z ≠ 0 → z + i.2.1 ∈ Metric.ball i.1.1 (ρ i.1.1) := fun i z n =>
    by_contra fun m => n (max_eq_left (sub_nonpos.2 (not_lt.1 m)))
  have mvpoly_poly_le_of_submodule_lem : LocallyFinite fun i => Function.support (χ i) := fun z => by
    refine ⟨_, Metric.ball_mem_nhds z one_pos, (Set.finite_iUnion fun x : T =>
      (norm_abs_le_lem_68 k (ρ x + ‖x.1‖ + ‖z‖ + 1)).image fun l => (x, l)).subset ?_⟩
    rintro ⟨x, l⟩ ⟨y, core_arithmetic_le_lem_1694, y2⟩
    refine Set.mem_iUnion.2 ⟨x, l, ?_, rfl⟩
    have a1 := h_ne_zero_hyp_962 _ _ core_arithmetic_le_lem_1694
    rw [mem_ball_iff_norm] at a1 y2
    have : l.1 = (y + l.1 - x.1) + x.1 - (y - z) - z := by abel
    change ‖l.1‖ ≤ _
    rw [this]
    linarith [norm_sub_le (y + l.1 - x.1 + x.1 - (y - z)) z,
      norm_sub_le (y + l.1 - x.1 + x.1) (y - z), norm_add_le (y + l.1 - x.1) x.1]
  let F : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → T × Λ → (Fin g → ℂ) → ℝ :=
    fun W q i z => χ i z * ‖c i W q z‖
  have sub : ∀ W q i, Function.support (F W q i) ⊆ Function.support (χ i) :=
    fun W q i z => left_ne_zero_of_mul
  have pos : ∀ W q, R W q → ∀ z ∈ W, 0 < ∑ᶠ i, F W q i z := fun W q a z hz => by
    refine finsum_pos (fun i => mul_nonneg (le_max_left _ _) (norm_nonneg _)) ?_
      ((mvpoly_poly_le_of_submodule_lem.subset (sub W q)).point_finite z)
    obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hr z
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := Set.mem_iUnion₂.1 (hT sqrtNormIntegralDef)
    refine ⟨(⟨x, x1⟩, ⟨l, l1⟩), mul_pos (lt_max_of_lt_right (sub_pos.2 core_arithmetic_le_lem_5742)) (norm_pos_iff.2 ?_)⟩
    exact schemes_curves_ne_zero_of_diff_on_diff_lem h (h.convex_measure_exists_lem_240 l l1 _ _ (complexAnalyticDef_38 x)) a (c1 (⟨x, x1⟩, ⟨l, l1⟩) W q a) (c2 (⟨x, x1⟩, ⟨l, l1⟩) W q a)
      ⟨hρ x (Metric.ball_subset_closedBall core_arithmetic_le_lem_5742), hz⟩
  refine ⟨fun W q z => Real.log (∑ᶠ i, F W q i z), fun W q a => ?_, fun W q W' q' a b l hl z hz hz' => ?_⟩
  · refine ContinuousOn.log ?_ fun z hz => (pos W q a z hz).ne'
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_finsum (f := fun i (z : W) => F W q i z) (fun i => ?_)
      (((mvpoly_poly_le_of_submodule_lem.subset (sub W q)).preimage_continuous continuous_subtype_val).subset fun _ => subset_rfl)
    refine (continuousOn_iff_continuous_restrict (f := F W q i) (s := W)).1 fun z hz =>
      ContinuousAt.continuousWithinAt ?_
    by_cases m : z + i.2.1 ∈ Metric.closedBall i.1.1 (ρ i.1.1)
    · exact (h_cont_hyp_200 i).continuousAt.mul ((c1 i W q a).continuousOn.continuousAt
        (((h.artin_galois_prop_lem_1672 _ _ (h.convex_measure_exists_lem_240 i.2.1 i.2.2 _ _ (complexAnalyticDef_38 i.1.1))).1.inter (h.artin_galois_prop_lem_1672 _ _ a).1).mem_nhds
          ⟨hρ _ m, hz⟩)).norm
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(continuous_add_const i.2.1).continuousAt.eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds m)] with y hy
      exact (mul_eq_zero_of_left (by_contra fun n =>
        hy (Metric.ball_subset_closedBall (h_ne_zero_hyp_962 i y n))) _).symm
  · rw [Real.exp_log (pos W q a z hz), Real.exp_log (pos W' q' b _ hz'), finsum_mul, finsum_mul,
      ← finsum_comp_equiv ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)))]
    refine finsum_congr fun i => ?_
    have e : χ ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) z = χ i (z + l) := by
      simp [χ, add_assoc]
    simp only [F, e]
    by_cases n : χ i (z + l) = 0
    · simp [n]
    have m := hρ _ (Metric.ball_subset_closedBall (h_ne_zero_hyp_962 _ _ n))
    rw [c2 i W' q' b _ ⟨m, hz'⟩, c2 ((Equiv.refl T).prodCongr (Equiv.addLeft (⟨l, hl⟩ : Λ)) i) W q a z
      ⟨by simpa [add_assoc] using m, hz⟩, norm_smul, norm_smul]
    simp [add_assoc, mul_left_comm, mul_assoc]

theorem schemes_curves_eq_lem_2654 (h : H.IsHermitian) (z y : Fin g → ℂ) : coreArithmeticDef_20 H y z = star (coreArithmeticDef_20 H z y) := by
  simp only [coreArithmeticDef_20]
  rw [← star_dotProduct_star, star_star, star_mulVec, h.eq, dotProduct_mulVec]

theorem schemes_curves_eq_lem_388 (z y x : Fin g → ℂ) : coreArithmeticDef_20 H (z + y) x = coreArithmeticDef_20 H z x + coreArithmeticDef_20 H y x := by
  simp only [coreArithmeticDef_20, mulVec_add, dotProduct_add]

theorem schemes_curves_eq_lem_106 (h : H.IsHermitian) (z y : Fin g → ℂ) :
    (coreArithmeticDef_20 H (z + y) (z + y)).re = (coreArithmeticDef_20 H z z).re + 2 * (coreArithmeticDef_20 H y z).re + (coreArithmeticDef_20 H y y).re := by
  have : (coreArithmeticDef_20 H z y).re = (coreArithmeticDef_20 H y z).re := by rw [schemes_curves_eq_lem_2654 h z y]; simp
  simp only [coreArithmeticDef_20, mulVec_add, dotProduct_add, star_add, add_dotProduct, Complex.add_re] at this ⊢
  linarith

theorem exp_norm_exists_lem_20 {ϑ : (Fin g → ℂ) → I → ℂ} (h : MatrixLinearNs948 Λ H ϑ) (k : AbelianHeightsNs22 Λ) :
    ∃ C, ∀ z, ‖ϑ z‖ ≤ C * Real.exp (Real.pi / 2 * (coreArithmeticDef_20 H z z).re) := by
  obtain ⟨r, hr⟩ := schemes_curves_exists_lem_94 k
  have matrix_linear_le_lem_368 : Continuous fun z => ‖ϑ z‖ * Real.exp (-(Real.pi / 2 * (coreArithmeticDef_20 H z z).re)) := by
    have := h.diff.continuous
    simp only [coreArithmeticDef_20]
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Fin g → ℂ) r).bddAbove_image matrix_linear_le_lem_368.continuousOn
  refine ⟨C, fun z => ?_⟩
  obtain ⟨l, l1, sqrtNormIntegralDef⟩ := hr z
  obtain ⟨χ, c1, c2⟩ := h.convex_measure_exists_lem_240 l l1
  have := hC ⟨_, sqrtNormIntegralDef, rfl⟩
  simp only [c2, norm_smul, norm_mul, c1, one_mul, Complex.norm_exp, schemes_curves_eq_lem_106 h.core_arithmetic_eq_lem_19180] at this
  rw [mul_right_comm, ← Real.exp_add] at this
  rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, ← Real.exp_neg, mul_comm]
  convert this using 3
  rw [schemes_curves_eq_lem_2654 h.core_arithmetic_eq_lem_19180 z l]
  simp
  ring

theorem exp_norm_le_lem_78 {ϑ : (Fin g → ℂ) → I → ℂ} (h : MatrixLinearNs948 Λ H ϑ) (k : AbelianHeightsNs22 Λ) (z v : Fin g → ℂ) :
    ∃ C, ∀ t : ℂ, ‖Complex.exp (-(Real.pi * (t * coreArithmeticDef_20 H v z))) • ϑ (z + t • v)‖ ≤
      C * Real.exp (Real.pi / 2 * (‖t‖ ^ 2 * (coreArithmeticDef_20 H v v).re)) := by
  obtain ⟨C, hC⟩ := exp_norm_exists_lem_20 h k
  refine ⟨C * Real.exp (Real.pi / 2 * (coreArithmeticDef_20 H z z).re), fun t => ?_⟩
  rw [norm_smul, Complex.norm_exp]
  refine (mul_le_mul_of_nonneg_left (hC _) (Real.exp_pos _).le).trans_eq ?_
  have e1 : coreArithmeticDef_20 H (t • v) z = t * coreArithmeticDef_20 H v z := by simp [coreArithmeticDef_20, mulVec_smul]
  have e2 : coreArithmeticDef_20 H (t • v) (t • v) = ((‖t‖ ^ 2 : ℝ) : ℂ) * coreArithmeticDef_20 H v v := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    simp [coreArithmeticDef_20, mulVec_smul, mul_assoc]
  rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add, schemes_curves_eq_lem_106 h.core_arithmetic_eq_lem_19180, e1, e2,
    Complex.re_ofReal_mul, Complex.neg_re, Complex.re_ofReal_mul]
  congr 2
  ring

theorem schemes_curves_eq_lem_876 {ϑ : (Fin g → ℂ) → I → ℂ} (h : MatrixLinearNs948 Λ H ϑ) (k : AbelianHeightsNs22 Λ) (z : Fin g → ℂ)
    {v : Fin g → ℂ} (core_arithmetic_eq_lem_15176 : (coreArithmeticDef_20 H v v).re ≤ 0) (t : ℂ) :
    Complex.exp (-(Real.pi * (t * coreArithmeticDef_20 H v z))) • ϑ (z + t • v) = ϑ z := by
  obtain ⟨C, hC⟩ := exp_norm_le_lem_78 h k z v
  have d : Differentiable ℂ fun t : ℂ =>
      Complex.exp (-(Real.pi * (t * coreArithmeticDef_20 H v z))) • ϑ (z + t • v) :=
    Differentiable.fun_smul (by fun_prop) (h.diff.comp (by fun_prop))
  have := d.apply_eq_apply_of_bounded (isBounded_iff_forall_norm_le.2 ⟨|C|, by
    rintro _ ⟨s, rfl⟩
    refine (hC s).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right (abs_nonneg _) (Real.exp_le_one_iff.2 ?_)))
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) core_arithmetic_eq_lem_15176)⟩) t 0
  simpa using this

theorem MatrixLinearNs948.nat_deg_exists_lem_2 {ϑ : (Fin g → ℂ) → I → ℂ} (h : MatrixLinearNs948 Λ H ϑ) (k : AbelianHeightsNs22 Λ) (h₀ : ϑ ≠ 0) : H.PosSemidef ∧
    (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (coreArithmeticDef_20 H l l').im = n) ∧ ∀ v, H *ᵥ v = 0 → ∀ z, ϑ (z + v) = ϑ z := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h₀
  refine ⟨.of_dotProduct_mulVec_nonneg h.core_arithmetic_eq_lem_19180 fun v => Complex.nonneg_iff.2 ⟨?_, ?_⟩,
    fun l hl l' hl' => ?_, fun v core_arithmetic_eq_lem_15176 y => ?_⟩
  · by_contra n
    have n' : (coreArithmeticDef_20 H v v).re < 0 := not_le.1 n
    obtain ⟨C, hC⟩ := exp_norm_le_lem_78 h k z v
    simp only [schemes_curves_eq_lem_876 h k z n'.le] at hC
    have t : Tendsto (fun s : ℝ => C * Real.exp (Real.pi / 2 * (s ^ 2 * (coreArithmeticDef_20 H v v).re))) atTop
        (𝓝 (C * 0)) := (Real.tendsto_exp_atBot.comp (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg
          n').const_mul_atBot (by positivity))).const_mul C
    rw [mul_zero] at t
    exact hz (norm_le_zero_iff.1 (ge_of_tendsto' t fun s => by simpa using hC s))
  · have := congrArg Complex.im (schemes_curves_eq_lem_2654 h.core_arithmetic_eq_lem_19180 v v)
    simp only [Complex.star_def, Complex.conj_im] at this
    change 0 = (coreArithmeticDef_20 H v v).im
    linarith
  · obtain ⟨χ, c1, c2⟩ := h.convex_measure_exists_lem_240 l hl
    obtain ⟨χ', d1, d2⟩ := h.convex_measure_exists_lem_240 l' hl'
    have e := c2 (z + l')
    rw [add_right_comm, d2, d2, c2, smul_smul, smul_smul, schemes_curves_eq_lem_388, schemes_curves_eq_lem_388] at e
    have e' := smul_left_injective ℂ hz e
    have n : χ * χ' ≠ 0 := mul_ne_zero (norm_ne_zero_iff.1 (by simp [c1]))
      (norm_ne_zero_iff.1 (by simp [d1]))
    rw [mul_mul_mul_comm, mul_mul_mul_comm χ, mul_comm χ', ← Complex.exp_add,
      ← Complex.exp_add] at e'
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ n e')
    refine ⟨m, mul_left_cancel₀ Real.pi_ne_zero ?_⟩
    have a1 : (Real.pi : ℂ) * (coreArithmeticDef_20 H l l' - star (coreArithmeticDef_20 H l l')) = m * (2 * Real.pi * Complex.I) := by
      rw [← schemes_curves_eq_lem_2654 h.core_arithmetic_eq_lem_19180]
      linear_combination hm
    have := congrArg Complex.im a1
    simp at this
    linarith
  · simpa [coreArithmeticDef_20, core_arithmetic_eq_lem_15176] using schemes_curves_eq_lem_876 h k y (v := v) (by simp [coreArithmeticDef_20, core_arithmetic_eq_lem_15176]) 1

end SchemesCurvesNs286.T
