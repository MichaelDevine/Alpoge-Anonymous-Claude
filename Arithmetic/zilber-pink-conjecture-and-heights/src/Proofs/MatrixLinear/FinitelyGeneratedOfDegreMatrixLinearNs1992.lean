import Proofs.MatrixLinear.FinitelyGeneratedOfDegreMatrixLinearLe
import Proofs.CoreArithmetic.FinitelyGeneratedOfDegreTendstoNormEventually

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree
open Matrix Complex Filter Topology Metric
open MvPolynomial (eval)
open MatrixLinearNs2372 (ConvexMeasureNs1122 ex)
variable {κ : Type} {N M k k' : ℕ} {D : PolynomialRingsNs280} {f f' : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}

def MatrixLinearNs1992 (F : κ → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Prop :=
  ∀ a v, (∀ i, a * F i p + fderiv ℂ (F i) p v = 0) → a = 0 ∧ v = 0

theorem matrix_linear_eq_zero_of_has_deriv_lem [Fintype κ] {Y : Type} {φ : (Fin N → ℂ) → Y} {u : κ → Y → ℂ} {F : κ → (Fin N → ℂ) → ℂ} {p}
    (h : ∀ i, DifferentiableAt ℂ (F i) p) (e : ∀ i, (fun v => u i (φ v)) =ᶠ[𝓝 0] fun v => F i (p + v)) :
    IsDerivEqZeroPred8 φ u ↔ MatrixLinearNs1992 F p := by
  have := deriv_eq_lem_6 (fun i => (e i).differentiableAt_iff.2 ((differentiableAt_comp_add_left p).2 ((add_zero p).symm ▸ h i))) 1
    fun _ => 1
  simp only [one_mul, pow_one, Nat.cast_one, (e _).fderiv_eq, fderiv_comp_add_left, add_zero,
    show ∀ i, u i (φ 0) = F i (p + 0) from fun i => (e i).eq_of_nhds] at this
  simp only [IsDerivEqZeroPred8, injective_iff_map_eq_zero, funext_iff (g := (0 : κ → ℂ)), this, Pi.zero_apply]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

abbrev deriv_dvd_lem (F : Fin (N + 1) → (Fin N → ℂ) → ℂ) (p : Fin N → ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (F i p) fun q => fderiv ℂ (F i) p (Pi.single q 1)

theorem zmod_iff_lem_66 {F : Fin (N + 1) → (Fin N → ℂ) → ℂ} {p} : (deriv_dvd_lem F p).det ≠ 0 ↔ MatrixLinearNs1992 F p := by
  have : ∀ w i, (deriv_dvd_lem F p *ᵥ w) i = w 0 * F i p + fderiv ℂ (F i) p (Fin.tail w) := fun w i => by
    conv_rhs => rw [pi_eq_sum_univ' (Fin.tail w), map_sum]
    simp [mulVec, dotProduct, Fin.sum_univ_succ, mul_comm, Fin.tail]
  simp only [Ne, ← exists_mulVec_eq_zero_iff, not_exists, not_and, not_imp_not, funext_iff (f := deriv_dvd_lem F p *ᵥ _), this]
  exact ⟨fun H a v e => have := H (Fin.cons a v) e; ⟨congrFun this 0, funext fun i => congrFun this i.succ⟩,
    fun H w e => funext (Fin.cases (H _ _ e).1 (congrFun (H _ _ e).2))⟩

theorem MatrixLinearNs1992.polynomial_rings_eq_lem_18 {F : κ → (Fin N → ℂ) → ℂ} {G p} (h : ∀ i, DifferentiableAt ℂ (F i) p) (g : DifferentiableAt ℂ G p)
    (matrixLinearDef_936 : G p ≠ 0) (n : MatrixLinearNs1992 (fun i v => F i v * G v) p) : MatrixLinearNs1992 F p := fun a v e => by
  obtain ⟨b, rfl⟩ := n (a - fderiv ℂ G p v / G p) v fun i => by
    rw [fderiv_fun_mul (h i) g]
    change _ + (F i p * fderiv ℂ G p v + G p * fderiv ℂ (F i) p v) = 0
    linear_combination G p * e i - F i p * div_mul_cancel₀ (fderiv ℂ G p v) matrixLinearDef_936
  exact ⟨by simpa using b, rfl⟩

theorem tendsto_deriv_eq_of_diff_analytic_lem {F : ℕ → (Fin N → ℂ) → ℂ} {G O p} (o : IsOpen O) (m : p ∈ O) (h : ∀ᶠ k in atTop, AnalyticOnNhd ℂ (F k) O)
    (t : TendstoUniformlyOn F G atTop O) (g : DifferentiableAt ℂ G p) (v) :
    Tendsto (fun k => fderiv ℂ (F k) p v) atTop (𝓝 (fderiv ℂ G p v)) := by
  have := ((t.comp fun s : ℂ => p + s • v).tendstoLocallyUniformlyOn.deriv (h.mono fun k a =>
    a.differentiableOn.comp (by fun_prop) fun _ b => b) (o.preimage (by fun_prop))).tendsto_at (a := 0) (by simpa using m)
  rw [← g.lineDeriv_eq_fderiv]
  exact this.congr' (h.mono fun k a => (a p m).differentiableAt.lineDeriv_eq_fderiv)

theorem core_arithmetic_eq_lem_24950 (γ δ : matrixLinearDef_768 N) (y) : arithmeticAction (γ * δ) y = arithmeticAction γ (arithmeticAction δ y) :=
  (congrArg (· *ᵥ y) (Matrix.map_mul (f := Int.castRingHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem core_arithmetic_eq_lem_248 (y : IsPolynomialRingsEqPred490 N ℝ) : arithmeticAction 1 y = y :=
  (congrArg (· *ᵥ y) (Matrix.map_one _ Int.cast_zero Int.cast_one)).trans (one_mulVec y)
theorem polynomial_rings_mem_lem_578 (lv : F.CanonicalHeights) {γ y} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (hy : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  (((lv D M).1 γ).1 h).1.2.subset ⟨y, hy, rfl⟩

theorem witt_subspace_eq_lem_792 (lv : F.CanonicalHeights) (h : D.ArtinGaloisNs1316 M k f) (e : ∀ y ∈ D.X, f' y = f y) : D.ArtinGaloisNs1316 M k f' :=
  ⟨⟨h.1.1.imp fun _ a => ⟨a.1, fun y m => (e y m).trans (a.2 y m)⟩, h.1.2.imp fun _ a => a.imp fun _ a y m =>
    e y m ▸ a y m⟩, fun γ a y m => by rw [e y m, e _ (polynomial_rings_mem_lem_578 lv a m), h.2 γ a y m]⟩

theorem witt_subspace_eq_lem_688 (s : IsTensorLiouvilleIffPred8) (h : D.ArtinGaloisNs1316 M k f) (h' : D.ArtinGaloisNs1316 M k' f') : D.ArtinGaloisNs1316 M (k + k') (f * f') :=
  ⟨(s D).1.elim fun _ a => (a _).1 (mul_mem ((a _).2 h.1) ((a _).2 h'.1)), fun γ a y m => by
    rw [Pi.mul_apply, Pi.mul_apply, h.2 γ a y m, h'.2 γ a y m, pow_add, mul_mul_mul_comm]⟩

theorem mvpoly_poly_weighted_homog_eq_lem_16 (s : IsTensorLiouvilleIffPred8) (h : D.ArtinGaloisNs1316 M k f) (n : ℕ) : D.ArtinGaloisNs1316 M (n * k) (f ^ n) :=
  ⟨(s D).1.elim fun _ a => (a _).1 (_root_.pow_mem ((a _).2 h.1) n), fun γ a y m => by
    rw [Pi.pow_apply, Pi.pow_apply, h.2 γ a y m, mul_pow, pow_mul']⟩

theorem submodule_le_lem_132 (M0 : 0 < M) {m : ℕ} {z : Fin m → ℂ} (h : ∀ j, 0 ≤ (z j).im) :
    (fun j => ex (z j / (2 * M))) ∈ closedBall (0 : Fin m → ℂ) 1 :=
  mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => by
    have := h j
    rw [ex, norm_exp, Real.exp_le_one_iff, show (2 * M : ℂ) = (2 * M : ℝ) by simp]
    simp [-ofReal_mul, div_ofReal_im]
    positivity)

theorem core_arithmetic_prop_lem_12 (M0 : 0 < M) {m : ℕ} {η : ℝ} (h : 0 < η) :
    closedBall (0 : Fin m → ℂ) 1 ⊆ Metric.ball 0 (Real.exp (Real.pi * η / M)) :=
  closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))

theorem matrix_linear_eq_lem_8178 (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (M0 : 0 < M) (h : D.ArtinGaloisNs1316 M k f) (h' : MatrixLinearNs2538 D k' f') : MatrixLinearNs2538 D (k + k') (f * f') := fun a x m j y t => by
  obtain ⟨η, val_fld_3528, O, -, o, -, H⟩ := coreArithmeticDef_1672 D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 m)
  obtain ⟨Θ, a1, a2, -⟩ := H k f h
  replace o := o ⟨x, rfl, rfl⟩
  obtain ⟨C, hC⟩ := ((isCompact_closedBall _ 1).prod isCompact_singleton).exists_bound_of_continuousOn
    (a1.continuousOn.mono (Set.prod_mono (core_arithmetic_prop_lem_12 M0 val_fld_3528) (Set.singleton_subset_iff.2 o)))
  refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun s s0 => ?_) (by
    simpa using (h' a x m j y t).norm.const_mul C)
  have z : ∀ i, 0 ≤ ((Pi.single j (I * s) : _ → ℂ) i).im := fun i => by
    rw [Pi.single_apply]; split_ifs <;> simp [s0]
  rw [Pi.mul_apply, pow_add, mul_div_mul_comm, ← a2 x m o _ _ (fun i => (neg_lt_zero.2 val_fld_3528).trans_le (z i)) (t s s0),
    norm_mul, ← norm_pow, ← norm_div, mul_div_assoc, norm_mul, norm_div (_ ^ k)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) (div_self_le_one _)).trans
    (hC _ ⟨submodule_le_lem_132 M0 z, rfl⟩)) (norm_nonneg _)

theorem matrix_linear_mem_lem_2534 : matrixLinearDef_666 (⊤ : MatrixLinearNs1520 N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)

theorem submodule_eq_lem_112 : core_arithmetic_le_lem (⊤ : MatrixLinearNs1520 N) = ⊤ := eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸ sum_mem fun i _ =>
  Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]⟩)

theorem matrix_linear_prop_lem_2132 : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534.ge trivial⟩

theorem core_arithmetic_eq_lem_6354 : D.pm D.y₀ * D.pm D.y₀ = D.pm D.y₀ := by
  have h : D.artinGaloisDef_152 D.y₀ ^ 3 = -D.artinGaloisDef_152 D.y₀ := by
    rw [show D.artinGaloisDef_152 D.y₀ = ofRealHom.mapMatrix (ad D.L ℝ D.y₀) from Matrix.ext fun _ _ => by
      simp [PolynomialRingsNs280.artinGaloisDef_152, ad, mvpoly_poly_eq_lem_10, Matrix.sum_apply], ← map_pow, D.mem.1, map_neg]
  rw [PolynomialRingsNs280.pm, smul_mul_smul_comm, mul_sub, sub_mul, sub_mul, smul_mul_smul_comm, I_mul_I, smul_mul_assoc, mul_smul_comm,
    (pow_succ _ 2).symm.trans h, (pow_succ' _ 2).symm.trans h, ← pow_add, show 2 + 2 = 3 + 1 from rfl, pow_succ _ 3, h,
    neg_mul, ← sq (D.artinGaloisDef_152 D.y₀)]
  module

theorem polynomial_rings_eq_lem_2998 (ch : PureShimura.N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) : D.finrankDef_12 ⊤ D.y₀ = c.N := by
  obtain ⟨a, -, -, b⟩ := ((ch D).1 _ matrix_linear_prop_lem_2132.1).2 _ matrix_linear_prop_lem_2132.1
  rw [← (core_arithmetic_le_lem_6338 D _ _ matrix_linear_prop_lem_2132).2.2.2.2.2.2.1, ← Module.finrank_fin_fun ℂ (n := c.N),
    ← LinearMap.finrank_range_of_inj (f := c.B.mulVecLin) c.op.2.2.2.1]
  refine congrArg (fun U : Submodule ℂ _ => Module.finrank ℂ U) (le_antisymm (fun ξ h => ?_) ?_)
  · replace h : D.pm D.y₀ *ᵥ ξ = ξ := h.2.elim fun _ e => e ▸ (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ _) core_arithmetic_eq_lem_6354)
    obtain ⟨t, ⟨y, m, e⟩, t0⟩ := (((tendsto_nhdsWithin_iff (f := fun t : ℂ => D.co D.y₀ D.y₀ + t • ξ)).2
      ⟨(Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)), .of_forall fun t => by
        rw [Set.mem_ofPred_eq, mulVec_add, mulVec_smul, a, h]⟩).eventually (b _ self_mem_nhdsWithin) |>.and
          self_mem_nhdsWithin).exists
    exact (Submodule.smul_mem_iff _ t0).1 (((LinearMap.range c.B.mulVecLin).add_mem_iff_right
      ⟨_, (c.bij.2 _ matrix_linear_prop_lem_2132.1).2.2⟩).1 ⟨_, (c.bij.2 y m).2.2.trans e⟩)
  · rintro _ ⟨v, rfl⟩
    have h : D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := by rw [mulVec_mulVec, c.op.2.2.2.2]
    exact ⟨submodule_eq_lem_112.ge trivial, _, h⟩

theorem IsAbsExistsPred204 (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (s : IsTensorLiouvilleIffPred8) (mvpolyPolyIdealDef_138 : IsTendstoNormEventuallyPred) (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) {x} (m : x ∈ D.X) :
    ∀ᶠ k in atTop, ∃ E : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (∀ i, D.ArtinGaloisNs1316 M k (E i) ∧ AbelianHeightsNs314 D k (E i)) ∧
      MatrixLinearNs1992 (fun i v => E i (c.pt v)) (c.cd x) := by
  obtain ⟨𝓗, h1, -, h2, h3⟩ := mvpolyPolyDef_182 D c
  obtain ⟨g, O, o, -, H⟩ := mvpolyPolyIdealDef_138 D M M0 LinearRecurrenceNs110 x m
  obtain ⟨x1, core_arithmetic_le_lem_5742, -⟩ := c.bij.2 x m
  let G : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ := Fin.cons 1 fun p v => v p
  choose E e1 e2 _ using fun i => H _ ((h1 (G i)).1 (i.cases (one_mem _) h2))
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := _root_.mem_nhds_iff.1 (inter_mem (c.op.1.mem_nhds x1) (tendsto_nhdsWithin_iff.2
    ⟨(c.matrix_linear_eq_lem_6810.1 _ x1).continuousAt, mem_of_superset (c.op.1.mem_nhds x1) fun v a => (c.bij.1 v a).1⟩ (core_arithmetic_le_lem_5742.symm ▸ o)))
  have j := (h3 _).1 ((s D).2.1 g).1
  have t : ∀ i, TendstoUniformlyOn (fun k v => E i k (c.pt v) * D.detDef_26 g (c.pt v) ^ k) (G i) atTop U := fun i =>
    (((e2 i).comp c.pt).mono fun v a => (u1 a).2).congr_right fun v a => congrArg (G i) (c.bij.1 v (u1 a).1).2
  have : Tendsto (fun k => deriv_dvd_lem (fun i v => E i k (c.pt v) * D.detDef_26 g (c.pt v) ^ k) (c.cd x)) atTop (𝓝 (deriv_dvd_lem G (c.cd x))) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 (Fin.cases ((t i).tendsto_at wittMvpolyPolyDef_84) fun q => tendsto_deriv_eq_of_diff_analytic_lem core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 ((e1 i).mono
      fun k a => (((h3 _).1 a.1.1.1).mul (j.pow k)).mono fun v a => (u1 a).1) (t i)
        (i.cases (differentiableAt_const _) fun p => differentiableAt_apply p _) _)
  filter_upwards [eventually_all.2 e1, ((continuous_id.matrix_det.tendsto _).comp this).eventually_ne (zmod_iff_lem_66.2
    fun a v e => by
      obtain rfl : a = 0 := by simpa [G] using e 0
      exact ⟨rfl, funext fun p => by simpa [G, (hasFDerivAt_apply p _).fderiv] using e p.succ⟩),
    ((t 0).tendsto_at wittMvpolyPolyDef_84).eventually_ne one_ne_zero] with k a b n
  exact ⟨fun i => E i k, a, .polynomial_rings_eq_lem_18 (fun i => ((h3 _).1 (a i).1.1.1 _ x1).differentiableAt)
    ((j _ x1).pow k).differentiableAt (right_ne_zero_of_mul n) (zmod_iff_lem_66.1 b)⟩

theorem sumDef_10 {P : ℕ → Prop} (h : ∀ᶠ k in atTop, P k) (linear_recurrence_eq_lem_476 : 0 < k) : ∀ᶠ j in atTop, P (k * j) :=
  (tendsto_id.const_mul_atTop' linear_recurrence_eq_lem_476).eventually h

theorem core_arithmetic_eq_lem_4136 (ch : PureShimura.N.PolynomialRingsMapsNs) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (s : IsTensorLiouvilleIffPred8) (mvpolyPolyIdealDef_138 : IsTendstoNormEventuallyPred) (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsMvpolyPolyCardExistsPred10 : IsArtinGaloisEqPred1510) (a0 : IsComplexAnalyticIffPred6)
    (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) : ∃ (k : ℕ) (A : ArtinGaloisNs142 D.X c.N), 0 < k ∧
      (∀ x : D.X, ∀ᶠ v in 𝓝 0, (A.φ x v).1 = c.pt (c.cd x + v)) ∧
      ∀ j φ, (φ ∈ A.R j ↔ ∃ f, D.ArtinGaloisNs1316 M (k * j) f ∧ φ = fun x => f x.1) ∧ (φ ∈ A.J j → ∃ f,
        (∀ γ, IsMatrixLinearEqPred634 D.L D.y₀ γ → MatrixLinearNs2538 D (k * j) (idealIdealDef D γ (k * j) f)) ∧ φ = fun x => f x.1) := by
  classical
  have := a0 D M ⊤ _ M0 LinearRecurrenceNs110 matrix_linear_prop_lem_2132
  have ir := (core_arithmetic_le_lem_6338 D _ _ matrix_linear_prop_lem_2132).2.2.2.2.2.2.2.1
  rw [show D.submoduleAbsDef ⊤ D.y₀ = D.X from Set.ext fun y => and_iff_left (matrix_linear_mem_lem_2534.ge trivial)] at this ir
  rw [polynomial_rings_eq_lem_2998 ch core_arithmetic_le_lem_6338 c] at this
  obtain ⟨k, A, linear_recurrence_eq_lem_476, H⟩ := this
  obtain ⟨φ, ev⟩ : ∃ φ : D.X → (Fin c.N → ℂ) → D.X, ∀ x, ∀ᶠ v in 𝓝 0, (φ x v).1 = c.pt (c.cd x + v) :=
    ⟨fun x v => if h : c.cd x + v ∈ c.Ω then ⟨_, (c.bij.1 _ h).1⟩ else x, fun x => (((continuous_const_add _).tendsto' 0 _
      (add_zero _)).eventually (c.op.1.mem_nhds (c.bij.2 x x.2).1)).mono fun v h => congrArg Subtype.val (dif_pos h)⟩
  have matrix_linear_eq_lem_6810 : ∀ {w f} (x : D.X), D.ArtinGaloisNs1316 M w f → AnalyticAt ℂ (fun v => f (c.pt v)) (c.cd x) := fun x h =>
    ((mvpolyPolyDef_182 D c).choose_spec.2.2.2 _).1 h.1.1 _ (c.bij.2 x x.2).1
  have im : ∀ {w} {f : Fin (c.N + 1) → IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (x : D.X), (∀ i, D.ArtinGaloisNs1316 M w (f i)) →
      (IsDerivEqZeroPred8 (φ x) (fun i y => f i y.1) ↔ MatrixLinearNs1992 (fun i v => f i (c.pt v)) (c.cd x)) := fun x h =>
    matrix_linear_eq_zero_of_has_deriv_lem (fun i => (matrix_linear_eq_lem_6810 x (h i)).differentiableAt) fun i => (ev x).mono fun _ => congrArg _
  refine ⟨k, ⟨A, φ, ⟨⟨_, matrix_linear_prop_lem_2132.1⟩⟩, fun i j => ⟨fun u h => (H j u).1.2 (((H j u).2.1 h).imp fun _ a => ⟨a.1, a.2.2⟩),
    fun u h => ?_⟩, fun x => ⟨Subtype.ext ((ev x).self_of_nhds.trans (by rw [add_zero, (c.bij.2 x x.2).2.1])),
      fun j u h => ?_⟩, fun x => ?_, fun j u h => ?_⟩, linear_recurrence_eq_lem_476, ev, fun j u => ⟨(H j u).1, fun h =>
        ((H j u).2.1 h).imp fun _ a => a.2⟩⟩
  · obtain ⟨f, a, rfl⟩ := (H i u).1.1 h
    refine ⟨fun u h => ?_, fun u h => ?_⟩
    · obtain ⟨g, b, rfl⟩ := (H j u).1.1 h
      exact ⟨(H _ _).1.2 ⟨_, mul_add k i j ▸ witt_subspace_eq_lem_688 s a b, rfl⟩, fun e => (ir f g a.1.1 b.1.1 fun y m =>
        congrFun e ⟨y, m⟩).imp (fun z => funext fun x => z x.1 x.2) fun z => funext fun x => z x.1 x.2⟩
    · obtain ⟨g, b, d, rfl⟩ := (H j u).2.1 h
      refine (H _ _).2.2 ⟨_, mul_add k i j ▸ witt_subspace_eq_lem_688 s a b, fun γ t => ?_, rfl⟩
      rw [mul_add, show idealIdealDef D γ (k * i + k * j) (f * g) = idealIdealDef D γ (k * i) f * idealIdealDef D γ (k * j) g from funext fun y => by
        rw [Pi.mul_apply, idealIdealDef, idealIdealDef, idealIdealDef, pow_add, Pi.mul_apply, mul_div_mul_comm]]
      exact matrix_linear_eq_lem_8178 coreArithmeticDef_1672 M0 (((s D).2.2 γ _ f t).2.1 M a) (d γ t)
  · obtain ⟨f, a, rfl⟩ := (H j u).1.1 h
    exact ((matrix_linear_eq_lem_6810 x a).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)).congr
      ((ev x).mono fun _ e => congrArg f e.symm)
  · obtain ⟨j, ⟨E, a, n⟩, ideal_zmod_eventually_lem⟩ := ((sumDef_10 (IsAbsExistsPred204 mvpolyPolyDef_182 s mvpolyPolyIdealDef_138 c M0 LinearRecurrenceNs110 x.2) linear_recurrence_eq_lem_476).and (eventually_gt_atTop 0)).exists
    obtain ⟨i, b⟩ : ∃ i, E i x ≠ 0 := by
      by_contra! z
      exact one_ne_zero (n 1 0 fun i => by simp [(c.bij.2 x x.2).2.1, z]).1
    exact ⟨⟨j, _, (H j _).2.2 ⟨E i, (a i).1, fun γ t => IsMvpolyPolyCardExistsPred10 D _ _ (mul_pos linear_recurrence_eq_lem_476 ideal_zmod_eventually_lem) (((s D).2.2 γ _ _ t).2.2 (a i).2), rfl⟩,
      b⟩, j, _, ideal_zmod_eventually_lem, fun i => (H j _).1.2 ⟨E i, (a i).1, rfl⟩, (im x fun i => (a i).1).2 n⟩
  · choose f a b using fun i => (H j _).1.1 (h i)
    obtain rfl := funext b
    refine ⟨_, _, (H _ _).1.2 ⟨_, mvpoly_poly_weighted_homog_eq_lem_16 s (wo D c M _ f a) k, rfl⟩, fun x => ?_⟩
    rw [im x a, ← zmod_iff_lem_66, Pi.pow_apply, pow_ne_zero_iff linear_recurrence_eq_lem_476.ne']
    simp only [deriv_dvd_lem, (c.bij.2 x x.2).2.1]

def IsMvpolyPolyLinIndepIffPred2 : Prop := ∀ (D : PolynomialRingsNs280) (M m : ℕ), 0 < M → 3 ∣ M → 0 < m → ∃ (r : ℕ) (θ : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ), ∃ 𝒯,
  ((∀ T ∈ 𝒯, T.card = 1) ∧ (LinearIndependent ℂ fun i (y : D.X) => θ y i) ∧ ∃ w, m ∣ w ∧ 0 < w ∧ ∀ j f, D.ArtinGaloisNs1316 M (w * j) f ↔
    ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧ ∀ y ∈ D.X, f y = eval (θ y) P) ∧ D.Base M θ 𝒯

theorem matrix_linear_prop_lem_2238 (ch : PureShimura.N.PolynomialRingsMapsNs) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (wo : ComplexAnalyticNs6.IsMatrixDetDerivEqPred) (s : IsTensorLiouvilleIffPred8) (mvpolyPolyIdealDef_138 : IsTendstoNormEventuallyPred)
    (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsMvpolyPolyCardExistsPred10 : IsArtinGaloisEqPred1510) (a0 : IsComplexAnalyticIffPred6) (IsNormLePred22 : IsCoreArithmeticExistsPred302) (fg : IsMvpolyPolyLinIndepIffPred) : IsMvpolyPolyLinIndepIffPred2 := fun D M μ M0 LinearRecurrenceNs110 core_arithmetic_ne_zero_lem_264 => by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨k, A, linear_recurrence_eq_lem_476, ev, H⟩ := core_arithmetic_eq_lem_4136 ch core_arithmetic_le_lem_6338 mvpolyPolyDef_182 wo s mvpolyPolyIdealDef_138 coreArithmeticDef_1672 IsMvpolyPolyCardExistsPred10 a0 c M0 LinearRecurrenceNs110
  obtain ⟨e, r, θ, 𝒯, matrixLinearDef_936, e0, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := fg _ _ A μ core_arithmetic_ne_zero_lem_264
  choose u u1 core_arithmetic_eq_lem_20322 using fun i => (H _ _).1.1 ((g1 1 fun x => θ x i).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ i, fun x =>
    (MvPolynomial.eval_X i).symm⟩)
  obtain rfl : θ = fun x i => u i x.1 := funext₂ fun x i => congrFun (core_arithmetic_eq_lem_20322 i) x
  rw [mul_one] at u1
  have polynomial_rings_lt_lem_158 := mul_pos linear_recurrence_eq_lem_476 e0
  have matrixLinearDef_580 : ∀ j f, D.ArtinGaloisNs1316 M (k * e * j) f ↔ ∃ P : MvPolynomial (Fin r) ℂ, P.IsHomogeneous j ∧
      ∀ y ∈ D.X, f y = eval (fun i => u i y) P := fun j f => by
    rw [mul_assoc]
    exact ⟨fun h => ((g1 j _).1 ((H _ _).1.2 ⟨f, h, rfl⟩)).imp fun _ a => ⟨a.1, fun y m => a.2 ⟨y, m⟩⟩, fun ⟨P, a, b⟩ =>
      ((H _ _).1.1 ((g1 j fun x => f x.1).2 ⟨P, a, fun x => b x.1 x.2⟩)).elim fun _ h => witt_subspace_eq_lem_792 lv h.1 fun y m =>
        congrFun h.2 ⟨y, m⟩⟩
  have par : ∀ {v : Fin r → ℂ} {t}, ∀ y ∈ D.X, (∀ i, v i * t = u i y) → t ≠ 0 ∧ (fun i => u i y) = t • v := fun y m h =>
    ⟨fun z => g2.ne ⟨y, m⟩ trivial (funext fun i => (h i).symm.trans (mul_eq_zero_of_right _ z)),
      funext fun i => (h i).symm.trans (mul_comm _ _)⟩
  have hs : ∀ {P : MvPolynomial (Fin r) ℂ} {j} (t : ℂ) v, P.IsHomogeneous j → eval (t • v) P = eval v P * t ^ j :=
    fun {P _} t v h => (congrArg (eval · P) (funext fun i => mul_comm _ _)).trans (artin_galois_eq_of_mvpoly_poly_lem v t h)
  have coreArithmeticDef_1180 : ∀ a : D.MatrixLinearNs1498, ∃ Θ, a.Ext M (fun y i => u i y) 𝒯 Θ ∧ ∀ x ∈ a.K, ∀ z, (∀ j, 0 ≤ (z j).im) → ∃ y,
      D.SchemesCurvesNs116 (a.sumDef_266 z) x y ∧ ∀ i, Θ (fun j => ex (z j / (2 * M)), D.co D.y₀ x) i * D.detDef_26 (D.e2 (a.sumDef_266 z)) x ^ (k * e) = u i y :=
    fun a => by
      obtain ⟨η, val_fld_3528, O, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, T⟩ := coreArithmeticDef_1672 D M a _ M0 a.matrix_linear_exists_lem_198.1 a.matrix_linear_exists_lem_198.2
      choose Θ t1 t2 matrix_linear_le_lem_2088 using fun i => T _ _ (u1 i)
      have artin_galois_le_lem_2234 := Set.prod_mono (core_arithmetic_prop_lem_12 (m := a.m) M0 val_fld_3528) polynomial_rings_le_lem_1078
      refine ⟨fun p i => Θ i p, ⟨fun p m => analyticAt_pi_iff.2 fun i => t1 i p (artin_galois_le_lem_2234 m), fun p m T t z => ?_, η, val_fld_3528,
        fun x m => ((((ch D).1 _ matrix_linear_prop_lem_2132.1).1 x (a.matrix_linear_exists_lem_198.2 m)).eventually (matrix_linear_le_lem_2040.mem_nhds (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩)) |>.and
          self_mem_nhdsWithin).mono fun x b z y p q => ⟨_, par y q.1 fun i => t2 i x b.2 b.1 z y p q⟩⟩, fun x m z p =>
        have p := fun j => (neg_lt_zero.2 val_fld_3528).trans_le (p j)
        (core_arithmetic_le_lem_1400 x (a.matrix_linear_exists_lem_198.2 m) (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩) z p).imp fun y q => ⟨q, fun i => t2 i x (a.matrix_linear_exists_lem_198.2 m) (polynomial_rings_le_lem_1078 ⟨x, m, rfl⟩) z y p q⟩⟩
      obtain ⟨i, rfl, b⟩ := coreArithmeticDef_2204 T t
      obtain ⟨f, f1, f2⟩ := (H _ _).2 b
      refine (Finset.prod_singleton _ _).trans (matrix_linear_le_lem_2088 i (fun a x m j y t => (f1 1 (((lv D M).1 1).1 (one_mem _)).1 a x m j y
        t).congr' ((eventually_ge_atTop 0).mono fun l convexMeasureDef_642 => congrArg (· / _) ?_)) p (artin_galois_le_lem_2234 m) z)
      obtain ⟨i', n⟩ := Function.ne_iff.1 (g2.ne ⟨_, (t l convexMeasureDef_642).1⟩ trivial)
      have := (u1 i').2 1 (one_mem _) _ (t l convexMeasureDef_642).1
      rw [core_arithmetic_eq_lem_248, eq_comm, mul_eq_right₀ n] at this
      rw [idealIdealDef, core_arithmetic_eq_lem_248, show D.detDef_26 (IsAbsPropPred2 D 1) _ ^ _ = 1 from this, div_one]
      exact (congrFun f2 ⟨_, (t l convexMeasureDef_642).1⟩).symm
  refine ⟨r, fun y i => u i y, 𝒯, ⟨fun T t => (coreArithmeticDef_2204 T t).elim fun _ a => a.1 ▸ rfl, matrixLinearDef_936.2, _, matrixLinearDef_936.1.mul_left k, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩,
    fun i => (u1 i).1, ⟨_, polynomial_rings_lt_lem_158, matrixLinearDef_580⟩, ⟨fun y m => g2.ne ⟨y, m⟩ trivial, fun y m =>
    g2.polynomial_rings_prop_of_mvpoly_poly_lem_412 ⟨y, m⟩ trivial, fun z a b h => (g2.image z a b fun j P p q => h j P p fun y m => q ⟨y, m⟩ trivial).elim
      fun x a => ⟨x.1, x.2, a.2⟩⟩, fun y m y' m' => ⟨fun ⟨t, t0, p⟩ => by_contra fun n => ?_, ?_⟩, fun y ⟨a, b, _⟩ t h i => ?_,
    fun a => (coreArithmeticDef_1180 a).imp fun _ h => h.1, (IsNormLePred22 D M M0 LinearRecurrenceNs110).imp fun 𝒞 h => ⟨h.1, h.2.1, fun a m => (coreArithmeticDef_1180 a).imp fun Θ b =>
      ⟨b.1, ?_⟩⟩⟩
  · obtain ⟨𝓜, o⟩ := (s D).1
    have key : ∀ y ∈ D.X, ∀ y' ∈ D.X, (∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ y' ≠ y) → ∃ E : ℕ → IsPolynomialRingsEqPred490 D.n ℝ → ℂ,
        (∀ᶠ k in atTop, D.ArtinGaloisNs1316 M k (E k)) ∧ Tendsto (fun k => ‖E k y‖ * matrixMatrixDef_4 D y ^ k) atTop (𝓝 1) ∧
          Tendsto (fun k => ‖E k y'‖ ^ 2 * (matrixMatrixDef_4 D y' * matrixMatrixDef_4 D y) ^ k) atTop (𝓝 0) := fun y m y' m' n => by
      obtain ⟨g, O, a, b, T⟩ := mvpolyPolyIdealDef_138 D M M0 LinearRecurrenceNs110 y m
      obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := T 1 ((o 1).1 (one_mem _))
      exact ⟨E, e1.mono fun _ h => h.1, by simpa [b] using (e2.tendsto_at (mem_of_mem_nhdsWithin m a)).norm, matrix_linear_eq_lem_9940 y' m' n⟩
    obtain ⟨E, e1, e2, matrix_linear_eq_lem_9940⟩ := key y m y' m' fun γ a b => n ⟨γ⁻¹, inv_mem a, by rw [← b, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]⟩
    obtain ⟨E', d1, d2, d3⟩ := key y' m' y m fun γ a b => n ⟨γ, a, b.symm⟩
    obtain ⟨j, ⟨a, b⟩, l⟩ := (sumDef_10 ((e1.and d1).and ((matrix_linear_eq_lem_9940.mul d3).eventually_lt ((e2.mul d2).pow 2) (by simp))) polynomial_rings_lt_lem_158).exists
    obtain ⟨P, a1, a2⟩ := (matrixLinearDef_580 j _).1 a
    obtain ⟨Q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrixLinearDef_580 j _).1 b
    rw [a2 y m, a2 y' m', polynomial_rings_eq_lem_4406 y m, polynomial_rings_eq_lem_4406 y' m', show (fun i => u i y') = _ from p, hs _ _ a1, hs _ _ mvpoly_poly_eq_lem_1986, norm_mul,
      norm_mul] at l
    exact l.ne (by ring)
  · rintro ⟨γ, a, rfl⟩
    exact ⟨_, par _ m' fun i => (mul_comm _ _).trans ((u1 i).2 γ a y m).symm⟩
  · obtain ⟨l, hl⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
    have n : ∀ᶠ t in 𝓝 0, y t ∈ D.X := mem_of_superset (ball_mem_nhds 0 one_pos) b
    have m := n.self_of_nhds
    obtain ⟨v, d⟩ : ∃ v, HasDerivAt (fun t => c.cd (y t)) v 0 := ⟨_, ((l.toContinuousLinearMap.differentiableAt.comp 0
      (differentiableAt_pi.2 fun i => (a i).differentiableAt (ball_mem_nhds 0 one_pos))).congr_of_eventuallyEq (n.mono
        fun t m => (LinearMap.congr_fun hl _).symm.trans (congrArg l (c.bij.2 _ m).2.2))).hasDerivAt⟩
    have matrix_linear_eq_lem_6810 := fun i => (((mvpolyPolyDef_182 D c).choose_spec.2.2.2 _).1 (u1 i).1.1 _ (c.bij.2 _ m).1).differentiableAt
    obtain rfl := ((matrix_linear_eq_zero_of_has_deriv_lem matrix_linear_eq_lem_6810 fun i => (ev ⟨_, m⟩).mono fun _ => congrArg (u i)).1 (artin_galois_eq_lem_10278 ⟨_, m⟩) (-t) v fun i => by
      have := HasFDerivAt.comp_hasDerivAt (f := fun t => c.cd (y t)) 0 (matrix_linear_eq_lem_6810 i).hasFDerivAt d
      rw [← (this.congr_of_eventuallyEq (f₁ := fun t => u i (y t)) (n.mono fun t m =>
        congrArg (u i) (c.bij.2 _ m).2.1.symm)).deriv, h i, neg_mul]
      exact neg_add_eq_zero.2 (congrArg (t * u i ·) (c.bij.2 _ m).2.1)).2
    exact (hasDerivAt_pi.1 ((c.B.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 d).congr_of_eventuallyEq
      (f₁ := fun t => D.co D.y₀ (y t)) (n.mono fun t m => (c.bij.2 _ m).2.2.symm)) i).deriv.trans (by simp)
  · rintro ⟨q, _⟩ ⟨witt_subspace_eq_lem_336, x, x1, rfl⟩ z
    obtain ⟨j, f, ideal_zmod_eventually_lem, f1, ε, ε0, lo⟩ := h.2.2 a m
    obtain ⟨P, p1, p2⟩ := (matrixLinearDef_580 j _).1 (mvpoly_poly_weighted_homog_eq_lem_16 s f1 _)
    have := ContinuousWithinAt.closure_le (s := Set.univ.pi fun _ => closedBall 0 1 ∩ {0}ᶜ) (x := q)
      (f := fun _ => ε ^ (k * e)) (g := fun q => ‖eval (Θ (q, D.co D.y₀ x)) P‖) (mem_closure_pi.2 fun i _ => by
        obtain o | o := eq_or_ne (q i) 0
        · exact closure_mono (Set.inter_subset_inter_left _ ball_subset_closedBall) (isOpen_ball.inter_closure
            ⟨o ▸ mem_ball_self one_pos, dense_compl_singleton 0 _⟩)
        · exact subset_closure ⟨mem_closedBall_zero_iff.2 ((norm_le_pi_norm q i).trans (mem_closedBall_zero_iff.1 witt_subspace_eq_lem_336)), o⟩)
      continuousWithinAt_const ((MvPolynomial.continuous_eval P).continuousAt.comp (f := fun q => Θ (q, _)) ((b.1.1 _ ⟨witt_subspace_eq_lem_336, x, x1,
        rfl⟩).continuousAt.comp (f := fun q => (q, D.co D.y₀ x)) (by fun_prop))).norm.continuousWithinAt fun q o => by
      have z : ∀ i, 0 ≤ (-I * (M / Real.pi : ℝ) * log (q i)).im := fun i => by
        simp only [neg_mul, mul_assoc, neg_im, I_mul_im, re_ofReal_mul, log_re, neg_nonneg]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (Real.log_nonpos (norm_nonneg _)
          (mem_closedBall_zero_iff.1 (o i trivial).1))
      obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := b.2 x x1 _ z
      rw [show (fun i => ex (-I * (M / Real.pi : ℝ) * log (q i) / (2 * M))) = q from funext fun i => by
        have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
        have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
        refine (congrArg exp ?_).trans (exp_log (o i trivial).2)
        push_cast
        field_simp
        rw [I_sq]
        ring] at y2
      obtain ⟨t0, t1⟩ := par y core_arithmetic_le_lem_1694.1 y2
      have := pow_le_pow_left₀ (by positivity) (lo x x1 _ y z core_arithmetic_le_lem_1694) (k * e)
      rw [← norm_pow (f y), show f y ^ _ = _ from p2 y core_arithmetic_le_lem_1694.1, t1, hs _ _ p1, mul_pow, pow_right_comm, norm_mul, norm_pow,
        ← norm_pow _ (k * e)] at this
      exact le_of_mul_le_mul_right this (pow_pos (norm_pos_iff.2 t0) j)
    rw [z, ← zero_smul ℂ (0 : Fin r → ℂ), hs _ _ p1, zero_pow ideal_zmod_eventually_lem.ne', mul_zero, norm_zero] at this
    exact this.not_gt (pow_pos ε0 _)

theorem ArtinGaloisStruct12 (h : IsMvpolyPolyLinIndepIffPred2) : IsConvexMeasureEqPred2 := fun D M M0 LinearRecurrenceNs110 => Exists₃.imp (fun _ _ _ => And.right) (h D M 1 M0 LinearRecurrenceNs110 one_pos)

end PureShimura.CombinatoricsGraphNs1064.FinitelyGeneratedOfDegree
