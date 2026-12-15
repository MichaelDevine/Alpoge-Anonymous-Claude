import Proofs.LinearRecurrence.PolynomialRingsNs606CoreArithmeticNs2466
import Proofs.PolynomialRings.PolynomialRingsNs1828MatrixLinear1292
import Proofs.MatrixLinear.MatrixLinearNs2232MatrixSumProd
import Proofs.MatrixLinear.MatrixLinearNs1796MvpolyPolyTot
import Proofs.CombinatoricsGraph.PolynomialRingsNs1000NormAbsLt

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
open Matrix Filter Topology Metric Asymptotics PureShimura.L
open NormedSpace (exp)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred CoreArithmeticNs1730)
open PureShimura.W (IsPolynomialRingsNeZeroPred)
variable {n M : ℕ} {D : PolynomialRingsNs280} {𝒲 : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {x y Y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem ncard_abs_eventually_lem {G : Type} [Monoid G] [TopologicalSpace G] [ContinuousMul G] [FirstCountableTopology G] [T2Space G] {K : Set G}
    (c : IsCompact K) {k k' : G} (e : k * k' = 1) (h : ∀ m, k ^ m ∈ K ∧ k' ^ m ∈ K) :
    ∃ ν : ℕ → ℕ, (∀ i, 0 < ν i) ∧ Tendsto (fun i => k ^ ν i) atTop (𝓝 1) := by
  obtain ⟨a, -, φ, m, t⟩ := (c.prod c).tendsto_subseq (x := fun m => (k ^ m, k' ^ m)) h
  have o : a.1 * a.2 = 1 := tendsto_nhds_unique (t.fst_nhds.mul t.snd_nhds)
    (tendsto_const_nhds.congr fun i => (pow_mul_pow_eq_one _ e).symm)
  refine ⟨fun i => φ (i + 1) - φ i, fun i => Nat.sub_pos_of_lt (m i.lt_succ_self), ?_⟩
  rw [← o]
  refine ((t.fst_nhds.comp (tendsto_add_atTop_nat 1)).mul t.snd_nhds).congr fun i => ?_
  change k ^ φ (i + 1) * k' ^ φ i = _
  rw [← pow_sub_mul_pow k (m i.lt_succ_self).le, mul_assoc, pow_mul_pow_eq_one _ e, mul_one]
theorem has_deriv_eq_lem_16 {𝔸 E : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (Φ : 𝔸 →ₗ[ℝ] E) (δ : 𝔸) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => Φ (exp (t • δ))) t ∧
      HasDerivAt (fun t : ℝ => Φ (exp (t • δ))) (Φ (δ * exp (t • δ))) t :=
  ⟨(Φ.toContinuousLinearMap.analyticAt _).comp (AnalyticAt.comp (g := exp) (f := fun t : ℝ => t • δ)
    (NormedSpace.exp_analytic _) (analyticAt_id.smul analyticAt_const)),
    Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' δ t)⟩
open scoped Matrix.Norms.Operator in
theorem cont_has_deriv_mem_of_compact_lem (A : CoreArithmeticNs1920 n ℝ) (y : IsPolynomialRingsEqPred490 n ℝ) (t : ℝ) : AnalyticAt ℝ (fun t : ℝ => exp (t • A) *ᵥ y) t ∧
    HasDerivAt (fun t : ℝ => exp (t • A) *ᵥ y) ((A * exp (t • A)) *ᵥ y) t := has_deriv_eq_lem_16 (toLin'.toLinearMap.flip y) A t
theorem artin_galois_eq_of_mvpoly_poly_lem_104 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → ℂ} {y v : E} (h : DifferentiableAt ℝ F y)
    {c : ℕ → ℝ} {d : ℕ → E} (d0 : Tendsto d atTop (𝓝 0)) (z : ∀ k, F (y + d k) = F y)
    (t : Tendsto (fun k => c k • d k) atTop (𝓝 v)) : fderiv ℝ F y v = 0 := by
  have := (isLittleO_one_iff ℝ).1 (((isBigO_refl c atTop).smul_isLittleO ((hasFDerivAt_iff_isLittleO_nhds_zero.1
    h.hasFDerivAt).comp_tendsto d0)).trans_isBigO (t.isBigO_one ℝ))
  exact neg_eq_zero.1 (tendsto_nhds_unique (((fderiv ℝ F y).continuous.tendsto v).comp t).neg (this.congr fun k => by simp [z]))
theorem artin_galois_le_lem_384 (h : IsPolynomialRingsNeZeroPred D) {V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) :
    V = ⊤ ∨ ∀ a, matrix_linear_prop_of_prime_lem_26 a ∈ V → a = 0 :=
  (h.2 ((V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft (Fin D.n))) fun x a (m : matrix_linear_prop_of_prime_lem_26 a ∈ V) =>
    show matrix_linear_prop_of_prime_lem_26 _ ∈ V by rw [← matrix_linear_eq_lem_6016]; exact i _ _ m).symm.imp (fun e => top_unique fun v _ => (submodule_iff_lem_198 (U := ⊤)).2
      (fun a m => e.ge m) matrix_linear_mem_lem_2534) fun e a m => e.le m
theorem core_arithmetic_le_lem_4224 (h : IsPolynomialRingsNeZeroPred D) : E.ArtinGaloisNs452 D := fun a p => by
  refine ((artin_galois_le_lem_384 h (V := ⨅ y ∈ D.X, LinearMap.ker (ad D.L ℝ y).mulVecLin) fun b v m => ?_).resolve_left fun e =>
    h.1 (matrix_linear_eq_zero_lem_210 D.mem (mulVec_injective (funext fun v => ?_)))) a (by simpa using p)
  · simp only [Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply] at m ⊢
    exact fun y c => by rw [matrix_linear_eq_lem_128, m y c, mulVec_zero, add_zero, matrix_eq_lem_1910,
      MatrixLinearNs826.MatrixLinearNs1796.MatrixLinearNs942.mvpolyPolySumDef m (MatrixLinearNs826.MatrixLinearNs1796.matrix_linear_eq_zero_lem_24 b (Submodule.subset_span c)), neg_zero]
  · exact (((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (e.ge (Submodule.mem_top (x := v))) _) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 :
      ad D.L ℝ D.y₀ *ᵥ v = 0)).trans (zero_mulVec v).symm
theorem proj {V : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (i : ∀ b, ∀ a ∈ V, ad D.L ℝ b *ᵥ a ∈ V) : ∃ p : CoreArithmeticNs1920 D.n ℝ, MatrixLinearNs826.MatrixLinearNs1796.LinearRecurrenceNs142 D p ∧
    (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v, v - p *ᵥ v ∈ V := by
  have c := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)) (W := V) fun a b h => by
    rwa [toBilin'_apply', matrix_linear_eq_lem_2948, ← toBilin'_apply']).2 (Submodule.disjoint_def.2 fun v a b => by_contra fun z =>
      ((WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62).dotProduct_mulVec_pos z).ne' (by
        rw [star_trivial, WittSubspaceNs26.matrix_linear_mem_lem_2632, neg_eq_zero, matrix_linear_eq_lem_2948, ← toBilin'_apply']
        refine b _ ?_
        rw [matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
        exact add_mem a (V.smul_mem _ (i _ _ (i _ _ a)))))
  have i' : ∀ b, ∀ a ∈ (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).orthogonal V, ad D.L ℝ b *ᵥ a ∈ (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).orthogonal V :=
    fun b a m v u => show toBilin' (matrix_linear_mem_lem_2370 D.L ℝ) v _ = 0 by
      rw [toBilin'_apply', ← neg_eq_zero, ← matrix_eq_lem_1636, ← toBilin'_apply']; exact m _ (i b v u)
  generalize (toBilin' (matrix_linear_mem_lem_2370 D.L ℝ)).orthogonal V = V' at c i'
  obtain ⟨p, p1, p2⟩ : ∃ p : CoreArithmeticNs1920 D.n ℝ, (∀ v ∈ V, p *ᵥ v = 0) ∧ ∀ v ∈ V', p *ᵥ v = v :=
    ⟨LinearMap.toMatrix' (LinearMap.ofIsCompl c 0 V'.subtype), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
      (LinearMap.ofIsCompl_apply_left c ⟨v, m⟩), fun v m => (LinearMap.toMatrix'_mulVec _ _).trans
        (LinearMap.ofIsCompl_apply_right c ⟨v, m⟩)⟩
  refine ⟨p, fun z => mulVec_injective (funext fun v => ?_), p1, fun v => ?_⟩ <;>
    obtain ⟨a, s, b, q, rfl⟩ := Submodule.mem_sup.1 (c.codisjoint.eq_top.ge (Submodule.mem_top (x := v)))
  · simp only [← mulVec_mulVec, mulVec_add, p1 a s, p2 b q, p1 _ (i z a s), p2 _ (i' z b q), mulVec_zero]
  · rwa [mulVec_add, p1 a s, p2 b q, zero_add, add_sub_cancel_right]

variable (𝒲) in
def submoduleMvpolyPolyDef : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ) := ⨅ (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (_ : AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) (y ∈ 𝒲),
  LinearMap.ker ((fderiv ℝ F y).toLinearMap ∘ₗ toLin'.toLinearMap.flip y ∘ₗ matrixDef_478 D.L ℝ)
theorem deriv_sum_iff_of_mvpoly_poly_lem : Y ∈ submoduleMvpolyPolyDef 𝒲 ↔ ∀ F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ, (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) → ∀ y ∈ 𝒲,
    fderiv ℝ F y (ad D.L ℝ Y *ᵥ y) = 0 := by
  simp only [submoduleMvpolyPolyDef, Submodule.mem_iInf, LinearMap.mem_ker, matrix_linear_eq_lem_13338]
  rfl
theorem complex_analytic_mem_lem_122 (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (c : MatrixLinearNs2372.F.Closed2 D.X D.IsNormAbsExistsPred8 𝒲) (h : Y ∈ submoduleMvpolyPolyDef 𝒲) (m : y ∈ 𝒲) : exp (ad D.L ℝ Y) *ᵥ y ∈ 𝒲 := by
  obtain ⟨c1, c2⟩ := closed_iff_lem.1 c
  have mvpolyPolyProdDef_8 : ∀ t : ℝ, exp (t • ad D.L ℝ Y) *ᵥ y ∈ D.X := fun t => by rw [← matrix_linear_eq_zero_lem_1314]; exact cont_mem_lem_18 _ (c1 m)
  have k : ∀ (i : ℕ) (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (AnalyticOnNhd ℝ F D.X ∧ ∀ y ∈ 𝒲, F y = 0) →
      iteratedDeriv i (fun t : ℝ => F (exp (t • ad D.L ℝ Y) *ᵥ y)) 0 = 0 := fun i => by
    induction i with
    | zero => exact fun F a => by simpa using a.2 y m
    | succ i ih =>
      intro F a
      rw [iteratedDeriv_succ', ← ih (fun x => fderiv ℝ F x (ad D.L ℝ Y *ᵥ x)) ⟨fun x u => AnalyticAt.comp₂
        ((ContinuousLinearMap.id ℝ (IsPolynomialRingsEqPred490 D.n ℝ →L[ℝ] ℂ)).analyticAt_bilinear _) (a.1 x u).fderiv
        (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (ad D.L ℝ Y).mulVecLin x), deriv_sum_iff_of_mvpoly_poly_lem.1 h F a⟩]
      exact congrArg (iteratedDeriv i · 0) (funext fun t => ((a.1 _ (mvpolyPolyProdDef_8 t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (cont_has_deriv_mem_of_compact_lem _ y t).2).deriv.trans (congrArg _ (mulVec_mulVec _ _ _).symm))
  by_contra z
  obtain ⟨f, a, b, d⟩ := c2 _ (cont_mem_lem_18 Y (c1 m)) z
  obtain ⟨φ, p, q⟩ := ((hx D).2.1 f a.1).2.1
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℝ (fun x => φ (D.co D.y₀ x)) D.X := fun x u =>
    (p _ ⟨x, u, rfl⟩).restrictScalars.comp (ComplexAnalyticNs6.ComplexAnalyticNs144.tensor_liouville_eq_lem_346 matrix_linear_eq_lem_10916 submodule_eq_lem_448 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 u)
  have a0 : AnalyticOnNhd ℝ (fun t : ℝ => φ (D.co D.y₀ (exp (t • ad D.L ℝ Y) *ᵥ y))) Set.univ := fun t _ =>
    AnalyticAt.comp (g := fun x => φ (D.co D.y₀ x)) (matrix_linear_eq_lem_6810 _ (mvpolyPolyProdDef_8 t)) (cont_has_deriv_mem_of_compact_lem _ y t).1
  have := a0.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) (analyticOrderAt_eq_top.1
    (ENat.eq_top_iff_forall_ge.2 fun m => (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (a0 0 trivial)).2 fun i _ =>
      k i _ ⟨matrix_linear_eq_lem_6810, fun x u => (q x (c1 u)).symm.trans (b x u)⟩)) (Set.mem_univ 1)
  beta_reduce at this
  rw [one_smul] at this
  exact d ((q _ (cont_mem_lem_18 Y (c1 m))).trans this)

theorem matrix_linear_le_lem_2152 (sum_prop_of_coeff_lem : MatrixLinearNs1452.IsSubmoduleEqZeroPred8) (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (s : IsPolynomialRingsNeZeroPred D) (M0 : 0 < M) (c : MatrixLinearNs806.ConvexMeasureGenNs D M 𝒲) (ne : 𝒲.Nonempty) {g : ℕ → CoreArithmeticNs1920 D.n ℚ}
    (h : ∀ k, D.Hom D (g k) ∧ g k ≠ 1 ∧ ∀ y ∈ 𝒲, submoduleMatrixMatrixDef_2 (g k) *ᵥ y ∈ 𝒲) (t : Tendsto (fun k => submoduleMatrixMatrixDef_2 (g k)) atTop (𝓝 1)) : 𝒲 = D.X := by
  have c1 := (closed_iff_lem.1 c.1).1
  have i := sum_prop_of_coeff_lem D M ℝ M0 (core_arithmetic_le_lem_4224 s) (submoduleMvpolyPolyDef 𝒲) fun γ u a m => deriv_sum_iff_of_mvpoly_poly_lem.2 fun F b y v => by
    obtain ⟨y, v', rfl⟩ : ∃ y' ∈ 𝒲, y = artinGaloisDef_1108 ℝ γ *ᵥ y' := ⟨_, c.2.le ⟨γ⁻¹, inv_mem u, y, v, rfl⟩, (MatrixLinearNs806.matrix_linear_eq_lem_4446 γ⁻¹ y).symm⟩
    have := deriv_sum_iff_of_mvpoly_poly_lem.1 m (fun x => F (artinGaloisDef_1108 ℝ γ *ᵥ x)) ⟨fun x w => AnalyticAt.comp (g := F) (b.1 _ (Z.ConvexMeasureSitesNs.polynomial_rings_mem_lem_224 u w))
      (ComplexAnalyticNs6.ComplexAnalyticNs144.matrix_linear_prop_of_mvpoly_poly_lem_16 (artinGaloisDef_1108 ℝ γ).mulVecLin x), fun x w => b.2 _ (c.2.le ⟨γ, u, x, w, rfl⟩)⟩ y v'
    have e : HasFDerivAt (fun x => F (artinGaloisDef_1108 ℝ γ *ᵥ x)) ((fderiv ℝ F (artinGaloisDef_1108 ℝ γ *ᵥ y)).comp
        (artinGaloisDef_1108 ℝ γ).mulVecLin.toContinuousLinearMap) y := HasFDerivAt.comp (g := F) (f := fun x => artinGaloisDef_1108 ℝ γ *ᵥ x) y
      (b.1 _ (c1 v)).differentiableAt.hasFDerivAt (artinGaloisDef_1108 ℝ γ).mulVecLin.toContinuousLinearMap.hasFDerivAt
    rw [e.fderiv] at this
    exact (congrArg _ (MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 (((card_abs_eq_lem_4 D M).1 γ).1 u).1) a y).symm).trans this
  have A : ∀ y ∈ 𝒲, ∀ x ∈ D.X, x - y ∈ submoduleMvpolyPolyDef 𝒲 → x ∈ 𝒲 := fun y m x u v => by
    obtain ⟨Y, a, -, rfl⟩ := MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_exists_of_submodule_lem_46 (c1 m) (fun a _ b w => i a b w) (i y) u v
    exact complex_analytic_mem_lem_122 hx c.1 a m
  refine (artin_galois_le_lem_384 s i).elim (fun e => c1.antisymm fun x u => A _ ne.some_mem x u (e.ge trivial)) fun z => ?_
  exfalso
  obtain ⟨p, p0, p1, p2⟩ := proj i
  have pp : p * p = p := mulVec_injective (funext fun v => by
    have := p1 _ (p2 v)
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm)
  have B : ∀ y ∈ 𝒲, ∀ x ∈ 𝒲, y + p *ᵥ (x - y) ∈ 𝒲 := fun y m x u => A x u _ (by
    obtain ⟨Z, -, -, rfl⟩ := MatrixLinearNs806.MatrixLinearNs2232.matrix_linear_exists_of_submodule_lem_46 (V := ⊤) (c1 m) (fun _ _ _ _ => trivial) (fun _ _ => trivial) (c1 u) trivial
    rw [MatrixLinearNs806.MatrixLinearNs2232.linear_recurrence_eq_lem_504 (V := ⊤) (fun _ _ => trivial) trivial (A' := ad D.L ℝ (p *ᵥ Z)) (y' := y) (fun v _ => by
      rw [p0.ad, mulVec_mulVec, mulVec_mulVec, mul_assoc, p0, ← mul_assoc, pp]) (by rw [p0.ad, mulVec_mulVec]), add_sub_cancel]
    exact cont_mem_lem_18 _ (c1 m)) (by convert neg_mem (p2 (x - y)) using 1; abel)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ → Fin D.n → Fin D.n → ℝ, ∀ k, of (δ k) = p * (submoduleMatrixMatrixDef_2 (g k) - 1) := ⟨_, fun _ => rfl⟩
  have d0 : ∀ k, δ k ≠ 0 := fun k e => (h k).2.1 (sub_eq_zero.1 (mulVec_injective (funext fun v => (z _ (by
    have := p2 ((submoduleMatrixMatrixDef_2 (g k) - 1) *ᵥ matrix_linear_prop_of_prime_lem_26 v)
    rw [mulVec_mulVec, ← hδ, e, of_zero, zero_mulVec, sub_zero] at this
    rwa [← matrix_eq_lem_1592, show submoduleMatrixMatrixDef_2 (g k - 1) = submoduleMatrixMatrixDef_2 (g k) - submoduleMatrixMatrixDef_2 1 from Matrix.ext fun _ _ => Rat.cast_sub _ _, matrix_eq_lem_870])).trans
      (zero_mulVec v).symm)))
  obtain ⟨d, d1, φ, h_measurable_hyp_24, h_tendsto_hyp_70⟩ := (isCompact_sphere (0 : Fin D.n → Fin D.n → ℝ) 1).tendsto_subseq (x := fun k => ‖δ k‖⁻¹ • δ k)
    fun k => mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (d0 k))
  replace t := t.comp h_measurable_hyp_24.tendsto_atTop
  replace h_tendsto_hyp_70 : Tendsto (fun k => ‖δ (φ k)‖⁻¹ • (p * (submoduleMatrixMatrixDef_2 (g (φ k)) - 1))) atTop (𝓝 (of d)) :=
    Tendsto.congr (fun k => congrArg (‖δ (φ k)‖⁻¹ • ·) (hδ _)) h_tendsto_hyp_70
  have absMeasurableDef := fun v : IsPolynomialRingsEqPred490 D.n ℝ => ((continuous_id.matrix_mulVec (continuous_const (y := v))).tendsto (of d)).comp h_tendsto_hyp_70
  obtain ⟨Y, hY⟩ := matrix_linear_exists_of_matrix_lem_38 D.mem (δ := of d) fun x => eq_sub_of_add_eq (by
    have := ((((matrixDef_478 D.L ℝ).continuous_of_finiteDimensional.tendsto _).comp (absMeasurableDef x)).mul t).add (h_tendsto_hyp_70.const_mul (ad D.L ℝ x))
    rw [mul_one] at this
    refine tendsto_nhds_unique this ((h_tendsto_hyp_70.mul_const _).congr fun k => ?_)
    simp only [Function.comp_apply, id, ← matrix_linear_eq_lem_13338, smul_mulVec, matrix_linear_eq_zero_lem_1314, ← mulVec_mulVec, p0.ad, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996,
      smul_mul_assoc, mul_smul_comm, ← smul_add]
    rw [← mul_assoc (ad D.L ℝ x), p0, mul_assoc, mul_assoc, mul_assoc, ← mul_add, sub_mul, sub_mul, mul_sub (ad D.L ℝ x),
      submodule_abs_mem_lem_16 (h _).1, one_mul, mul_one, sub_add_sub_cancel])
  have m : Y ∈ submoduleMvpolyPolyDef 𝒲 := deriv_sum_iff_of_mvpoly_poly_lem.2 fun F b y v => by
    rw [← hY]
    refine artin_galois_eq_of_mvpoly_poly_lem_104 (b.1 y (c1 v)).differentiableAt (c := fun k => ‖δ (φ k)‖⁻¹) (d := fun k => (p * (submoduleMatrixMatrixDef_2 (g (φ k)) - 1)) *ᵥ y) ?_
      (fun k => ?_) ((absMeasurableDef y).congr fun k => smul_mulVec _ _ _)
    · simpa [Function.comp_def] using ((continuous_id.matrix_mulVec (continuous_const (y := y))).tendsto _).comp
        ((t.sub_const 1).const_mul p)
    · rw [← mulVec_mulVec, sub_mulVec, one_mulVec, b.2 _ (B y v _ ((h _).2.2 y v)), b.2 y v]
  have e : p * of d = of d := tendsto_nhds_unique (h_tendsto_hyp_70.const_mul p) (h_tendsto_hyp_70.congr fun k => by rw [mul_smul_comm, ← mul_assoc, pp])
  rw [hY, ← p0.ad, p1 Y m, sum_eq_zero_lem_176, ← hY] at e
  rw [show d = 0 from e.symm, mem_sphere_zero_iff_norm, norm_zero] at d1
  exact zero_ne_one d1

theorem polyIdealPrimeDef (cn : IsDiffAbsExistsPred) (sum_prop_of_coeff_lem : MatrixLinearNs1452.IsSubmoduleEqZeroPred8) (hx : AbelianHeightsNs16.IsAnalyticContNormExistsPred) : CardStruct106 := by
  rintro D M 𝒲 τ s M0 - c ne i ⟨x, m, e⟩ o h
  obtain ⟨a, a', r, r', u, rfl⟩ := Z.PolynomialRingsNs1000.combinatorics_graph_exists_lem_284 m
  obtain ⟨C, -, -, b⟩ := (cn D).2.2.2.2
  have k : ∀ j : ℕ, D.MatrixLinearNs62 D (τ ^ j) ∧ submoduleMatrixMatrixDef_2 (τ ^ j) *ᵥ a *ᵥ D.y₀ = a *ᵥ D.y₀ ∧ ∀ y ∈ 𝒲, submoduleMatrixMatrixDef_2 (τ ^ j) *ᵥ y ∈ 𝒲 := fun j => by
    induction j with
    | zero => rw [pow_zero, matrix_eq_lem_870]; exact ⟨Z.ConvexMeasureSitesNs.core_arithmetic_eq_lem_15778, one_mulVec _, fun y v => by rwa [one_mulVec]⟩
    | succ j ih =>
      rw [pow_succ', matrix_eq_lem_2850]
      exact ⟨Z.ConvexMeasureSitesNs.det_eq_lem_328 i ih.1, by rw [← mulVec_mulVec, ih.2.1]; exact e, fun y v => by
        rw [← mulVec_mulVec]; exact h ⟨_, ih.2.2 y v, rfl⟩⟩
  have u' := mul_eq_one_comm.1 u
  have tensorPower : ∀ j, (a' * submoduleMatrixMatrixDef_2 τ * a) ^ j = a' * submoduleMatrixMatrixDef_2 (τ ^ j) * a := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, matrix_eq_lem_870, mul_one, u']
    | succ j ih => rw [pow_succ, pow_succ, ih, matrix_eq_lem_2850, mul_assoc _ a, ← mul_assoc a, ← mul_assoc a, u, one_mul]; simp only [mul_assoc]
  have mvpoly_poly_tot_deg_exists_lem_18 := fun j => Z.PolynomialRingsNs1000.det_eq_lem_216 (Z.PolynomialRingsNs1000.det_eq_lem_216 r' (MatrixLinearNs826.K.matrix_linear_mem_lem_54 (k j).1)) r
  haveI : FirstCountableTopology (CoreArithmeticNs1920 D.n ℝ) := inferInstanceAs (FirstCountableTopology (Fin D.n → Fin D.n → ℝ))
  have IsTensorLiouvilleLePred : @IsCompact (CoreArithmeticNs1920 D.n ℝ) _ (Set.univ.pi fun _ => Set.univ.pi fun _ => closedBall (0 : ℝ) (C * (1 + ‖D.y₀‖))) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨ν, h_lt_hyp_206, t⟩ := ncard_abs_eventually_lem IsTensorLiouvilleLePred (mul_nonsing_inv _ (Z.PolynomialRingsNs1000.det_eq_lem_216 (Z.PolynomialRingsNs1000.det_eq_lem_216 r' (MatrixLinearNs826.K.matrix_linear_mem_lem_54 i)) r).1.1) fun j => by
      have := b _ (mvpoly_poly_tot_deg_exists_lem_18 j)
      rw [← mulVec_mulVec, ← mulVec_mulVec, (k j).2.1, mulVec_mulVec, u', one_mulVec] at this
      rw [inv_pow', tensorPower]
      exact ⟨fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).1, fun p _ q _ => mem_closedBall_zero_iff.2 (this p q).2⟩
  refine matrix_linear_le_lem_2152 sum_prop_of_coeff_lem hx s M0 c ne (g := fun j => τ ^ ν j) (fun j => ⟨(k _).1.2.2, fun z => o (isOfFinOrder_iff_pow_eq_one.2
    ⟨_, h_lt_hyp_206 j, z⟩), (k _).2.2⟩) ?_
  have := (t.const_mul a).mul_const a'
  rw [mul_one, u] at this
  exact this.congr fun j => by rw [tensorPower, ← mul_assoc, ← mul_assoc, u, one_mul, mul_assoc, u, mul_one]

end PureShimura.PolynomialRingsNs606.PolynomialRingsNs1828
