import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct
import Proofs.MatrixLinear.PContEq186
import Proofs.MatrixLinear.MatrixLinearNs984MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Std
open Matrix Complex Filter Topology PureShimura.CoreArithmeticNs3740
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs CoreArithmeticNs4008 IsMvpolyPolyIdealMemPred8 IsArtinGaloisEqPred1606 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 WittSubspaceNs304 IsMultiplicativeSpectrumPoint)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730)
open L (artinGaloisDef_1108)

theorem norm_exists_lem_238 {D : PolynomialRingsNs280} {h : CoreArithmeticNs1920 D.n ℝ} (a : N.MatrixLinearNs34 D h) (y v : IsPolynomialRingsEqPred490 D.n ℝ) : euclid_norm_eq_lem_8 D (h *ᵥ y) (h *ᵥ v) = euclid_norm_eq_lem_8 D y v := by
  rw [euclid_norm_eq_lem_8, CombinatoricsGraphNs1064.P.matrix_linear_eq_zero_lem_1236 a, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,
    nonsing_inv_mul _ a.1, one_mulVec, euclid_norm_eq_lem_8]
theorem IsCoreArithmeticEqPred2 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : ∃ μ S : ℝ, 0 < μ ∧ 0 < S ∧ ∀ v, μ * ‖v‖ ^ 2 ≤ euclid_norm_eq_lem_8 D y v ∧ euclid_norm_eq_lem_8 D y v ≤ S * ‖v‖ ^ 2 := by
  obtain ⟨μ, core_arithmetic_ne_zero_lem_264, a⟩ := ComplexAnalyticNs6.MatrixLinearNs984.norm_le_lem_262 (Q := D.exp_norm_exists_lem_6 y) (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 h).2
  obtain ⟨S, S0, b⟩ := ComplexAnalyticNs6.MatrixLinearNs984.matrix_linear_eq_lem_10708 (toBilin' (D.exp_norm_exists_lem_6 y))
  exact ⟨μ, S, core_arithmetic_ne_zero_lem_264, S0, fun v => ⟨a v, (toBilin'_apply' _ v v).ge.trans ((le_abs_self _).trans ((b v v).trans_eq (by ring)))⟩⟩
theorem artinGaloisDef_934 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) : ∃ c : ℕ, ∀ (A : CoreArithmeticNs1920 D.n ℝ) (k : ℝ), 0 < k →
    (∀ v, c * k ^ 2 * euclid_norm_eq_lem_8 D y (A *ᵥ v) ≤ euclid_norm_eq_lem_8 D y v) → ∀ i j, |A i j| ≤ 1 / k := by
  obtain ⟨μ, S, core_arithmetic_ne_zero_lem_264, S0, a⟩ := IsCoreArithmeticEqPred2 h
  refine ⟨⌈S / μ⌉₊, fun A k linear_recurrence_eq_lem_476 b i j => (le_div_iff₀ linear_recurrence_eq_lem_476).2 (abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ?_ S0) zero_le_one).2⟩
  have linear_recurrence_eq_lem_486 := (mul_le_mul (mul_le_mul_of_nonneg_right (Nat.le_ceil (S / μ)) (sq_nonneg k)) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm _ i) 2) core_arithmetic_ne_zero_lem_264.le).trans (a _).1) (by positivity) (by positivity)).trans
      ((b (Pi.single j 1)).trans (a _).2)
  rw [Pi.norm_single, norm_one, mulVec_single_one] at linear_recurrence_eq_lem_486
  refine le_of_eq_of_le ?_ linear_recurrence_eq_lem_486
  rw [col_apply, Real.norm_eq_abs]
  field_simp
theorem abs_ne_zero_lem_242 {D : PolynomialRingsNs280} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : y ∈ D.X) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ) {η : ℝ} (val_fld_3528 : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ u : CoreArithmeticNs1920 D.n ℝ, (∀ i j, |(u - 1) i j| ≤ δ) → ∀ i v, euclid_norm_eq_lem_8 D y ((u * t i * u⁻¹ - t i) *ᵥ v) ≤ η * euclid_norm_eq_lem_8 D y v := by
  obtain ⟨μ, S, core_arithmetic_ne_zero_lem_264, S0, a⟩ := IsCoreArithmeticEqPred2 h
  have c : ContinuousAt (fun u : CoreArithmeticNs2252 D.n => (of u)⁻¹) (1 : CoreArithmeticNs1920 D.n ℝ) := continuousAt_matrix_inv (1 : CoreArithmeticNs1920 D.n ℝ) (by
    rw [det_one]; exact NormedRing.inverse_continuousAt (1 : ℝˣ))
  have : ∀ᶠ u : CoreArithmeticNs2252 D.n in 𝓝 (1 : CoreArithmeticNs1920 D.n ℝ), ∀ i p, S * (∑ q, |(of u * t i * (of u)⁻¹ - t i) p q|) ^ 2 < η * μ :=
    eventually_all.2 fun i => eventually_all.2 fun p => ContinuousAt.eventually_lt (continuousAt_const.mul ((tendsto_finset_sum _
      fun q _ => ((continuous_id.matrix_elem p q).continuousAt.comp ((((continuous_id.matrix_mul continuous_const).continuousAt).mul
        c).sub continuousAt_const)).abs).pow 2)) continuousAt_const (by
          rw [show of (1 : CoreArithmeticNs1920 D.n ℝ) = 1 from rfl, inv_one, one_mul, mul_one, sub_self]; simpa using mul_pos val_fld_3528 core_arithmetic_ne_zero_lem_264)
  obtain ⟨δ, δ0, b⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨min (δ / 2) 1, by positivity, min_le_right _ _, fun u m i v => ?_⟩
  replace b : ∀ p, S * (∑ q, |(u * t i * u⁻¹ - t i) p q|) ^ 2 < η * μ := b (y := u) ((dist_pi_lt_iff δ0).2 fun p =>
    (dist_pi_lt_iff δ0).2 fun q => ((m p q).trans (min_le_left _ _)).trans_lt (half_lt_self δ0)) i
  generalize u * t i * u⁻¹ - t i = A at b
  have k : ‖A *ᵥ v‖ ≤ √(η * μ / S) * ‖v‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => (norm_sum_le_of_le _ fun q _ =>
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left (norm_le_pi_norm v q) (norm_nonneg _))).trans ((Finset.sum_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le ((le_div_iff₀' S0).2 (b p).le)) (norm_nonneg v)))
  refine (a _).2.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) k 2) S0.le).trans (le_of_eq_of_le ?_
    (mul_le_mul_of_nonneg_left (a v).1 val_fld_3528.le)))
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

section
variable (c : ℕ) (η : ℝ) (D : PolynomialRingsNs280) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℝ)
structure CoreArithmeticDefsNs (k : ℕ) (Γ : Subgroup (matrixLinearDef_768 D.n)) (Ω : Set (IsPolynomialRingsEqPred490 D.n ℝ)) {ι : Type} [MulAction Γ ι] (s : ι → Fin 2) (l : ι → CoreArithmeticNs1920 D.n ℝ)
    (f : ι → IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  cls : ∀ a, ∀ y ∈ SchemesCurvesNs450 D (l a), ∃ h ∈ CoreArithmeticNs4008 D, h *ᵥ y₀ = y ∧ l a * h = h * t (s a)
  den : ∀ h ∈ CoreArithmeticNs4008 D, h *ᵥ y₀ ∈ Ω → ∀ i, ∃ a, s a = i ∧ ∃ α ∈ CoreArithmeticNs4008 D, l a * α = α * t i ∧
    ∀ v, c * k ^ 2 * euclid_norm_eq_lem_8 D (h *ᵥ y₀) ((α - h) *ᵥ v) ≤ euclid_norm_eq_lem_8 D y₀ v
  core_arithmetic_eq_lem_11764 : ∀ h ∈ CoreArithmeticNs4008 D, h *ᵥ y₀ ∈ Ω → ∀ a : Fin 2 → ι, (∀ i, s (a i) = i ∧
    ∀ v, euclid_norm_eq_lem_8 D (h *ᵥ y₀) ((l (a i) * h - h * t i) *ᵥ v) ≤ η * euclid_norm_eq_lem_8 D y₀ v) → ∀ x, (∀ i, x ∈ SchemesCurvesNs450 D (l (a i))) → ConvexMeasureGenNs D 1 x (h *ᵥ y₀) →
      ∃ x', (∀ i, x' ∈ SchemesCurvesNs450 D (l (a i))) ∧ f (a 0) x' = f (a 1) x' ∧ ConvexMeasureGenNs D (1 / k) x' x
  grp : ∀ γ ∈ Γ, artinGaloisDef_1108 ℝ γ ∈ CoreArithmeticNs4008 D ∧ (∀ y ∈ Ω, arithmeticAction γ y ∈ Ω) ∧ ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1
  fin : ∀ r, {γ ∈ Γ | ConvexMeasureGenNs D r (arithmeticAction γ y₀) y₀}.Finite
  eqv : ∀ (γ : Γ) a, s (γ • a) = s a ∧ l (γ • a) * artinGaloisDef_1108 ℝ γ.1 = artinGaloisDef_1108 ℝ γ.1 * l a ∧
    ∀ y ∈ SchemesCurvesNs450 D (l a), f (γ • a) (arithmeticAction γ.1 y) = D.detDef_26 (IsAbsPropPred2 D γ.1) y ^ k * f a y
  IsMvpolyPolyCardExistsPred10 : ∀ a, D.ComplexAnalyticNs154 (f a) ∧ ∀ y ∈ SchemesCurvesNs450 D (l a), norm_integral_eq_of_measurable_lem D k (f a) y ≤ 1
def complexAnalyticDef_106 : Prop := ∀ k, c ≤ k → ∀ (Γ : Subgroup (matrixLinearDef_768 D.n)) Ω (ι : Type) [MulAction Γ ι] s l (f : ι → _), CoreArithmeticDefsNs c η D y₀ t k Γ Ω s l f →
  ∃ u, D.ComplexAnalyticNs154 u ∧ (∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * u y) ∧
    ∀ a, ∀ y ∈ SchemesCurvesNs450 D (l a), (∀ x, ConvexMeasureGenNs D 1 x y → x ∈ Ω) → norm_integral_eq_of_measurable_lem D k (u - f a) y ≤ 1 / 2
end

theorem matrix_exists_lem_194 {m n : ℕ} {g : Matrix (Fin m) (Fin n) ℝ} (r : g.rank = n) (e : n = m) : ∃ (Φ : CoreArithmeticNs1920 n ℝ ≃+* CoreArithmeticNs1920 m ℝ)
    (g' : Matrix (Fin n) (Fin m) ℝ), (∀ h, Φ h * g = g * h) ∧ (∀ v, g' *ᵥ g *ᵥ v = v) ∧ ∀ v, g *ᵥ g' *ᵥ v = v := by
  subst e
  have u : IsUnit g.det := (isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (r.trans (Module.finrank_fin_fun ℝ).symm))))
  have z := u.ne_zero
  exact ⟨⟨⟨fun h => g * h * g⁻¹, fun h => g⁻¹ * h * g, fun h => by simp [mul_assoc, z], fun h => by simp [mul_assoc, z]⟩,
    fun a b => by simp [mul_assoc, z], fun a b => by simp [mul_add, add_mul]⟩, g⁻¹, fun h => nonsing_inv_mul_cancel_right _ _ u,
    fun v => by simp [z], fun v => by simp [z]⟩
theorem matrix_linear_eq_lem_13196 {D : PolynomialRingsNs280} {f j : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (a : D.ComplexAnalyticNs154 f) (b : D.ComplexAnalyticNs154 j) (k : ℕ) : D.ComplexAnalyticNs154 fun x => f x * j x ^ k :=
  let ⟨φ, a1, a2⟩ := a; let ⟨ψ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := b; ⟨fun v => φ v * ψ v ^ k, a1.mul (mvpoly_poly_eq_lem_1986.pow k), fun y m => by simp only [a2 y m, polynomial_rings_eq_lem_4406 y m]⟩

theorem matrix_linear_exists_lem_178 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (gp : IsPolynomialRingsIffPred) (st : IsArtinGaloisEqPred1606) (D₁ : PolynomialRingsNs280) (t₁ : Fin 2 → CoreArithmeticNs1920 D₁.n ℝ) {η : ℝ} (val_fld_3528 : 0 < η)
    (a1 : ∀ i, CoreArithmeticNs1730 D₁ (t₁ i) ∧ t₁ i * t₁ i = 1 ∧ t₁ i *ᵥ D₁.y₀ = D₁.y₀) (a2 : ∀ v ∈ D₁.pp D₁.y₀, (∀ i, t₁ i *ᵥ v = -v) → v = 0) :
    ∃ c, ∀ D g t, IsMvpolyPolyIdealMemPred8 D₁ D g → (∀ i, t i * g = g * t₁ i) → complexAnalyticDef_106 c η D (g *ᵥ D₁.y₀) t := by
  obtain ⟨c₂, e2⟩ := artinGaloisDef_934 (D := D₁) CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  obtain ⟨δ, δ0, h_step_hyp_59176, matrix_linear_eq_lem_9940⟩ := abs_ne_zero_lem_242 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 t₁ val_fld_3528
  obtain ⟨c₁, st⟩ := st D₁ t₁ δ a1 a2 δ0
  refine ⟨c₁ + c₂ + 1, fun D g t r ht k IsNormNormLePred Γ Ω ι _ s l f w => ?_⟩
  obtain ⟨Φ, g', p1, p2, core_arithmetic_ne_zero_lem_70⟩ := matrix_exists_lem_194 r.1 r.2.1
  obtain ⟨T1, MatrixLinearNs352, -, PolynomialRingsNs1402, j, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, PolynomialRingsNs736⟩ := tr D₁ D g r
  obtain ⟨-, -, g1, -⟩ := gp D₁
  clear tr gp a1 a2
  have mv : ∀ h v, Φ h *ᵥ g *ᵥ v = g *ᵥ h *ᵥ v := fun h v => by rw [mulVec_mulVec, p1, mulVec_mulVec]
  have inj : ∀ x y, g *ᵥ x = g *ᵥ y ↔ x = y := fun x y => ⟨fun e => by rw [← p2 x, e, p2], congrArg _⟩
  have al : ∀ P : IsPolynomialRingsEqPred490 D.n ℝ → Prop, (∀ x, P (g *ᵥ x)) → ∀ y, P y := fun P h y => core_arithmetic_ne_zero_lem_70 y ▸ h _
  obtain rfl : t = fun i => Φ (t₁ i) := funext fun i => ext_iff_mulVec.2 (al _ fun v => by rw [mv, mulVec_mulVec, ht, mulVec_mulVec])
  obtain ⟨l, rfl⟩ : ∃ l₁ : ι → CoreArithmeticNs1920 D₁.n ℝ, l = fun a => Φ (l₁ a) := ⟨fun a => Φ.symm (l a), by simp⟩
  have IsMatrixLinearLePred76 : ∀ x, g *ᵥ x ∈ D.X ↔ x ∈ D₁.X := fun x => ⟨fun m => let ⟨_, a, b⟩ := T1.surjOn m; (inj _ _).1 b ▸ a, fun m => T1.mapsTo m⟩
  have fx : ∀ h x, g *ᵥ x ∈ SchemesCurvesNs450 D (Φ h) ↔ x ∈ SchemesCurvesNs450 D₁ h := fun h x => and_congr (IsMatrixLinearLePred76 x) (by rw [mv, inj])
  have cl : ∀ ρ x y, ConvexMeasureGenNs D ρ (g *ᵥ x) (g *ᵥ y) ↔ ConvexMeasureGenNs D₁ ρ x y := fun ρ x y => and_congr (IsMatrixLinearLePred76 x) (by
    rw [← mulVec_sub, ← euclid_norm_eq_lem_8, MatrixLinearNs352, euclid_norm_eq_lem_8])
  have submoduleDef_162 : ∀ h, Φ h ∈ CoreArithmeticNs4008 D ↔ h ∈ CoreArithmeticNs4008 D₁ := fun h => (PolynomialRingsNs736 h _ (p1 h)).2.1
  have ideal_zmod_eventually_lem : ∀ x ∈ D₁.X, j x ≠ 0 := fun x m z => by
    obtain ⟨_, _, b, -⟩ := (cn D₁).2.2.2.2
    exact (b x m).1.ne (by rw [← (prop_fld_68 x m).1, z]; simp)
  have norm_sum_eq_lem_28 : ∀ (F : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) F₁, ∀ x ∈ D₁.X, F (g *ᵥ x) = F₁ x * j x ^ k → norm_integral_eq_of_measurable_lem D k F (g *ᵥ x) = norm_integral_eq_of_measurable_lem D₁ k F₁ x := fun F F₁ x m e => by
    rw [norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem, e, ← (prop_fld_68 x m).1, mul_pow, pow_right_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), norm_mul,
      norm_pow, mul_assoc]
  have artin_galois_prop_of_ideal_lem_22 : ∀ a, ∀ x ∈ D₁.X, f a (g *ᵥ x) = f a (g *ᵥ x) * (j x)⁻¹ ^ k * j x ^ k := fun a x m => by
    rw [mul_assoc, ← mul_pow, inv_mul_cancel₀ (ideal_zmod_eventually_lem x m), one_pow, mul_one]
  obtain ⟨φ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ φ : matrixLinearDef_768 D.n →* GL (Fin D₁.n) ℝ, Function.Injective φ ∧ ∀ γ, Φ (φ γ).1 = artinGaloisDef_1108 ℝ γ :=
    ⟨Units.map (Φ.symm.toRingHom.comp (Int.castRingHom ℝ).mapMatrix).toMonoidHom, Units.map_injective
      (Φ.symm.injective.comp (Matrix.map_injective Int.cast_injective)), fun γ => Φ.apply_symm_apply _⟩
  have ac : ∀ γ x, g *ᵥ (φ γ).1 *ᵥ x = arithmeticAction γ (g *ᵥ x) := fun γ x => by rw [← mv, core_arithmetic_exists_lem_182]; rfl
  have h_eq_hyp_9554 : ∀ γ ∈ Γ, (φ γ).1 ∈ CoreArithmeticNs4008 D₁ := fun γ m => (submoduleDef_162 _).1 (core_arithmetic_exists_lem_182 γ ▸ (w.grp γ m).1)
  have combinatoricsGraphDef_306 : ∀ γ ∈ Γ, ∀ x ∈ D₁.X, D.detDef_26 (IsAbsPropPred2 D γ) (g *ᵥ x) * j x = j ((φ γ).1 *ᵥ x) * D₁.detDef_26 ((φ γ).1.map ofReal) x := fun γ m x n => by
    have := PolynomialRingsNs736 _ _ (p1 (φ γ).1)
    have := this.2.2 (this.1.2 (g1 _ (h_eq_hyp_9554 γ m)).1) x n
    rwa [core_arithmetic_exists_lem_182] at this
  have linear_recurrence_eq_lem_476 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  letI : MulAction (Γ.map φ) ι := MulAction.compHom ι (Γ.equivMapOfInjective φ witt_subspace_eq_lem_336).symm.toMonoidHom
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := st k (by omega) (Γ.map φ) {x | g *ᵥ x ∈ Ω} ι s l
    (fun a b => {x ∈ SchemesCurvesNs450 D₁ (l a) ∩ SchemesCurvesNs450 D₁ (l b) | f a (g *ᵥ x) = f b (g *ᵥ x)}) (fun a x => f a (g *ᵥ x) * (j x)⁻¹ ^ k)
    ⟨fun a y m => by
      obtain ⟨h, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := w.cls a _ ((fx _ y).2 m)
      obtain ⟨h, rfl⟩ := Φ.surjective h
      exact ⟨h, (submoduleDef_162 h).1 mvpoly_poly_eq_lem_1986, (inj _ _).1 ((mv _ _).symm.trans polynomial_rings_eq_lem_4406), Φ.injective (by rwa [map_mul, map_mul])⟩,
    fun h mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 i => by
      obtain ⟨a, c1, α, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := w.den _ ((submoduleDef_162 h).2 mvpoly_poly_eq_lem_1986) (by rwa [mv]) i
      obtain ⟨α, rfl⟩ := Φ.surjective α
      have b := g1 h mvpoly_poly_eq_lem_1986
      have e : h * (h⁻¹ * α) = α := mul_nonsing_inv_cancel_left _ _ b.1.1.1
      refine ⟨a, c1, h⁻¹ * α, (g1 _ b.2.1).2.2 α ((submoduleDef_162 α).1 c2), e2 _ k linear_recurrence_eq_lem_476 fun v => ?_, by
        rw [e]; exact Φ.injective (by rwa [map_mul, map_mul])⟩
      have := combinatoricsGraphDef_634 (g *ᵥ v)
      rw [← map_sub, mv, mv, MatrixLinearNs352, MatrixLinearNs352] at this
      rw [← norm_exists_lem_238 b.1.1, mulVec_mulVec, mul_sub, e, mul_one]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (sq_nonneg _))
        ((CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 (b.1.2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)).2.posSemidef.dotProduct_mulVec_nonneg _)).trans this,
    fun h mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 a b s0 s1 n0 n1 x m c => by
      have polynomial_rings_eq_lem_3516 := (g1 h mvpoly_poly_eq_lem_1986).1.1
      have n : ∀ i a, W.ArtinGaloisNs2082 D₁ δ h (t₁ i) (l a) → ∀ v, euclid_norm_eq_lem_8 D (Φ h *ᵥ g *ᵥ D₁.y₀) ((Φ (l a) * Φ h - Φ h * Φ (t₁ i)) *ᵥ v) ≤
          η * euclid_norm_eq_lem_8 D (g *ᵥ D₁.y₀) v := fun i a ⟨u, d1, d2, d3⟩ => al _ fun v => by
        rw [← map_mul, ← map_mul, ← map_sub, mv, mv, MatrixLinearNs352, MatrixLinearNs352, show l a * h - h * t₁ i = h * (u * t₁ i * u⁻¹ - t₁ i) by
          rw [mul_sub, ← mul_assoc, ← mul_assoc, ← d3, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (g1 u d1).1.1.1],
          ← mulVec_mulVec, norm_exists_lem_238 polynomial_rings_eq_lem_3516]
        exact matrix_linear_eq_lem_9940 u d2 i v
      obtain ⟨x', d1, d2, d3⟩ := w.core_arithmetic_eq_lem_11764 _ ((submoduleDef_162 h).2 mvpoly_poly_eq_lem_1986) (by rwa [mv]) ![a, b] (Fin.forall_fin_two.2 ⟨⟨s0, n 0 a n0⟩, s1, n 1 b n1⟩)
        (g *ᵥ x) (Fin.forall_fin_two.2 ⟨(fx _ _).2 m.1, (fx _ _).2 m.2⟩) (by
          rw [mv, cl]; exact ⟨c.1, c.2.trans (pow_le_pow_left₀ δ0.le h_step_hyp_59176 2)⟩)
      rw [← core_arithmetic_ne_zero_lem_70 x'] at d1 d2 d3
      exact ⟨_, ⟨⟨(fx _ _).1 (d1 0), (fx _ _).1 (d1 1)⟩, d2⟩, (cl _ _ _).1 d3⟩,
    fun _ _ _ m => m.1⟩
    (by
      rintro _ ⟨γ, m, rfl⟩
      exact ⟨h_eq_hyp_9554 γ m, fun y n => by rw [Set.mem_setOf_eq, ac]; exact (w.grp γ m).2.1 _ n, fun y n e => by
        rw [(w.grp γ m).2.2 _ ((IsMatrixLinearLePred76 y).2 n) (by rw [← ac, e]), map_one]⟩)
    (fun ρ => ((w.fin ρ).image φ).subset (by
      rintro _ ⟨⟨γ, m, rfl⟩, n⟩
      exact ⟨γ, ⟨m, by rwa [← ac, cl]⟩, rfl⟩))
    (fun γ a => by
      obtain ⟨γ, rfl⟩ := (Γ.equivMapOfInjective φ witt_subspace_eq_lem_336).surjective γ
      rw [show Γ.equivMapOfInjective φ witt_subspace_eq_lem_336 γ • a = γ • a from congrArg (· • a) (MulEquiv.symm_apply_apply _ γ),
        show (Γ.equivMapOfInjective φ witt_subspace_eq_lem_336 γ).1 = φ γ.1 from rfl]
      obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := w.eqv γ a
      refine ⟨mvpoly_poly_eq_lem_1986, Φ.injective (by rwa [map_mul, map_mul, core_arithmetic_exists_lem_182]), fun y m => ?_⟩
      have z := ideal_zmod_eventually_lem y m.1
      have z' := ideal_zmod_eventually_lem _ ((g1 _ (h_eq_hyp_9554 _ γ.2)).1.2 y m.1)
      rw [ac, polynomial_rings_eq_lem_3516 _ ((fx _ _).2 m), eq_div_of_mul_eq z (combinatoricsGraphDef_306 _ γ.2 y m.1), div_pow, mul_pow, inv_pow, inv_pow]
      field_simp)
    (fun a => ⟨matrix_linear_eq_lem_13196 ((PolynomialRingsNs1402 _).1 (w.IsMvpolyPolyCardExistsPred10 a).1) core_arithmetic_eq_lem_9840.1 k, fun y m => (norm_sum_eq_lem_28 _ _ y m.1 (artin_galois_prop_of_ideal_lem_22 a y m.1)).ge.trans ((w.IsMvpolyPolyCardExistsPred10 a).2 _ ((fx _ _).2 m))⟩)
    fun a b y m => congrArg (· * _) m.2
  refine ⟨fun y => u (g' *ᵥ y) * j (g' *ᵥ y) ^ k, (PolynomialRingsNs1402 _).2 (by simpa only [p2] using matrix_linear_eq_lem_13196 u1 mvpolyPolyDef_950.1 k), al _ fun x m => ?_,
    fun a => al _ fun x m o => ?_⟩
  · rw [IsMatrixLinearLePred76] at m
    refine ⟨(norm_sum_eq_lem_28 _ u x m (by simp only [p2])).trans_le ((core_arithmetic_eq_lem_20322 x m).1.trans (Nat.cast_le.2 (by omega))), fun γ n => ?_⟩
    beta_reduce
    rw [← ac, p2, p2, (core_arithmetic_eq_lem_20322 x m).2 _ ⟨γ, n, rfl⟩, mul_right_comm, ← mul_pow, mul_comm _ (j _), ← combinatoricsGraphDef_306 γ n x m]
    ring
  · rw [fx] at m
    exact (norm_sum_eq_lem_28 _ _ x m.1 (by rw [Pi.sub_apply, Pi.sub_apply, p2, sub_mul, ← artin_galois_prop_of_ideal_lem_22 a x m.1])).trans_le
      (wittMvpolyPolyDef_84 a x m fun z n => o _ ((cl _ _ _).2 n))

end PureShimura.MatrixLinearNs1676.Std
