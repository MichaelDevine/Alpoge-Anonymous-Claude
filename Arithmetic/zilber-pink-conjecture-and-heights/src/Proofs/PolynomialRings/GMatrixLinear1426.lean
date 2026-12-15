import Proofs.CoreArithmetic.GPolynomialRingsNs2228
import Proofs.MatrixLinear.MatrixLinearNs68FinrankLe280
import Proofs.ArtinGalois.CoreArithmeticNs170SubmoduleLe214

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs14.G
open Matrix Complex MvPolynomial PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem matrixMatrixDef_106)
variable {D D' : PolynomialRingsNs280} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {M N w : ℕ} {j : IsPolynomialRingsEqPred490 D.n ℝ → ℂ}
  {f : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ} {F : submoduleMatrixDef D}

structure matrixLinearDef_1426 (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (j : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) : Prop where
  (m : j ∈ D.IsNormAbsExistsPred8) (polynomial_rings_eq_lem : j⁻¹ ∈ D.IsNormAbsExistsPred8) (nz : ∀ y ∈ D.X, j y ≠ 0)
  IsAbsPropPred42 : ∀ g g', D.MatrixLinearNs62 D g → D'.MatrixLinearNs62 D' g' → α * g = g' * α → ∀ y ∈ D.X, D'.detDef_26 (coeff_deg_sum_mem_lem g') (mvpoly_poly_eq_lem_4 α y) * j y = j (mvpoly_poly_eq_lem_4 g y) * D.detDef_26 (coeff_deg_sum_mem_lem g) y
  wr : ∀ (c : ComplexAnalyticNs30 D) (c' : ComplexAnalyticNs30 D'), ∃ (e : c'.N + 1 = c.N + 1) (s : ℂ), s ≠ 0 ∧ ∀ f, (∀ i, f i ∈ D'.IsNormAbsExistsPred8) → ∀ y ∈ D.X,
    MatrixLinearNs806.deriv_dvd_lem c (fun i x => f i (mvpoly_poly_eq_lem_4 α x)) y * j y = s * MatrixLinearNs806.deriv_dvd_lem c' (f ∘ Fin.cast e) (mvpoly_poly_eq_lem_4 α y)
variable (α j) in
def CoreArithmeticNs226 (w : ℕ) (f : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ) (F : submoduleMatrixDef D) : Prop := ∀ y : D.X, F.1 y = f (mvpoly_poly_eq_lem_4 α y.1) * (j y)⁻¹ ^ w
theorem ext {F G : submoduleMatrixDef D} (h : ∀ y, ev y F = ev y G) : F = G := Subtype.ext (funext h)
theorem polynomial_rings_eq_lem_5364 {κ : Type} {a b : κ → ℂ} (h : ConvexMeasureNs1122 a b) {s t : ℂ} (s0 : s ≠ 0) (t0 : t ≠ 0) : ConvexMeasureNs1122 (fun i => a i * s) fun i => b i * t := by
  obtain ⟨r, abelianHeightsDef_526, rfl⟩ := h
  exact ⟨r * t / s, div_ne_zero (mul_ne_zero abelianHeightsDef_526 t0) s0, funext fun i => by simp only [Pi.smul_apply, smul_eq_mul]; field_simp⟩
theorem mvpoly_poly_exists_of_ideal_prime_lem {W E s t a l : ℂ} {n : ℕ} (k : W ^ w = a * E) (e : s = t ^ w * a) :
    E * (s * l ^ w) ^ (n * w + 1) = ((s * l ^ w) ^ n * (t * W * l)) ^ w := by
  rw [mul_pow _ (t * W * l), mul_pow _ l, mul_pow t, k, ← mul_assoc _ a, ← e, pow_succ, pow_mul]
  ring
theorem polynomial_rings_ne_zero_lem_216 (a : ComplexAnalyticNs58) {y : a.Y} {f : Fin (a.n + 1) → a.H} (h : a.ev y (a.deriv_dvd_lem f) ≠ 0) :
    ∃ σ : Fin (a.n + 1) → Fin (a.n + 1), a.ev y (f (σ 0) * a.deriv_dvd_lem (f ∘ σ)) ≠ 0 := by
  obtain ⟨i, k⟩ := not_forall.1 fun z : ∀ i, a.ev y (f i) = 0 => h (((a.ev y).map_det _).trans (det_eq_zero_of_column_eq_zero 0 z))
  refine ⟨Equiv.swap 0 i, ?_⟩
  rw [Equiv.swap_apply_left, show a.deriv_dvd_lem (f ∘ Equiv.swap 0 i) = _ * a.deriv_dvd_lem f from det_permute (Equiv.swap 0 i)
    (of fun i => Fin.cons (f i) fun p => a.d p (f i) : Matrix (Fin (a.n + 1)) (Fin (a.n + 1)) a.H), map_mul, map_mul, map_intCast]
  exact mul_ne_zero k (mul_ne_zero (Int.cast_ne_zero.2 (Units.ne_zero _)) h)
variable (c : ComplexAnalyticNs30 D) (Y : PolynomialRingsNs2228) (sum_le_lem_556 : IsAnalyticNormEventuallyPred) (h : MatrixLinearNs2386 D D' α β) (J : matrixLinearDef_1426 α j)
theorem mvpoly_poly_mem_lem_130 (g : SchemesCurvesNs400 D) : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).j g ^ w * (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).π g F = F ↔ ∀ y : D.X, F.1 (g • y) = D.detDef_26 (coeff_deg_sum_mem_lem g.1.1) y ^ w * F.1 y := by
  have : ∀ y : D.X, ev (g • y) ((matrix_linear_ne_zero_lem_760 c Y g).det ^ w * polynomialRingsDef_2 c Y g⁻¹ F) = D.detDef_26 (coeff_deg_sum_mem_lem g.1.1) y ^ w * F.1 y := fun y => by
    rw [map_mul, map_pow, det_eq_lem_164]; exact congrArg (_ * F.1 ·) (inv_smul_smul g y)
  exact ⟨fun e y => (congrArg (ev (g • y)) e).symm.trans (this y), fun e => ext ((MulAction.surjective g).forall.2 fun y =>
    (this y).trans (e y).symm)⟩
theorem matrix_det_exists_lem (f : Fin (c.N + 1) → submoduleMatrixDef D) (y : D.X) : ev y ((matrix_linear_eq_lem_14106 c Y sum_le_lem_556).deriv_dvd_lem f) = MatrixLinearNs806.deriv_dvd_lem c (fun i => coreArithmeticDef_1672 (f i).1) y :=
  ((ev y).map_det _).trans (congrArg det (Matrix.ext fun i => Fin.cases (core_arithmetic_eq_lem_20770 (f i).1 y.2).symm fun _ => rfl))
include h
theorem artin_galois_eq_of_matrix_lem {x} (m : x ∈ D'.X) : ∃ y : D.X, mvpoly_poly_eq_lem_4 α y.1 = x := ⟨⟨mvpoly_poly_eq_lem_4 β x, h.2.1.2 x m⟩, h.symm.matrixLinearDef_962 x⟩
theorem inj {y y' : D.X} (e : mvpoly_poly_eq_lem_4 α y.1 = mvpoly_poly_eq_lem_4 α y'.1) : y = y' := Subtype.ext ((h.matrixLinearDef_962 _).symm.trans ((congrArg _ e).trans (h.matrixLinearDef_962 _)))
theorem polynomial_rings_exists_lem_58 (p : 0 < M) : h.ConvexMeasureSitesNs M ∈ (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).Op := core_arithmetic_exists_lem_64.mvpoly_poly_exists_lem_2 h p
theorem polynomial_rings_exists_lem_816 {A} (o : A ∈ (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).Op) (M : ℕ) : ∃ N, 0 < N ∧ h.ConvexMeasureSitesNs (M * N) ≤ A :=
  let ⟨_, p, l⟩ := o; (h.mvpoly_poly_exists_lem_2 core_arithmetic_exists_lem_64 p).imp fun N k => ⟨k.1, (h.le (dvd_mul_left N M)).trans (k.2.trans l)⟩
include Y J
theorem mvpoly_poly_exists_lem_142 (m : f ∈ D'.IsNormAbsExistsPred8) (w : ℕ) : ∃ F, CoreArithmeticNs226 α j w f F := ⟨mk ((CoreArithmeticNs3660 D).mul_mem (core_arithmetic_mem_lem_1058 (Y.matrix_linear_le_lem_368 D).choose (Y.matrix_linear_le_lem_368 D').choose Y.hc Y.ce h.1 m)
  ((CoreArithmeticNs3660 D).pow_mem J.polynomial_rings_eq_lem w)), fun _ => rfl⟩
theorem polynomial_rings_iff_lem_134 (F : submoduleMatrixDef D) (w : ℕ) : ∃ f ∈ D'.IsNormAbsExistsPred8, CoreArithmeticNs226 α j w f F := ⟨_, core_arithmetic_mem_lem_1058 (Y.matrix_linear_le_lem_368 D').choose (Y.matrix_linear_le_lem_368 D).choose Y.hc Y.ce h.2.1
  ((CoreArithmeticNs3660 D).mul_mem (matrix_linear_mem_lem_1170 F) ((CoreArithmeticNs3660 D).pow_mem J.m w)), fun y => by
    simp only [h.matrixLinearDef_962, Pi.mul_apply, Pi.pow_apply, core_arithmetic_eq_lem_20770 _ y.2, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero w (J.nz _ y.2))]⟩
theorem schemes_curves_eq_lem_2 (p : CoreArithmeticNs226 α j w f F) (γ : D'.core_arithmetic_eq_of_matrix_lem_476 1) : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).j (h.lam γ) ^ w * (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).π (h.lam γ) F = F ↔
    ∀ x ∈ D'.X, f (arithmeticAction γ.1 x) = D'.detDef_26 (IsAbsPropPred2 D' γ.1) x ^ w * f x := by
  have : ∀ y : D.X, F.1 (h.lam γ • y) = D.detDef_26 (coeff_deg_sum_mem_lem (h.lam γ).1.1) y ^ w * F.1 y ↔
      f (arithmeticAction γ.1 (mvpoly_poly_eq_lem_4 α y.1)) = D'.detDef_26 (IsAbsPropPred2 D' γ.1) (mvpoly_poly_eq_lem_4 α y.1) ^ w * f (mvpoly_poly_eq_lem_4 α y.1) := fun y => by
    have e : D'.detDef_26 (coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1.1)) _ * _ = j (h.lam γ • y).1 * _ := J.IsAbsPropPred42 _ _ (core_arithmetic_eq_lem_4480 _).prime_spectrum_ideal_norm_ideal_le_lem_2 (core_arithmetic_mem_lem_410 γ.2) (h.matrix_iff_lem_50.1 rfl) _ y.2
    rw [p, p, h.core_arithmetic_eq_lem_1884, show IsAbsPropPred2 D' γ.1 = coeff_deg_sum_mem_lem (matrixMatrixDef_106 γ.1.1) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm,
      (eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2 e, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero w (J.nz _ (h.lam γ • y).2))]
    exact Eq.congr_right (by ring)
  exact (mvpoly_poly_mem_lem_130 c Y sum_le_lem_556 _).trans ⟨fun e x m => (artin_galois_eq_of_matrix_lem h m).elim fun y k => k ▸ (this y).1 (e y), fun e y => (this y).2 (e _ (h.1.2 _ y.2))⟩
theorem polynomial_rings_iff_lem_106 (m : f ∈ D'.IsNormAbsExistsPred8) (p : CoreArithmeticNs226 α j w f F) : (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).ArtinGaloisNs1316 (h.ConvexMeasureSitesNs N) w F ↔ D'.ArtinGaloisNs1316 N w f :=
  ⟨fun e => ⟨m, fun γ a => (schemes_curves_eq_lem_2 c Y sum_le_lem_556 h J p ⟨γ, MatrixLinearNs806.core_arithmetic_le_lem_6248 (one_dvd N) a⟩).1 (e _ ⟨_, a, rfl⟩)⟩,
    fun e _ ⟨γ, a, k⟩ => k ▸ (schemes_curves_eq_lem_2 c Y sum_le_lem_556 h J p γ).2 (e.2 γ a)⟩
theorem artin_galois_exists_lem_806 (C : D'.LinearRecurrenceNs6) (p : 0 < M) (d : 3 ∣ M) (wt : AbelianHeightsNs16.ConvexMeasureNs1494 D' M (C.θ M) w) : ∃ (s : ℂ) (θ : Fin (C.r M) → submoduleMatrixDef D), s ≠ 0 ∧
    (∀ y i, ev y (θ i) = C.θ M (mvpoly_poly_eq_lem_4 α y.1) i * (s * (j y)⁻¹ ^ w)) ∧ (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).MatrixLinearNs2322 (h.ConvexMeasureSitesNs M) w θ (C.𝒯 M) := by
  obtain ⟨c', -⟩ := Y.matrix_linear_le_lem_368 D'
  obtain ⟨e, t, t0, W⟩ := J.wr c c'
  obtain ⟨a, a0, matrixLinearDef_1020⟩ := ArtinGaloisNs2080.P.matrixLinearDef_1020 c' Y.a2 L.card_abs_eq_lem_4 Y.core_arithmetic_le_lem_6338 Y.abs_subset_lem Y.matrix_linear_eq_lem_12148 Y.wo Y.wz Y.sum_eq_lem_1946 Y.pc Y.hk p d wt
  have B := (C.base M p d).1
  obtain ⟨s, hs⟩ : ∃ s, s = t ^ w * a := ⟨_, rfl⟩
  have s0 : s ≠ 0 := hs ▸ mul_ne_zero (pow_ne_zero w t0) a0
  choose θ hθ using fun i => mvpoly_poly_exists_lem_142 Y h J ((CoreArithmeticNs3660 D').mul_mem (B.artin_galois_prop_lem_1672 i) ((CoreArithmeticNs3660 D').algebraMap_mem s)) w
  replace hθ : ∀ y i, ev y (θ i) = C.θ M (mvpoly_poly_eq_lem_4 α y.1) i * (s * (j y)⁻¹ ^ w) := fun y i => (hθ i y).trans (mul_assoc _ _ _)
  have convexMeasureDef_642 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have IsIntegralExistsPred : ∀ {i} {P : MvPolynomial _ ℂ}, P.IsHomogeneous i → ∀ y, aeval (fun l => ev y (θ l)) P =
      eval (C.θ M (mvpoly_poly_eq_lem_4 α y.1)) P * (s * (j y)⁻¹ ^ w) ^ i := fun k y => by simp only [hθ]; exact PolynomialRingsNs606.MatrixLinearNs68.matrix_linear_le_lem_2338 k _ _
  have wr : ∀ (I : Fin (c.N + 1) → _) y, ev y ((matrix_linear_eq_lem_14106 c Y sum_le_lem_556).deriv_dvd_lem (θ ∘ I)) = (s * (j y)⁻¹ ^ w) ^ (c.N + 1) *
      (t * MatrixLinearNs806.deriv_dvd_lem c' (fun i x => C.θ M x (I (Fin.cast e i))) (mvpoly_poly_eq_lem_4 α y.1) * (j y)⁻¹) := fun I y => by
    refine (matrix_det_exists_lem c Y sum_le_lem_556 (θ ∘ I) y).trans ((ArtinGaloisNs2080.P.det_eq_lem_24 c (F' := fun i x => s * (j x)⁻¹ ^ w * C.θ M (mvpoly_poly_eq_lem_4 α x) (I i)) (fun i x m =>
      (core_arithmetic_eq_lem_20770 _ m).trans ((hθ ⟨x, m⟩ (I i)).trans (mul_comm _ _))) y.2).trans ?_)
    exact (ArtinGaloisNs2080.P.matrix_det_card_eq_lem_2 c Y.hc Y.ce Y.cn y.2 ((CoreArithmeticNs3660 D).mul_mem ((CoreArithmeticNs3660 D).algebraMap_mem s) ((CoreArithmeticNs3660 D).pow_mem J.polynomial_rings_eq_lem w)).1 fun i =>
      (core_arithmetic_mem_lem_1058 c c' Y.hc Y.ce h.1 (B.artin_galois_prop_lem_1672 (I i))).1).trans (congrArg _ ((eq_mul_inv_iff_mul_eq₀ (J.nz _ y.2)).2
        (W (fun i x => C.θ M x (I i)) (fun i => B.artin_galois_prop_lem_1672 (I i)) _ y.2)))
  have X := fun y : D.X => h.1.2 _ y.2
  refine ⟨s, θ, s0, hθ, ⟨⟨polynomial_rings_exists_lem_58 c Y sum_le_lem_556 h p, wt.1⟩, fun i F => ⟨fun k => ?_, ?_⟩, fun y m i l => ?_, fun I => ?_, fun y => ?_⟩,
    fun A o => ?_, ?_, fun A l y y' n => ?_, fun y _ z => B.model.ne _ (X y) (funext fun i => (mul_eq_zero_iff_right (convexMeasureDef_642 y)).1
      ((hθ y i).symm.trans (congrFun z i))), fun y _ => (B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (X y)).imp fun T k => ⟨k.1, Finset.prod_ne_zero_iff.2 fun i m =>
        (hθ y i).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.1 k.2 i m) (convexMeasureDef_642 y))⟩, fun x u v z => ?_⟩
  · obtain ⟨f, m, q⟩ := polynomial_rings_iff_lem_134 Y h J F (w * i)
    obtain ⟨P, b, k⟩ := (wt.2 i f).1 ((polynomial_rings_iff_lem_106 c Y sum_le_lem_556 h J m q).1 k)
    refine ⟨_, b.C_mul (s⁻¹ ^ i), ext fun y => (q y).trans (.symm ((comp_aeval_apply θ (ev y) _).trans ((IsIntegralExistsPred (b.C_mul _) y).trans ?_)))⟩
    rw [map_mul, eval_C, k (mvpoly_poly_eq_lem_4 α y.1) (X y), mul_pow, pow_mul, mul_comm (_ ^ i), mul_assoc, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero i s0)]
  · rintro ⟨P, b, rfl⟩
    have k := (wt.2 i _).2 ⟨_, b.C_mul (s ^ i), fun _ _ => rfl⟩
    exact (polynomial_rings_iff_lem_106 c Y sum_le_lem_556 h J k.1 fun y => (comp_aeval_apply θ (ev y) P).trans ((IsIntegralExistsPred b y).trans (by rw [map_mul, eval_C]; ring))).2 k
  · exact ((congrArg₂ (· / ·) (hθ y i) (hθ y l)).trans (mul_div_mul_right _ _ (convexMeasureDef_642 y))).symm.subst (motive := (· ∈ ArtinGaloisNs1350.AlgebraicNumbers))
      (MatrixLinearNs806.CoreArithmeticNs170.matrix_linear_exists_lem_312 Y.a2 Y.abs_subset_lem Y.matrix_linear_eq_lem_12148 C p d (core_arithmetic_eq_lem_13768 Y h.prime_spectrum_ideal_norm_ideal_le_lem_2 m) i l)
  · obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrixLinearDef_1020 fun i => I (Fin.cast e i)
    obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap ArtinGaloisNs1350.AlgebraicNumbers ℂ).2 fun x (m : x ∈ Q.coeffs) =>
      let ⟨ν, _, k⟩ := mem_coeffs_iff.1 m; ⟨⟨_, mem_algebraicClosure_iff.2 (core_arithmetic_exists_lem_182 ν)⟩, k.symm⟩
    rw [e] at witt_subspace_eq_lem_336
    refine ⟨Q, witt_subspace_eq_lem_336.of_map (algebraMap ArtinGaloisNs1350.AlgebraicNumbers ℂ).injective, ext fun y => (map_pow (ev y) _ w).trans ((congrArg (· ^ w) (wr I y)).trans
      (.symm ((comp_aeval_apply θ (ev y) _).trans ((IsIntegralExistsPred witt_subspace_eq_lem_336 y).trans ?_))))⟩
    exact mvpoly_poly_exists_of_ideal_prime_lem (matrix_linear_ne_zero_lem_334 (mvpoly_poly_eq_lem_4 α y.1) (X y)) hs
  · obtain ⟨I, k⟩ := (Y.wz D' M _ _ _ p d B c' _ (X y)).2
    exact (polynomial_rings_ne_zero_lem_216 (matrix_linear_eq_lem_14106 c Y sum_le_lem_556) (f := θ ∘ I ∘ Fin.cast e.symm) ((wr _ y).trans_ne (mul_ne_zero (pow_ne_zero _ (convexMeasureDef_642 y)) (mul_ne_zero
      (mul_ne_zero t0 k) (inv_ne_zero (J.nz _ y.2)))))).elim fun σ k => ⟨(I ∘ Fin.cast e.symm) ∘ σ, k⟩
  · obtain ⟨N, q, l⟩ := polynomial_rings_exists_lem_816 c Y sum_le_lem_556 h o 1
    have := ((Y.primeDef_258 D').1 _ (mul_pos one_pos q)).2
    have := Subgroup.finiteIndex_of_le (Subgroup.map_le_iff_le_comap.1 l)
    exact (Subgroup.relIndex_comap _ h.lam _).symm.trans_ne Subgroup.FiniteIndex.index_ne_zero
  · rintro _ ⟨γ, m, rfl⟩ y k
    rw [show γ = 1 from Subtype.ext (Y.deriv_eq_of_has_deriv_lem D' γ (MatrixLinearNs806.core_arithmetic_le_lem_6248 d m) _ (X y) ((h.core_arithmetic_eq_lem_1884 γ y).symm.trans (congrArg (mvpoly_poly_eq_lem_4 α ·.1) k)))]
    exact h.lam.map_one
  · obtain ⟨b, -, mvpolyPolyIdealDef_138⟩ := Y.mvpolyPolyIdealDef_138 D' ((Subgroup.comap h.lam A).map (D'.core_arithmetic_eq_of_matrix_lem_476 1).subtype) (Subgroup.map_subtype_le _)
    obtain ⟨f, ⟨k, u⟩, f1, linear_recurrence_eq_lem_96⟩ := mvpolyPolyIdealDef_138 _ (X y') {mvpoly_poly_eq_lem_4 α y.1} (Set.singleton_subset_iff.2 (X y)) (Set.finite_singleton _) (by
      rintro ⟨_, ⟨γ, m, rfl⟩, _, rfl, z⟩
      exact n _ m (inj h (z.trans (h.core_arithmetic_eq_lem_1884 γ y).symm)))
    obtain ⟨F, q⟩ := mvpoly_poly_exists_lem_142 Y h J (b ⟨k, u⟩) k
    refine ⟨k, F, fun g m => ?_, (q y').trans_ne (mul_ne_zero f1 (pow_ne_zero k (inv_ne_zero (J.nz _ y'.2)))),
      (q y).trans (mul_eq_zero_of_left (linear_recurrence_eq_lem_96 _ rfl) _)⟩
    obtain ⟨γ, -, rfl⟩ := l m
    exact (schemes_curves_eq_lem_2 c Y sum_le_lem_556 h J q γ).2 (u.2.1 γ ⟨γ, m, rfl⟩)
  obtain ⟨τ, m, k⟩ := B.model.image x u v fun k P b n => z k P b fun y _ => (IsIntegralExistsPred b y).trans (mul_eq_zero_of_left (n _ (X y)) _)
  obtain ⟨y, rfl⟩ := artin_galois_eq_of_matrix_lem h m
  have := polynomial_rings_eq_lem_5364 k (convexMeasureDef_642 y) one_ne_zero
  simp only [mul_one, ← hθ] at this
  exact ⟨y, trivial, this⟩
theorem mvpoly_poly_exists_lem_2 (C : D'.LinearRecurrenceNs6) (A) (o : A ∈ (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).Op) : (∃ Γ ≤ A, ∃ (w r : ℕ) (θ : Fin r → submoduleMatrixDef D), (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).ComplexAnalyticNs18 Γ w θ) ∧
    ∀ w (f : Option (Fin (c.N + 1)) → submoduleMatrixDef D), (∀ o, (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).ArtinGaloisNs1316 A w (f o)) →
      ∃ (i : ℕ) (P : MvPolynomial _ ℂ), P ≠ 0 ∧ P.IsHomogeneous i ∧ aeval f P = 0 := by
  obtain ⟨N, q, l⟩ := polynomial_rings_exists_lem_816 c Y sum_le_lem_556 h o 3
  have p := mul_pos three_pos q
  have B := (C.base _ p (dvd_mul_right 3 N)).1
  obtain ⟨w, wt⟩ := B.full
  obtain ⟨_, θ, -, -, m⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C p (dvd_mul_right 3 N) wt
  refine ⟨⟨_, l, w, _, θ, m.toComplexAnalyticNs18⟩, fun w F k => ?_⟩
  choose f f1 f2 using fun o => polynomial_rings_iff_lem_134 Y h J (F o) w
  obtain ⟨c', -⟩ := Y.matrix_linear_le_lem_368 D'
  obtain ⟨P, P0, z⟩ := MatrixLinearNs806.ComplexAnalyticNs158.rel Y.sl Y.du p (dvd_mul_right 3 N) ((Y.wz D' _ _ _ _ p (dvd_mul_right 3 N) B c' _ mvpoly_poly_coeff_le_lem_62).1.symm.trans
    (Nat.succ.inj (J.wr c c').1)) fun o => (polynomial_rings_iff_lem_106 c Y sum_le_lem_556 h J (f1 o) (f2 o)).1 fun g m => k o g (l m)
  obtain ⟨i, -, n⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((sum_homogeneousComponent P).trans_ne P0)
  refine ⟨i, _, n, homogeneousComponent_isHomogeneous i P, ext fun y => (comp_aeval_apply F (ev y) _).trans ((PolynomialRingsNs606.MatrixLinearNs68.co _ P i).symm.trans
    (congrArg (·.coeff i) (Polynomial.funext (q := 0) fun s => (comp_aeval_apply _ (Polynomial.aeval s) P).trans (.trans
      (congrArg (aeval · P) (funext fun o => ?_)) ((z _ (h.1.2 _ y.2) (s * (j y)⁻¹ ^ w)).trans Polynomial.eval_zero.symm)))))⟩
  rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm, mul_assoc, mul_comm _ (f o _)]
  exact congrArg _ (f2 o y)
theorem core_arithmetic_eq_lem_2488 (C : D'.LinearRecurrenceNs6) (p : 0 < M) (d : 3 ∣ M) {σ x x' u} (m : C.SchemesCurvesNs244 σ x x' u) :
    (matrix_linear_eq_lem_14106 c Y sum_le_lem_556).MatrixLinearNs2044 σ (fun N => h.ConvexMeasureSitesNs (M * N)) fun N (y y' : D.X) => C.IsMatrixLinearExistsPred124 σ u (M * N) (mvpoly_poly_eq_lem_4 α y.1) (mvpoly_poly_eq_lem_4 α y'.1) := by
  obtain ⟨⟨u', -, m', core_arithmetic_iff_lem_206⟩, -, -, val_fld_1812⟩ := MatrixLinearNs806.matrix_abs_lt_lem_2 D' (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' u m
  have t : ∀ {σ x x' u}, C.SchemesCurvesNs244 σ x x' u → ∀ N, 0 < N → ∀ y : D.X, ∃ y' : D.X, C.IsMatrixLinearExistsPred124 σ u (M * N) (mvpoly_poly_eq_lem_4 α y.1) (mvpoly_poly_eq_lem_4 α y'.1) :=
    fun m N q y => by
      obtain ⟨z, v, k⟩ := ((C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m).choose_spec.2 _ (h.1.2 _ y.2)).1
      obtain ⟨y', rfl⟩ := artin_galois_eq_of_matrix_lem h (C.wf _ _ _ _ k.1).2.1
      exact ⟨y', v, k⟩
  have cm : ∀ {σ v} {y y' : D.X}, C.SchemesCurvesNs244 σ (mvpoly_poly_eq_lem_4 α y.1) (mvpoly_poly_eq_lem_4 α y'.1) v → D.CombinatoricsGraphNs366 y → D.CombinatoricsGraphNs366 y' := fun {_ _ _ y'} k a =>
    (h.matrixLinearDef_962 y'.1).subst (motive := D.CombinatoricsGraphNs366) (core_arithmetic_eq_lem_13768 Y h.symm.prime_spectrum_ideal_norm_ideal_le_lem_2 (Y.matrix_linear_eq_lem_12148 D' C _ _ _ _ k (core_arithmetic_eq_lem_13768 Y h.prime_spectrum_ideal_norm_ideal_le_lem_2 a)).1)
  refine ⟨fun A o => polynomial_rings_exists_lem_816 c Y sum_le_lem_556 h o M, fun N q => ⟨t m N q, fun y' => (t m' N q y').imp fun y => (core_arithmetic_iff_lem_206 _ (mul_pos p q) _ _).2,
    fun y y' k => ⟨⟨cm k.choose_spec.1, cm (C.inv _ _ _ _ k.choose_spec.1).choose_spec.1⟩, fun L l =>
      (val_fld_1812 _ _ _ (mul_pos p q) (d.mul_right N) k).1 _ (mul_dvd_mul_left M l)⟩⟩, fun N q => ?_⟩
  obtain ⟨w, wt⟩ := (C.base _ (mul_pos p q) (d.mul_right N)).1.full
  obtain ⟨s, θ, s0, e, b⟩ := artin_galois_exists_lem_806 c Y sum_le_lem_556 h J C (mul_pos p q) (d.mul_right N) wt
  obtain ⟨B, constantZero, k⟩ := C.lin _ _ _ _ _ (mul_pos p q) (d.mul_right N) m
  refine ⟨w, _, θ, B, b.toComplexAnalyticNs18, constantZero, fun (y y' : D.X) ⟨v, a⟩ => ?_⟩
  have convexMeasureDef_642 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  have := polynomial_rings_eq_lem_5364 ((k (mvpoly_poly_eq_lem_4 α y.1) (h.1.2 _ y.2)).2 _ v a.1 a.2) ((map_ne_zero σ).2 (convexMeasureDef_642 y)) (convexMeasureDef_642 y')
  simp only [← map_mul, mulVec, dotProduct, Finset.sum_mul, mul_assoc _ (C.θ _ _ _), ← e] at this
  exact this

end PureShimura.MatrixLinearNs14.G
