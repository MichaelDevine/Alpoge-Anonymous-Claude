import Proofs.CoreArithmetic.YMatrixEqZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.Y
open Matrix K A MvPowerSeries IsLocalRing
open CoreArithmeticNs2402 (polynomial_rings_prop_lem_392 linear_recurrence_eq_lem_872 det_eq_of_matrix_lem_126 linear_recurrence_eq_lem_954 linear_recurrence_eq_lem_854 IsCoreArithmeticEqPred1214 matrix_linear_le_lem_816 det_eq_lem sum_iff_lem_76 linear_recurrence_eq_lem_474)
open CoreArithmeticNs3984 hiding polynomial_rings_eq_lem_7404
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem ComplexAnalyticNs64)
variable {D : PolynomialRingsNs280} {𝒞 : D.LinearRecurrenceNs6} {p N : ℕ} [Fact p.Prime] {e : ConvexMeasureNs1330 D 𝒞 p} {P Q P' Q' : ArtinGaloisNs1088 e} {r : PolynomialRingsNs1660 e.toLoc} {Λ : MatrixLinearNs1452.ArtinGaloisFramesNs e.l}
theorem IsMvpolyPolyCardExistsPred10 {g : CoreArithmeticNs1920 e.s.N ℂ} {T : CoreArithmeticNs1920 e.s.N e.w.V} (q : IsNormLePred22 e T = (p : ℂ) ^ N • g) (i j) : e.v.ν (g i j) ≤ p ^ N := by
  have := matrix_linear_ne_zero_lem_16 (T i j)
  rwa [show (T i j : ℂ) = p ^ N * g i j from congrFun₂ q i j, map_mul, map_pow, e.v.hp.2, inv_pow,
    inv_mul_le_iff₀ (pow_pos (Nat.cast_pos.2 (combinatorics_graph_prop_lem_2 (p := p)).pos) _), mul_one] at this
theorem matrix_linear_exists_of_poly_lem {n : ℕ} (n0 : 0 < n) : ∃ t : e.w.V, t ^ n = p ∧ t ≠ 0 ∧ e.v.ν t < 1 ∧ e.v.ν t = (p : ℝ) ^ (-1 / n : ℝ) ∧
    ∀ d < n, (p : ℝ)⁻¹ < e.v.ν t ^ d := by
  obtain ⟨t, q⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ) n0
  have u : e.v.ν t ^ n = (p : ℝ)⁻¹ := by rw [← map_pow, q, e.v.hp.2]
  have l : e.v.ν t < 1 := (pow_lt_one_iff_of_nonneg (e.v.ν.nonneg t) n0.ne').1 (u ▸ submoduleAbsDef_2 (e := e.toLoc))
  have z : t ≠ 0 := fun z => (combinatorics_graph_prop_lem_2 (p := p)).ne_zero (Nat.cast_eq_zero.1 (by rw [← q, z, zero_pow n0.ne']))
  refine ⟨⟨t, (e.matrixDetDef_36 t).2 l.le⟩, Subtype.ext (by simpa using q), fun w => z (congrArg Subtype.val w), l, ?_,
    fun d c => u ▸ pow_lt_pow_right_of_lt_one₀ (e.v.ν.pos z) l c⟩
  rw [div_eq_mul_inv, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_neg_one, ← u, Real.pow_rpow_inv_natCast (e.v.ν.nonneg t) n0.ne']
theorem matrix_linear_prop_of_matrix_lem (E : SchemesCurvesNs264 e) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) {matrix_linear_eq_lem_308 : IsIdealExistsPred44} (core_arithmetic_eq_lem_9548 : MatrixLinearStruct158 matrix_linear_eq_lem_308 e.toLoc) {matrix_linear_eq_lem_3976 : IsIdealCoprimeIffPred2} (fd : IsPrimePropPred36 matrix_linear_eq_lem_3976 e) {core_arithmetic_exists_of_coprime_lem_16 : IsCoprimeExistsPred12} (rc : IsPrimePropPred36 core_arithmetic_exists_of_coprime_lem_16 e) {ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2}
    (sum_le_lem_556 : IsPrimePropPred36 ArtinGaloisNs2444 e) {matrix_linear_eq_lem_6374 : IsInjMemPred2} (core_arithmetic_ne_zero_lem_632 : IsPrimePropPred36 matrix_linear_eq_lem_6374 e) {matrixDef_160 : IsCoreArithmeticEqZeroPred38} (nb : MatrixLinearStruct158 matrixDef_160 e.toLoc) (core_arithmetic_le_lem_4224 : PureShimura.E.ArtinGaloisNs452 D) (ψ : IsInjAbsLePred4 e) (𝔟 : MatrixLinearNs2008 r N)
    (st : 𝔟.AbelianHeightsNs16 P' Q') (polynomialRingsDef_192 : P'.a ∈ matrix_linear_exists_lem_1216 D p 3) (h_eq_hyp_6208 : Q'.a ∈ matrix_linear_exists_lem_1216 D p 3) (Δ : ArtinGaloisNs88 Λ P) (Δ' : ArtinGaloisNs88 Λ Q) (h_eq_hyp_1870 : PolynomialRingsNs6 P P') (core_arithmetic_le_lem_4244 : PolynomialRingsNs6 Q Q')
    (pr : Pair p e.H e.μ Λ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N)) (h_step_hyp_8330 : CoreArithmeticNs1482 (2 * N) Λ (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N))
    {ξ : MatrixLinearNs1250 Δ.m e.W →+* MatrixLinearNs1250 1 e.W} {val_fld_48 : MatrixLinearNs1250 Δ'.m e.W →+* MatrixLinearNs1250 1 e.W} {κ κ'} (a : IsArtinGaloisNeZeroPred6 e.H Λ κ) (a' : IsArtinGaloisNeZeroPred6 e.H Λ κ') (f' : CoreArithmeticNs3732 e.H e.μ κ')
    (h_step_hyp_34286 : CoreArithmeticNs1482 0 Λ κ) (h_step_hyp_50494 : CoreArithmeticNs1482 0 Λ κ') (m : TensorLiouvilleNs16 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp ξ))
    (m' : TensorLiouvilleNs16 (Ideal.span {(p : e.W)}) constantCoeff (constantCoeff.comp val_fld_48)) (t : IsIdealPrimeValExistsPred2 Δ.c r P' 𝔟.h 𝔟.G (ξ.comp Δ.F) (κ * Δ.k.map ξ))
    (t' : IsIdealPrimeValExistsPred2 Δ'.c r Q' (e.mvpolyPolyMvpolyDef_246 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (val_fld_48.comp Δ'.F) (κ' * Δ'.k.map val_fld_48)) {j n : ℕ}
    (core_arithmetic_eq_lem_16174 : r.ArtinGaloisNs2818 Λ j (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N)) (l : 2 * j < n) (mono : Monotone r.A) (mem : ∀ d s, r.ι s ∈ r.A d) {u π : r.A (2 * j)}
    (hu : u.1 = p * r.τ⁻¹.1 ^ (2 * j)) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : MatrixLinearNs1610 p (Ideal.span {u}) π)
    (convexMeasureDef_152 : ∀ t : e.w.V, e.v.ν t.1 < 1 → (p : ℝ)⁻¹ < e.v.ν t.1 ^ (2 * j) → ∃ ev, r.PolynomialRingsNs1928 (2 * j) t ev) :
    ∃ U U' ev matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g, Δ.ArtinGaloisNs2186 (p ^ (-1 / n : ℝ)) U ev 1 ∧ Δ'.ArtinGaloisNs2186 (p ^ (-1 / n : ℝ)) U' matrix_linear_ne_zero_of_mvpoly_poly_lem_16 g ∧ CombinatoricsGraphNs820 (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N) := by
  have h3 := E.core_arithmetic_eq_lem_106
  obtain ⟨s, s1, s0, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_exists_of_poly_lem (e := e) (Nat.zero_lt_of_lt l)
  obtain ⟨ev, v⟩ := convexMeasureDef_152 s s2 (witt_subspace_eq_lem_3180 _ l)
  rw [← witt_subspace_eq_lem_2272]
  have sp : s ∣ p := s1 ▸ dvd_pow_self s (Nat.zero_lt_of_lt l).ne'
  have matrix_linear_le_lem_2338 : s ∈ maximalIdeal e.w.V := (e.w.V.valuation_lt_one_iff _).2 (e.toLoc.core_arithmetic_le_lem_36.2 s2)
  obtain ⟨i, hi⟩ : ∃ i : MatrixLinearNs1250 1 e.W →+* r.A (2 * j), (r.A (2 * j)).subtype.comp i = r.ι := ⟨r.ι.codRestrict _ (mem _), rfl⟩
  have core_arithmetic_iff_lem_206 : ∀ x, i x = ⟨r.ι x, mem _ x⟩ := fun x => Subtype.ext (RingHom.congr_fun hi x)
  have iX : ∀ b, ev (i (X b)) = s := fun b => by
    rw [Subsingleton.elim b 0, core_arithmetic_iff_lem_206, ← v.2.2.2 (r.tensorPower.2.2 ▸ mem _ _)]; exact congrArg ev (Subtype.ext r.tensorPower.2.2.symm)
  have iC : (ev.comp i).comp C = e.ι := RingHom.ext fun x => (congrArg ev (core_arithmetic_iff_lem_206 _)).trans (v.2.2.1 x _)
  have n : TensorLiouvilleNs16 (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i) := sum_ne_zero_of_abs_lem mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E) iC.symm (fun b => by simp)
    fun b => (iX b).symm ▸ Ideal.mem_span_singleton_self s
  have h_step_hyp_26452 : IsIdealExistsPred36 (ev.comp i) := ⟨fun b => (iX b).symm ▸ matrix_linear_le_lem_2338, e.K.subtype, iC.symm ▸ rfl⟩
  have val_fld_1798 : π.1 * r.τ.1 ^ j = p := by rw [hπ, mul_assoc, ← mul_pow, Units.inv_mul, one_pow, mul_one]
  have n' : ev π ∈ Ideal.span {s} := Ideal.mem_span_singleton.2 ((mul_dvd_mul_iff_right (pow_ne_zero j s0)).1 (by
    rw [← pow_succ', ← iX 0, ← map_pow ev _ j, ← map_mul, show π * i (X 0) ^ j = p from Subtype.ext (by
      rw [core_arithmetic_iff_lem_206]; exact (congrArg (π.1 * · ^ j) r.tensorPower.2.2.symm).trans val_fld_1798),
      map_natCast, iX, ← s1]
    exact pow_dvd_pow s (by omega)))
  have polynomial_rings_eq_of_matrix_lem_166 : ∀ {P : ArtinGaloisNs1088 e} (Δ : ArtinGaloisNs88 Λ P), Δ.c ∈ e.𝒜 3 ∧ IsArtinGaloisNeZeroPred6 e.H ⊤ Δ.k := fun Δ =>
    ⟨Δ.combinatoricsGraphDef_256.2.elim fun _ w => w.2.1, Δ.iso.1, fun _ _ _ => trivial⟩
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := id core_arithmetic_eq_lem_16174
  obtain ⟨h_step_hyp_36140, Y, finrankDef_12, ty, fl⟩ := ideal_exists_lem_8 (E.K Λ) Δ'.ok.1 pd (i.comp val_fld_48) (Z := fun b => ⟨_, mono (by omega) (matrix_linear_mem_lem_616 b)⟩) (polynomial_rings_prop_lem_392 a' i) (IsCoreArithmeticEqPred1214 f' i)
    (fun b w => matrix_linear_mem_lem_1776 b fun z => w (Subtype.ext (by simp [z]))) (Γ := (abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N).map i) fun b b' w => Subtype.ext ((by
      rw [Matrix.map_mul, ((E.K Λ).tac_step_4 _ _ pd.2.2.1 pd.2.2.2.1).linear_recurrence_eq_lem_504]
      convert matrix_linear_ne_zero_lem_38
      · exact funext fun b => (mul_assoc π.1 _ _).symm.trans (congrArg (· * Z b) val_fld_1798)
      · rw [← hi]; rfl : CoreArithmeticNs3732 e.H e.μ (Matrix.map (_ * _) (r.A (2 * j)).subtype)) b b' w)
  obtain ⟨core_arithmetic_le_lem_1694, y2, -⟩ := ((E.K Λ).ty _ _ _ Δ'.ok.1 _ _ _ _ _ pd finrankDef_12).2 Y ty
  have ty' := pull (E.K Λ) Δ'.ok.1 (E.K ⊤) (IsAnalyticLtPred (polynomial_rings_eq_of_matrix_lem_166 Δ').1) (polynomial_rings_eq_of_matrix_lem_166 Δ').2 (core_arithmetic_eq_lem_16642 E nb Δ' _) pd finrankDef_12 ty
  have lv := fun M q U U' F F' => artinGaloisDef_40 (M := M) E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 fd rc sum_le_lem_556 core_arithmetic_ne_zero_lem_632 ψ 𝔟 q st polynomialRingsDef_192 h_eq_hyp_6208 (polynomial_rings_eq_of_matrix_lem_166 Δ).1 (polynomial_rings_eq_of_matrix_lem_166 Δ').1 ⟨⟨core_arithmetic_eq_lem_2152 pr.wn.1, core_arithmetic_eq_lem_2152 pr.wn.2⟩, core_arithmetic_eq_lem_18060 pr.up, pr.polynomialRingsDef_124⟩
    t t' ⟨Z, fun b w => ⟨(matrix_linear_mem_lem_1776 b w).1, trivial⟩, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ le_rfl hi hu hπ pd (fun w => finrankDef_12 (Δ'.F w)) (fun _ => witt_subspace_eq_lem_2896 ty' _ _)
      (U := U) (U' := U') (F := F) (F' := F') (s := s) (ev := ev)
  obtain ⟨Γ', h_step_hyp_12478⟩ := pr.up.2.1
  generalize abelianHeightsDef_598 r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  obtain ⟨g₀, matrixLinearDef_936, q0⟩ := (h_step_hyp_8330.mul h_step_hyp_34286) _ h_step_hyp_26452
  obtain ⟨g₂, g2, core_arithmetic_exists_lem_182⟩ := h_step_hyp_50494 _ h_step_hyp_26452
  rw [pow_zero, one_smul] at core_arithmetic_exists_lem_182
  have g1 := mul_mem (mul_mem (core_arithmetic_mem_of_ideal_lem_4 E (polynomial_rings_prop_lem_392 core_arithmetic_le_lem_1694 ev) fun b b' => (Ideal.span_singleton_le_iff_mem _).2 matrix_linear_le_lem_2338 (by
    obtain ⟨w, z⟩ := Ideal.mem_span_singleton'.1 (y2 b b')
    rw [← prod_eq_lem_6 ev, ← Matrix.map_sub _ (map_sub ev), map_apply, ← z, map_mul]
    exact Ideal.mul_mem_left _ _ n')) (matrix_eq_lem_292 e.hH.1 g2).1) matrixLinearDef_936
  have witt_subspace_eq_lem_336 : IsNormLePred22 e ((Y * (κ'.map i)⁻¹ * (Γ * κ).map i).map ev) = (p : ℂ) ^ (2 * N) • (IsNormLePred22 e (Y.map ev) * g₂⁻¹ * g₀) := by
    rw [Matrix.map_mul, Matrix.map_mul, map_mul, map_mul, ← Matrix.mul_smul, ← core_arithmetic_exists_lem_182, sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a' i))]
    exact congrArg₂ (_ * · * ·) (sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_prop_lem_392 a' i) ev)) _) q0
  generalize IsNormLePred22 e (Y.map ev) * g₂⁻¹ * g₀ = g at g1 witt_subspace_eq_lem_336
  have det_eq_lem_344 := (isUnit_iff_isUnit_det _).1 (matrix_eq_lem_292 e.hH.1 g1).2.1
  have n0 : (p : ℂ) ^ (2 * N) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (combinatorics_graph_prop_lem_2 (p := p)).ne_zero)
  have matrix_linear_ne_zero_lem_334 : IsNormLePred22 e (((κ⁻¹ * Γ').map i * (κ'.map i * Y⁻¹)).map ev) = (p : ℂ) ^ (2 * N) • g⁻¹ := by
    rw [← nonsing_inv_mul_cancel_left _ (IsNormLePred22 e _) det_eq_lem_344, ← Matrix.mul_one (_ • _), Matrix.smul_mul, ← Matrix.mul_smul]
    refine congrArg _ (smul_right_injective _ n0 ?_)
    simp only
    rw [← Matrix.smul_mul, ← witt_subspace_eq_lem_336, ← map_mul, ← Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.map _ _), ← Matrix.map_mul,
      Matrix.mul_assoc Γ, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 a), h_step_hyp_12478, matrix_eq_lem_392, prod_eq_lem_6, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 a' i)), coreArithmeticDef_72 core_arithmetic_le_lem_1694, matrix_eq_lem_392, prod_eq_lem_6, smul_smul, ← pow_add, ← two_mul]
    exact (matrix_eq_lem_392 _ _ _).trans (by rw [prod_eq_lem_6]; simp)
  have e2 : (Δ'.k.map h_step_hyp_36140)⁻¹ * Y * Δ'.k.map (i.comp val_fld_48) * ((κ' * Δ'.k.map val_fld_48)⁻¹ * Γ * (κ * Δ.k.map ξ)).map i =
      (Δ'.k.map h_step_hyp_36140)⁻¹ * (Y * (κ'.map i)⁻¹ * Γ.map i * (κ * Δ.k.map ξ).map i) := by
    simp only [Matrix.mul_inv_rev, Matrix.map_mul, Matrix.mul_assoc, sum_iff_lem_76 (det_eq_of_matrix_lem_126 a'), sum_iff_lem_76 (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_eq_of_matrix_lem_166 Δ').2 val_fld_48))]
    rw [show (Δ'.k.map val_fld_48).map i = Δ'.k.map (i.comp val_fld_48) from rfl, mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_eq_of_matrix_lem_166 Δ').2 _))]
  rw [e2] at lv
  have pm : e.ι p ∈ Ideal.span {s} := map_natCast e.ι p ▸ Ideal.mem_span_singleton.2 sp
  have n₂ : TensorLiouvilleNs16 (Ideal.span {s}) (e.ι.comp (constantCoeff.comp val_fld_48)) (ev.comp h_step_hyp_36140) := matrixDerivCoeffDef_2 (fun w => n (val_fld_48 w)) (matrix_det_deriv_eq_lem_10 ev finrankDef_12 n')
  have c1 := core_arithmetic_le_of_ideal_lem E s2 sp (ε := ev.comp (i.comp ξ)) (matrixDerivCoeffDef_2 (matrix_det_deriv_eq_lem_10 e.ι m pm) fun w => n (ξ w))
  have c2 := core_arithmetic_le_of_ideal_lem E s2 sp (matrixDerivCoeffDef_2 (matrix_det_deriv_eq_lem_10 e.ι m' pm) n₂)
  obtain ⟨⟨_, -, -, f1, -⟩, E₀, h_eq_hyp_7248, w₀⟩ := t
  obtain ⟨E₁, o₁, w₁⟩ := t'.2
  obtain ⟨U, r1, u1⟩ := schemes_curves_exists_lem_166 h3 (P := P') (matrix_linear_exists_lem_586 (polynomial_rings_eq_of_matrix_lem_166 Δ).1 (by rw [← w₀]; exact matrix_eq_lem_1000) polynomialRingsDef_192 h_eq_hyp_7248) (x' := ev.comp (i.comp (ξ.comp Δ.F)))
    (schemes_curves_iff_lem_26.1 (ideal_lt_lem s2 fun w => n (ξ (Δ.F w)))) (1 * IsNormLePred22 e (Δ.k.map (ev.comp (i.comp ξ))))
  obtain ⟨U', r2, core_arithmetic_eq_lem_20322⟩ := schemes_curves_exists_lem_166 h3 (P := Q') (matrix_linear_exists_lem_586 (polynomial_rings_eq_of_matrix_lem_166 Δ').1 (by rw [← w₁]; exact matrix_eq_lem_1000) h_eq_hyp_6208 o₁) (x' := ev.comp (h_step_hyp_36140.comp Δ'.F))
    (schemes_curves_iff_lem_26.1 (ideal_lt_lem s2 fun w => n₂ (Δ'.F w))) (g⁻¹ * IsNormLePred22 e (Δ'.k.map (ev.comp h_step_hyp_36140)))
  obtain ⟨y, b, F, e1, linear_recurrence_eq_lem_486, matrix_linear_le_lem_2040⟩ := schemes_curves_exists_lem_172 u1
  obtain ⟨y', b', F', h_step_hyp_50370, linear_recurrence_eq_lem_500, polynomial_rings_le_lem_1078⟩ := schemes_curves_exists_lem_172 core_arithmetic_eq_lem_20322
  replace lv := fun M q => lv M q _ _ _ _ (matrix_linear_le_lem_816 (det_eq_lem (IsCoreArithmeticEqPred1214 Δ'.iso.2.1 _) (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_eq_of_matrix_lem_166 Δ').2 _))) (matrix_linear_le_lem_816 fl (IsCoreArithmeticEqPred1214 f1 i))) v n n'
    (artin_galois_eq_of_prime_lem_52 r1 e1) (artin_galois_eq_of_prime_lem_52 r2 h_step_hyp_50370) linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078
  obtain ⟨α, hk, wittSubspaceDef_750, -, w⟩ := lv 1 (Nat.coprime_one_left p)
  refine ⟨_, _, _, _, g⁻¹, ⟨matrix_linear_le_lem_1102 h3 h_eq_hyp_1870 (artin_galois_eq_of_prime_lem_52 r1 e1), c1.1, c1.2, s2, one_mem _, matrix_linear_iff_lem_538 u1 e1⟩,
    ⟨matrix_linear_le_lem_1102 h3 core_arithmetic_le_lem_4244 (artin_galois_eq_of_prime_lem_52 r2 h_step_hyp_50370), c2.1, c2.2, s2, (matrix_eq_lem_292 e.hH.1 g1).1, matrix_linear_iff_lem_538 core_arithmetic_eq_lem_20322 h_step_hyp_50370⟩, ⟨α, hk, wittSubspaceDef_750, matrix_linear_mem_of_coprime_lem h3 fun M _ q => ?_,
      smul_right_injective _ n0 ?_⟩, fun b b' => ⟨IsMvpolyPolyCardExistsPred10 matrix_linear_ne_zero_lem_334 b b', (nonsing_inv_nonsing_inv _ det_eq_lem_344).symm ▸ IsMvpolyPolyCardExistsPred10 witt_subspace_eq_lem_336 b b'⟩⟩
  · obtain ⟨β, -, -, cg, w'⟩ := lv M q
    rw [matrix_eq_zero_lem_160 core_arithmetic_le_lem_4224 (Δ'.c.fr _ _ _ polynomial_rings_le_lem_1078).2.1 (smul_right_injective _ n0 (w.trans w'.symm))]
    exact matrix_eq_lem_450 (matrix_linear_eq_lem_3248 (mul_dvd_mul_left 3 (dvd_pow_self M two_ne_zero)) cg)
  simp only
  rw [Matrix.mul_assoc, ← Matrix.mul_smul, w, Matrix.map_mul (L := κ), ← Matrix.mul_assoc _ (κ.map i), Matrix.mul_assoc _ (Γ.map i),
    ← Matrix.map_mul (L := Γ), ← Matrix.mul_assoc, Matrix.mul_assoc g⁻¹, ← map_mul,
    show Δ'.k.map (ev.comp h_step_hyp_36140) = (Δ'.k.map h_step_hyp_36140).map ev from rfl, ← Matrix.map_mul,
    mul_nonsing_inv_cancel_left _ _ (det_eq_of_matrix_lem_126 (polynomial_rings_prop_lem_392 (polynomial_rings_eq_of_matrix_lem_166 Δ').2 _)), Matrix.map_mul, map_mul, witt_subspace_eq_lem_336, Matrix.smul_mul, Matrix.mul_smul,
    nonsing_inv_mul_cancel_left _ _ det_eq_lem_344, Matrix.smul_mul, Matrix.one_mul]
  rfl
theorem core_arithmetic_prop_lem_416 (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : IsArtinGaloisExistsPred504) (mvpolyPolyIdealDef_138 : IsIdealPrimeExistsPred12) (matrix_linear_eq_lem_308 : IsIdealExistsPred44) (matrixDef_160 : IsCoreArithmeticEqZeroPred38)
    (IsMvpolyPolyIdealExistsPred70 : IsCoreArithmeticIffPred100) (abs_ne_zero_of_mvpoly_poly_lem_22 : IsMvpolyPolyHasDerivEventuallyPred2) (den : IsCoreArithmeticExistsPred418) (witt_subspace_eq_lem_1904 : IsIdealMonoExistsPred2) (artin_galois_exists_lem_806 : IsArtinGaloisExistsPred554) (matrix_linear_eq_lem_3976 : IsIdealCoprimeIffPred2) (matrix_linear_eq_lem_6374 : IsInjMemPred2) (core_arithmetic_exists_of_coprime_lem_16 : IsCoprimeExistsPred12) (ArtinGaloisNs2444 : IsIdealCoprimeExistsPred2) (polynomial_rings_eq_lem_5700 : IsArtinGaloisExistsPred218)
    (core_arithmetic_eq_lem_11432 : IsCoreArithmeticEqPred754) : IsCoreArithmeticExistsPred290 := fun D 𝒞 g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c0, -, abs_ne_zero_of_mvpoly_poly_lem_22⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 g.toPolynomialRingsNs1658
  obtain ⟨c1, -, den⟩ := den c0 g.toPolynomialRingsNs1658
  obtain ⟨c2, -, E⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, norm_sum_eq_lem_28⟩ := core_arithmetic_eq_lem_1400 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, core_arithmetic_eq_lem_9548⟩ := matrix_linear_eq_lem_308 _ _ g.H g.hH.1
  obtain ⟨combinatoricsGraphDef_290, -, nb⟩ := matrixDef_160 _ _ g.H g.hH.1
  obtain ⟨polynomial_rings_prop_lem_1164, -, IsMvpolyPolyIdealExistsPred70⟩ := IsMvpolyPolyIdealExistsPred70 _ _ g.H g.hH.1
  obtain ⟨matrix_linear_prop_lem_1382, -, witt_subspace_eq_lem_1904⟩ := witt_subspace_eq_lem_1904 g.toPolynomialRingsNs1658
  obtain ⟨matrix_linear_prop_lem_1058, -, fd⟩ := matrix_linear_eq_lem_3976 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12148, -, core_arithmetic_ne_zero_lem_632⟩ := matrix_linear_eq_lem_6374 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_deriv_coeff_eq_lem, -, rc⟩ := core_arithmetic_exists_of_coprime_lem_16 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨IsCoreArithmeticLtPred24, -, sum_le_lem_556⟩ := ArtinGaloisNs2444 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨cd, -, polynomial_rings_eq_lem_5700⟩ := polynomial_rings_eq_lem_5700 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨ce, -, core_arithmetic_eq_lem_11432⟩ := core_arithmetic_eq_lem_11432 D 𝒞 g IsCoreArithmeticExistsPred526
  obtain ⟨c, hc⟩ : ∃ c, c = c0 + c1 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + matrix_linear_eq_lem_12148 + matrix_deriv_coeff_eq_lem + IsCoreArithmeticLtPred24 + cd + ce + 1 := ⟨_, rfl⟩
  refine ⟨c, by omega, ?_⟩
  rintro p _ e rfl l r ψ N P h b h' Q Λ Δ Δ' m ⟨𝔞, P₁, Q₁, n1, polynomial_rings_not_lem_24, ⟨h₂, mQ⟩, sl, st⟩ x x'
  replace E := E p e rfl (by omega)
  obtain ⟨IsMatrixSumEqPred2, norm_sum_eq_lem_28⟩ := norm_sum_eq_lem_28 p e rfl (by omega)
  replace IsMatrixSumEqPred2 := fun P Q n => (IsMatrixSumEqPred2 P Q n).1
  replace core_arithmetic_eq_lem_9548 : MatrixLinearStruct158 matrix_linear_eq_lem_308 e.toLoc := fun Λ => core_arithmetic_eq_lem_9548 Λ p e.μ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)
  replace nb : MatrixLinearStruct158 matrixDef_160 e.toLoc := fun Λ => nb Λ p e.μ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)
  replace IsMvpolyPolyIdealExistsPred70 := IsMvpolyPolyIdealExistsPred70 Λ p e.μ combinatorics_graph_prop_lem_2 (by omega) (CoreArithmeticNs3984.core_arithmetic_le_lem_4040 e.toPolynomialRingsNs1658)
  obtain ⟨⟨k₁, linear_recurrence_eq_lem_486, -, m1⟩, ⟨k₂, linear_recurrence_eq_lem_500, -, log_sum_prod_exists_lem⟩, -⟩ := id st
  obtain ⟨rfl, s1⟩ := ((norm_sum_eq_lem_28 _ _ _ m).2.2.2.2.1 _ _ _ m1).1 n1
  obtain ⟨-, s2⟩ := ((norm_sum_eq_lem_28 _ _ _ log_sum_prod_exists_lem).2.2.2.2.1 _ _ _ mQ).1 polynomial_rings_not_lem_24
  obtain ⟨a1, -, a3⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 p e.toLoc rfl (by omega) r Λ 𝔞.b
  obtain ⟨k₃, linear_recurrence_eq_lem_320, _, w'⟩ := a1 h' x'
  obtain ⟨-, witt_subspace_eq_lem_2272, w⟩ := combinatoricsGraphDef_256 E mvpolyPolyIdealDef_138 IsMatrixSumEqPred2 Δ m
  have witt_subspace_eq_lem_3180 : e.CoreArithmeticNs2776 𝔞.h' (h' * k₃) := core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1120 sl) ⟨k₃, MatrixLinearNs1452.matrix_linear_le_lem_906 le_top linear_recurrence_eq_lem_320, rfl⟩
  obtain ⟨G, G', Γ, matrixLinearDef_1582, d1, d2⟩ := a3 N _ _ _ _ x w w' (matrix_linear_le_lem_4 E 𝔞.ok (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1120 witt_subspace_eq_lem_2272) s1) (core_arithmetic_eq_lem_1120 ⟨k₁, linear_recurrence_eq_lem_486, rfl⟩)) witt_subspace_eq_lem_3180)
  obtain ⟨j, core_arithmetic_eq_lem_16174, norm_exists_lem_166⟩ := den p e.toLoc rfl (by omega) r Λ N _ _ _ _ _ _ matrixLinearDef_1582
  obtain ⟨_, _, γ, w, w', q, contDef_6, ar, -⟩ := id matrixLinearDef_1582
  obtain ⟨pr, rfl, rfl, -⟩ := (IsMvpolyPolyIdealExistsPred70 _ _ N _ _ _ E.convexMeasureDef_8 contDef_6).2.2 1 _ _ _ _ r.tensorPower.1 ar
  have val_fld_4360 := (IsMvpolyPolyIdealExistsPred70 _ _ N _ _ _ (mvpolyPolyIdealDef_138 p 1 _ _ combinatorics_graph_prop_lem_2 E.convexMeasureDef_8 (ideal_mem_lem_64 E)).2.2.1 pr).1
  have w₃ := matrix_abs_eq_lem_44 (N := N) (core_arithmetic_mem_lem_1124 x) w'
  rw [complexAnalyticDef_6 _ (abs_eq_lem_1032 (mvpoly_poly_eq_lem_10 mvpolyPolyIdealDef_138 combinatorics_graph_prop_lem_2 r.tensorPower.1) N)] at w₃
  obtain ⟨ξ, κ, P', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352, t⟩ := ideal_exists_lem_82 (r := r) E mvpolyPolyIdealDef_138 nb core_arithmetic_eq_lem_9548 IsMatrixSumEqPred2 Δ m witt_subspace_eq_lem_2272 pr.wn.1 w
  obtain ⟨val_fld_48, κ', Q', f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, matrix_linear_eq_zero_lem_944, t'⟩ := ideal_exists_lem_82 (r := r) E mvpolyPolyIdealDef_138 nb core_arithmetic_eq_lem_9548 IsMatrixSumEqPred2 Δ' mQ
    (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1958 (core_arithmetic_eq_lem_1120 s2) (core_arithmetic_eq_lem_1120 ⟨k₂, linear_recurrence_eq_lem_500, rfl⟩)) (abs_eq_lem_1258 witt_subspace_eq_lem_3180)) val_fld_4360.wn.2 w₃
  obtain ⟨𝔟, e1, e2, matrix_linear_eq_lem_9940, st'⟩ := polynomial_rings_eq_lem_5700 p e rfl (by omega) r ψ N 𝔞 _ _ P' Q' _ _ _ st (E.trans (IsMatrixSumEqPred2 _ _ n1) core_arithmetic_le_lem_4402) (E.trans polynomial_rings_not_lem_24 linear_recurrence_eq_lem_360) val_fld_2352
    (core_arithmetic_eq_lem_3812 w') witt_subspace_eq_lem_3180 matrix_linear_eq_zero_lem_944
  obtain ⟨mono, mem, -, ad⟩ := witt_subspace_eq_lem_1904 p e.toLoc rfl (by omega) r
  obtain ⟨u, π, hu, hπ, pd, convexMeasureDef_152, -⟩ := ad (2 * j) j le_rfl
  obtain ⟨_, _, _, _, β, -, a2, -, -, -, -, a7⟩ := ar
  have h_step_hyp_8330 := (artin_galois_eq_lem_2994 E mvpolyPolyIdealDef_138 (a2 β (by simp)).1 (by rw [(a2 β (by simp)).2, map_one]; exact one_mem _)).mul (matrix_eq_lem_718 (N := N) (γ := γ)
    (mul_mem (matrix_eq_lem_292 e.hH.1 w'.1).1 w.1) (by rw [← Matrix.mul_smul, ← q, nonsing_inv_mul_cancel_left _ _ (det_eq_lem_344 w'.1)]; rfl))
  rw [← a7, zero_add] at h_step_hyp_8330
  have := matrix_linear_prop_of_matrix_lem (matrix_linear_eq_lem_3976 := matrix_linear_eq_lem_3976) (core_arithmetic_exists_of_coprime_lem_16 := core_arithmetic_exists_of_coprime_lem_16) (ArtinGaloisNs2444 := ArtinGaloisNs2444) (matrix_linear_eq_lem_6374 := matrix_linear_eq_lem_6374) (n := c * p ^ (N + 1)) E mvpolyPolyIdealDef_138 core_arithmetic_eq_lem_9548 (fd p e rfl (by omega))
    (rc p e rfl (by omega)) (sum_le_lem_556 p e rfl (by omega)) (core_arithmetic_ne_zero_lem_632 p e rfl (by omega)) nb (artin_galois_exists_lem_806 D _ IsCoreArithmeticExistsPred526 e.matrix_linear_mem_of_mvpoly_poly_lem_134).1 ψ ⟨_, _, _, _, _, _, core_arithmetic_eq_lem_17804 matrixLinearDef_1582⟩
    (core_arithmetic_eq_lem_11432 p e rfl (by omega) r ψ N 𝔟 _ _ _ e1 e2 matrix_linear_eq_lem_9940 st') val_fld_2500 linear_recurrence_iff_lem_14 Δ Δ' core_arithmetic_le_lem_4402.1 linear_recurrence_eq_lem_360.1 val_fld_4360 ((core_arithmetic_eq_lem_11038 E mvpolyPolyIdealDef_138 (core_arithmetic_mem_lem_1124 x) pr.wn.1 w).abelianHeightsDef_598 r.tensorPower.1 h_step_hyp_8330)
    mvpoly_poly_eq_lem_1986 f1 f2 polynomial_rings_eq_lem_3516 linear_recurrence_eq_lem_228 polynomial_rings_exists_lem_690 linear_recurrence_eq_lem_836 t t' core_arithmetic_eq_lem_16174 (by
      have := norm_exists_lem_166 d1 d2
      have : c1 * p ^ N < c * p ^ N := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (combinatorics_graph_prop_lem_2 (p := p)).pos N)
      have := Nat.mul_le_mul_left (c * p ^ N) (combinatorics_graph_prop_lem_2 (p := p)).two_le
      rw [pow_succ, ← mul_assoc]; omega) mono mem hu hπ pd convexMeasureDef_152
  rwa [Nat.cast_mul, Nat.cast_pow] at this

end PureShimura.CoreArithmeticNs1734.Y
