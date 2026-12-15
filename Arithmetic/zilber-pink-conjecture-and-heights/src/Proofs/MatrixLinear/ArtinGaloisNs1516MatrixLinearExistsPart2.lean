import Proofs.MatrixLinear.ArtinGaloisNs1516SubmoduleExpNorm
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.ComplexAnalyticNs76CoreArithmeticNs816
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.MatrixLinear.ArtinGaloisNs1516MatrixLinearMem
import Proofs.CoreArithmetic.MatrixLinearNs2072CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_1644 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.e2 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_2122 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {n : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 (n h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_822 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.e2 n)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_4562 {Sₜ h_step_hyp_20562} {n : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.CoreArithmeticNs3740.U.complexAnalyticDef_42 n)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.A PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 Submodule
open MatrixLinearNs826.MatrixLinearNs1796 (LinearRecurrenceNs142 matrix_linear_mem_lem_1022 core_arithmetic_prop_of_tendsto_lem_2 derivDef_58)
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 CoreArithmeticNs4008 ConvexMeasureGenNs)
open N.A (CoreArithmeticNs2378 SchemesCurvesNs156 matrix_linear_le_lem_2160)
open N.CoreArithmeticNs3758 (abs_ne_zero_lem_140 polynomial_rings_eq_lem_48 ideal_eq_lem_78)
open NormedSpace (exp)
open scoped N.CoreArithmeticNs3758
theorem matrix_linear_exists_lem_156 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (w : MatrixLinearNs1074) (h : MatrixLinearNs1016) {D₀ H₀ : PolynomialRingsNs280} {t₀ φ₀ h_eq_hyp_6376 c₀ q} (Y : MatrixLinearNs2718 D₀ H₀ t₀ φ₀ h_eq_hyp_6376 c₀ q) (tt : t₀ * t₀ = 1)
    (s₀ : IsPolynomialRingsNeZeroPred D₀) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 D₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 t₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 H₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 φ₀).core_arithmetic_eq_lem_264 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n))))) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 34) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun k => ∀ W D ι l, ConvexMeasureSitesNs2 n W D → IsMatrixPrimeNormExistsPred4 D₀ D ι W W → MatrixLinearNs312 ι l t₀ → ∃ H φ ψ ι',
      MatrixLinearNs1928 n (W ^ k) D H l φ ψ (submoduleMatrixMatrixDef_2 ι *ᵥ c₀) q ∧ φ * ι' = ι * φ₀ ∧ IsMatrixPrimeNormExistsPred4 H₀ H ι' (W ^ k) (W ^ k) := by
  by_cases h₀ : ∀ ω ∈ IsMvpolyPolyExistsPred54 D₀, ω * t₀ = t₀ * ω
  swap
  · exact ⟨0, fun W D ι l _ b x => (h₀ (x.polynomialRingsDef_124 b s₀)).elim⟩
  obtain ⟨⟨h_eq_hyp_7444, h_step_hyp_35124⟩, ⟨M, d₀⟩, ⟨R, z⟩, h_step_hyp_11930⟩ := PureShimuraBounds.W.ComplexAnalyticNs76.core_arithmetic_mem_lem_2 Y tt s₀
  obtain ⟨⟨c1, e1⟩, ⟨c2, e2⟩, ⟨matrix_linear_eq_lem_12938, h⟩, combinatoricsGraphDef_634, w⟩ := h_step_hyp_11930 _ (.inl rfl) h₀, h_step_hyp_11930 _ (.inr rfl) Y.poly_coeff_mem_of_mvpoly_lem, matrix_linear_exists_lem_960 h n, matrix_linear_exists_lem_1356 w n
  obtain ⟨i, h_step_hyp_20562, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ : ∃ i : ℕ, PureShimuraBounds.CoreArithmeticNs3752.ArtinGaloisNs1958 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) (3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R))))) (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 i) 0 ∧
    (q ≤ i ∧ q⁻¹ ≤ i) ∧ 3 * c1 + 3 * c2 + 1 + M + (1 + 1 + (n + R)) ≤ i :=
    ⟨max (max ⌈q⌉₊ ⌈q⁻¹⌉₊) _, .polynomial_rings_prop_lem_664 le_rfl, ⟨Nat.ceil_le.1 (by omega), Nat.ceil_le.1 (by omega)⟩, le_max_right _ _⟩
  refine ⟨i * ((3 + (matrix_linear_eq_lem_12938 + 1) * (combinatoricsGraphDef_634 + 1)) * (n * n + n + 1)), fun W D ι l o b xl => ?_⟩
  have t := o.2.2.2
  obtain ⟨⟨l', a1, a2, a3⟩, π, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := e1 D ι W W b, e2 D ι W W b
  obtain rfl := MatrixLinearNs312.eq b xl ⟨a1, a2⟩ rfl
  obtain ⟨H, φ, ψ, rfl, f1, d1, sat, hm, sumDef_200, IsAbsExistsPred156⟩ := core_arithmetic_exists_lem_28 Y tt b xl ⟨p1, p2⟩ core_arithmetic_le_lem_6338 sp
  obtain ⟨Λ, e, complexAnalyticDef_134⟩ := coreArithmeticDef_1202 Y tt s₀ o.2.1 b xl ⟨p1, p2⟩ f1 hm sumDef_200 IsAbsExistsPred156
  have u : ∀ c, (W + 2) ^ c ≤ W ^ (3 * c) := matrix_linear_le_lem_1514 (b := 0) t le_rfl W.zero_le
  have IsSumEqZeroPred24 : (i : ℚ) ≤ (W ^ i : ℕ) := Nat.cast_le.2 (submoduleExpNormDef t le_rfl)
  have dl := matrix_linear_eq_lem_4126 a3 ((u _).trans (matrix_linear_exists_lem_740 (j := i) t (by omega)))
  have dp := matrix_linear_eq_lem_4126 (sat _ _ _ core_arithmetic_ne_zero_lem_70) ((u _).trans (matrix_linear_exists_lem_740 (j := i) t (by omega)))
  have matrixDetMatrixDef_20 := matrix_linear_eq_lem_4126 (sat _ _ _ (e ▸ combinatorics_graph_eq_lem_24 b.1 d₀)) (((Nat.mul_le_mul_left W (submoduleExpNormDef t le_rfl)).trans_eq (pow_succ' W M).symm).trans
    (matrix_linear_exists_lem_740 (j := i) t (by omega)))
  have complexAnalyticDef_38 := (inv_le_iff_one_le_mul₀ Y.q0).1 (core_arithmetic_le_lem_4728.2.trans IsSumEqZeroPred24)
  have submoduleDef_176 : submoduleMatrixMatrixDef_2 ι *ᵥ c₀ ∈ span ℝ (PolynomialRingsNs988 D l (W ^ i)) := (span_le (p := comap (submoduleMatrixMatrixDef_2 ι).mulVecLin (span ℝ (PolynomialRingsNs988 D l (W ^ i))))).2 (by
    rintro _ ⟨⟨a, rfl⟩, a1, a2⟩
    obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, d⟩ := matrix_linear_exists_lem_808 b.1
    have a3 := matrix_linear_mem_lem_1152 tt b xl a1
    have m := Y.convex_measure_mem_lem_12 matrix_linear_mem_lem_1022
    have v := matrix_linear_eq_lem_10268 s₀ o.2.1 b (submoduleMatrixMatrixDef_2 φ₀ *ᵥ H₀.y₀ + c₀) (card_iff_lem_18 a)
    have m' := (matrix_linear_le_lem_368 (b.2.2.2.1 _ m.1)).complex_analytic_le_lem_20 (submoduleMatrixMatrixDef_2 ι *ᵥ card_iff_lem_18 a)
    rw [matrix_linear_eq_zero_lem_976, matrix_linear_eq_zero_lem_976, matrix_linear_le_lem_390 (v := card_iff_lem_18 a) (a1.2 _ m.2)] at v
    change submoduleMatrixMatrixDef_2 ι *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ∈ span ℝ _
    refine (smul_mem_iff _ (Nat.cast_ne_zero.2 linear_recurrence_eq_lem_476.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(d a).imp fun z e => (congrArg matrix_linear_prop_of_prime_lem_26 e).trans
      ((matrix_linear_exists_of_matrix_lem_18 _ _).trans (congrArg₂ _ (Rat.cast_natCast k) (matrix_eq_lem_1592 ι _).symm)), smul_mem _ _ a3, ?_⟩)
    refine ((matrix_linear_le_lem_390 ((smul_mem _ (k : ℝ) a3).2 _ ((matrix_linear_eq_of_matrix_lem_550 xl.1 _).trans (congrArg _ m.2)))).symm.trans (matrix_linear_le_lem_2160 _ _)).trans_le ?_
    rw [Nat.cast_pow]
    exact (artin_galois_le_lem_212 o.IsCoreArithmeticEqPred2 (combinatorics_graph_le_lem_3122 o.IsCoreArithmeticEqPred2 k.cast_nonneg ((Nat.cast_le.2 linear_recurrence_eq_lem_486).trans_eq (pow_one _).symm)) ((le_mul_of_one_le_left m'
      (Nat.one_le_cast.2 (polynomial_rings_exists_of_coeff_lem_6 s₀))).trans (v.trans_le ((mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg _)).trans
      (artin_galois_le_lem_212 o.IsCoreArithmeticEqPred2 (matrix_linear_le_lem_1394 o.1 o.IsCoreArithmeticEqPred2) (matrix_linear_le_lem_1394 le_rfl o.IsCoreArithmeticEqPred2) R.cast_nonneg)))) m').trans (computable_le_lem_16 o.IsCoreArithmeticEqPred2 (by omega))) z
  replace o := o.mono (Nat.le_self_pow (by omega : i ≠ 0) W)
  replace IsSumEqZeroPred24 := core_arithmetic_le_lem_4728.1.trans IsSumEqZeroPred24
  rw [pow_mul]
  generalize W ^ i = W at o IsSumEqZeroPred24 dl dp matrixDetMatrixDef_20 complexAnalyticDef_38 submoduleDef_176
  obtain ⟨x, m, mvpolyPolyDef_720⟩ := h W D l _ o Λ.i dl (MatrixLinearNs2718.convex_measure_mem_lem_12 Λ matrix_linear_mem_lem_1022)
  obtain ⟨P, B⟩ := w D _ x (o.mono (Nat.le_self_pow matrix_linear_eq_lem_12938.succ_ne_zero W)) mvpolyPolyDef_720
  obtain ⟨y, m', rfl⟩ := MatrixLinearNs2718.artin_galois_eq_of_matrix_lem Λ m.1 m.2
  obtain ⟨k, linear_recurrence_eq_lem_476, deriv_norm_integral_le_lem_2⟩ := MatrixLinearNs2718.deriv_norm_integral_le_lem_2 Λ dp complexAnalyticDef_38 m'
  have abelianHeightsDef_260 := Nat.le_self_pow (by omega : 3 + (matrix_linear_eq_lem_12938 + 1) * (combinatoricsGraphDef_634 + 1) ≠ 0) W
  have hn : H.n ≤ n := (Λ.S.hom.2.1.ge.trans (rank_le_height _)).trans o.1
  have supp_coeff_eq_lem_16 := (matrix_linear_eq_lem_10600 hn (o.2.2.2.trans abelianHeightsDef_260) m' fun u _ => by
    rw [Nat.cast_pow, pow_add, pow_mul, ← Nat.cast_pow W (matrix_linear_eq_lem_12938 + 1), ← smul_mem_iff _ linear_recurrence_eq_lem_476, ← MatrixLinearNs2718.matrixDef_4 Λ u]
    exact span_mono (Set.image_subset_iff.2 fun v a => by exact deriv_norm_integral_le_lem_2 _ v a) (apply_mem_span_image_of_mem_span (k • (submoduleMatrixMatrixDef_2 ψ).mulVecLin)
      (matrix_linear_le_lem_1572 B (mem_top (x := submoduleMatrixMatrixDef_2 φ *ᵥ u))))).trans
    (Nat.cast_le.2 (matrix_linear_exists_lem_740 (o.2.2.2.trans abelianHeightsDef_260) (Nat.le_succ _)))
  replace abelianHeightsDef_260 := abelianHeightsDef_260.trans (Nat.le_self_pow (n * n + n).succ_ne_zero _)
  rw [pow_mul]
  exact ⟨H, φ, ψ, _, ⟨Λ, o.mono abelianHeightsDef_260, ⟨hn, Λ.S.hom.1, supp_coeff_eq_lem_16, o.2.2.2.trans abelianHeightsDef_260⟩, d1, sat _ _, matrix_linear_eq_lem_4126 dp abelianHeightsDef_260, matrix_linear_eq_lem_4126 dl abelianHeightsDef_260,
    IsSumEqZeroPred24.trans (Nat.cast_le.2 abelianHeightsDef_260), complexAnalyticDef_38.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 abelianHeightsDef_260) Y.q0.le), matrix_linear_le_lem_1942 abelianHeightsDef_260 submoduleDef_176⟩, e,
    complexAnalyticDef_134 _ _ (matrix_linear_eq_lem_4126 matrixDetMatrixDef_20 abelianHeightsDef_260) supp_coeff_eq_lem_16⟩
theorem matrix_linear_eq_lem_11592 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (sp : MatrixLinearNs806.IsMvpolyPolyExistsPred266) (w : MatrixLinearNs1074) (z : MatrixLinearNs180) (cn : MatrixLinearNs1592) (h : MatrixLinearNs1016) : MatrixLinearNs1964 := fun D₀ t₀ H₀ φ₀ c₀ s₀ i₀ tt S n => by
  obtain ⟨q, q0, k⟩ := S.matrix_linear_mem_lem_2370
  have Y : MatrixLinearNs2718 D₀ H₀ t₀ φ₀ ((q • matrix_linear_mem_lem_2370 H₀.L ℚ)⁻¹ * (φ₀ᵀ * matrix_linear_mem_lem_2370 D₀.L ℚ)) c₀ q := ⟨S, i₀, q0, k, mul_nonsing_inv_cancel_left _ _ (by
    rw [det_smul]; exact (mul_ne_zero (pow_ne_zero _ q0.ne') (det_ne_zero_lem_14 H₀.mem)).isUnit)⟩
  have h_eq_hyp_7444 := (PureShimuraBounds.W.ComplexAnalyticNs76.core_arithmetic_mem_lem_2 Y tt s₀).1.1
  obtain ⟨⟨c1, a⟩, ⟨c2, b⟩, matrix_linear_eq_lem_12938, c⟩ := matrix_linear_exists_lem_156 core_arithmetic_le_lem_6338 sp w h Y tt s₀ n, matrix_linear_iff_lem_966 w h cn n, matrix_linear_mem_lem_1002 w z n
  refine ⟨(2 * c1 + 1) * (c2 + matrix_linear_eq_lem_12938 + 1), q, fun D ι X t B α l s o e x i f => ?_⟩
  have g := artin_galois_mem_lem_486 i.2.1
  have t2 := Nat.le_self_pow two_ne_zero (X + B + 2)
  have e' := matrix_linear_dvd_lem_50 (W := (X + B + 2) ^ 2) e i.1 g i.2.2 (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega)
  have xl : MatrixLinearNs312 (α * ι) l t₀ := ⟨by rw [← Matrix.mul_assoc, f, Matrix.mul_assoc, (x 0).1, Matrix.mul_assoc], fun ω v =>
    (tensor_liouville_prop_lem_2.1 i.1.1).mul_right_cancel (by
      rw [mul_assoc, f, ← mul_assoc, g ω v, mul_assoc, (x 0).2 ω v, ← mul_assoc, ← f, mul_assoc, mul_assoc, g ω v])⟩
  obtain ⟨H, φ, ψ, ι', I, p, r⟩ := a _ D _ l ⟨o, s, e'.2.2.2.2.1, by omega⟩ e' xl
  rw [← pow_mul] at I r
  have u : ∀ V T, X + B + 2 ≤ V → T ≤ V → (X + B + 2) ^ (2 * c1) ≤ V ^ (2 * c1 + 1) ∧ T ≤ V ^ (2 * c1 + 1) ∧
      ∀ j ≤ c2 + matrix_linear_eq_lem_12938 + 1, (V ^ (2 * c1 + 1)) ^ j ≤ V ^ ((2 * c1 + 1) * (c2 + matrix_linear_eq_lem_12938 + 1)) := fun V T v v' =>
    ⟨(Nat.pow_le_pow_left v _).trans (matrix_linear_exists_lem_740 (by omega) (by omega)), v'.trans (Nat.le_self_pow (by omega) V), fun j l =>
      (pow_mul _ _ _).ge.trans (matrix_linear_exists_lem_740 (by omega) (Nat.mul_le_mul_left _ l))⟩
  have u0 := (u _ _ le_rfl le_rfl).1.trans ((pow_one _).ge.trans ((u _ _ le_rfl le_rfl).2.2 1 (by omega)))
  refine ⟨H, φ, ι', I.L.S, I.d1, p, ⟨matrix_linear_eq_lem_4126 r.1 u0, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1.trans (Nat.cast_le.2 u0), r.2.2.2.2.2⟩,
    I.L.k, I.L.i, (matrix_linear_eq_lem_3180 Y tt e' xl).1, matrix_linear_eq_lem_4126 I.dl u0, fun Γ V v => ?_, fun y m T => ?_⟩
  · obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := u (X + V + B + 2) V (by omega) (by omega)
    obtain ⟨Γ', v', k⟩ := b _ D H l φ ψ _ q Γ (I.mono u1) ⟨v.1, v.2.1, v.2.2.trans core_arithmetic_eq_lem_20322⟩
    exact ⟨Γ', ⟨v'.1, v'.2.1, v'.2.2.trans (wittMvpolyPolyDef_84 _ (by omega))⟩, fun γ m e => (I.tensor_liouville_le_lem_2 (v.1 m) e).imp fun _ a =>
      ⟨a.2, (matrix_linear_eq_lem_6006 _ _).trans (I.matrix_linear_eq_zero_lem_1428 (v.1 m) e)⟩, k⟩
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := u (X + B + T + 2) T (by omega) (by omega)
  exact (c _ D H l φ ψ _ q (I.mono u1) y m).imp (fun a s => abelian_heights_le_lem_1046 (a (abelian_heights_le_lem_1046 s core_arithmetic_eq_lem_20322)) (wittMvpolyPolyDef_84 _ (by omega)))
    fun a s => abelian_heights_le_lem_1046 (a (abelian_heights_le_lem_1046 s core_arithmetic_eq_lem_20322)) (wittMvpolyPolyDef_84 _ (by omega))
end PureShimura.MatrixLinearNs1676.ArtinGaloisNs1516
