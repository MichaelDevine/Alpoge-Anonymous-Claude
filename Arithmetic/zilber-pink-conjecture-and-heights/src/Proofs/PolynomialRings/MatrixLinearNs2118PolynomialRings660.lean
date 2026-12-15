import Proofs.MatrixLinear.MatrixLinearNs2118MvpolyPolyCoeff
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
import Proofs.PolynomialRings.MatrixLinearNs2118PolynomialRingsNs258
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
local instance (priority := 500) PureShimuraBounds.CoreArithmeticNs3752.val_fld_1870 {Sₜ h_step_hyp_20562} {h_step_hyp_7032 : Type} {h_step_hyp_61862 : h_step_hyp_7032 → ℝ} {w : h_step_hyp_7032 → ℕ} {h : h_step_hyp_7032 → ℕ} {a : h_step_hyp_7032 → ℕ} {κ : h_step_hyp_7032 → ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => delta% PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.artin_galois_exists_lem_488 (w h_step_hyp_11930) (h h_step_hyp_11930) (a h_step_hyp_11930) (κ h_step_hyp_11930)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.MatrixLinearNs1132 h_step_hyp_61862 fun h_step_hyp_11930 => PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.artin_galois_exists_lem_488 (w h_step_hyp_11930) (h h_step_hyp_11930) (a h_step_hyp_11930) (κ h_step_hyp_11930)) h_step_hyp_20562 := h_step_hyp_44006
local instance PureShimuraBounds.CoreArithmeticNs3752.val_fld_3900 {Sₜ h_step_hyp_20562} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [h_step_hyp_44006 : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (delta% PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.artin_galois_exists_lem_488 w h a κ)) h_step_hyp_20562] : PureShimuraBounds.CoreArithmeticNs3752.AbelianHeightsNs314 Sₜ (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 (PureShimura.MatrixLinearNs1676.MatrixLinearNs2118.artin_galois_exists_lem_488 w h a κ)) h_step_hyp_20562 := h_step_hyp_44006
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
open Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs1676.MatrixLinearNs2072 MatrixLinearNs2372.CurveReduction MvPolynomial
open W (IsMvpolyPolyExistsPred54 artin_galois_iff_lem_86 coreArithmeticDef_224 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMatrixMatrixExistsPred24 WittSubspaceNs304 MatrixLinearReductionNs IsMultiplicativeSpectrumPoint SchemesCurvesNs450 norm_integral_eq_of_measurable_lem CoreArithmeticNs4008 deriv_eq_zero_lem Int CoreArithmeticNs146 CoreArithmeticNs86 CombinatoricsGraphNs186)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : IsPolynomialRingsEqPred490 D.n ℝ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem polynomial_rings_prop_lem_660 (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (IsNormAbsLtPred : PolynomialRingsNs258) (matrix_linear_prop_lem_1800 : MatrixLinearNs288) (fs : IsMatrixNormExistsPred) (matrixDetMatrixDef_20 : MatrixLinearNs2684) (core_arithmetic_eq_lem_9302 : MatrixLinearNs1258) (low : MatrixLinearNs1018) (prop_fld_372 : MatrixLinearNs1680)
    (norm_sum_exists_of_card_lem : IsDiffContNormExistsPred) : MatrixLinearNs2130 := fun η val_fld_3528 D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := IsNormAbsLtPred D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := matrix_linear_prop_lem_1800 n, matrixDetMatrixDef_20 D₀ C.matrix_linear_eq_lem_14106.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, h_step_hyp_20200, _, -, h5⟩ := core_arithmetic_eq_lem_9302 D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, prop_fld_372 η val_fld_3528 D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + h_step_hyp_20200)) ^ n + 1 := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  obtain ⟨a₂, p2⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  obtain ⟨a₃, core_arithmetic_ne_zero_lem_70⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => artin_galois_exists_lem_488 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_hyp_20200)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * artin_galois_exists_lem_488 ((W + 3) ^ c₁) (W ^ (c₄ + h_step_hyp_20200)) (W ^ a₁) W := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by unfold artin_galois_exists_lem_488; pb
  obtain ⟨a₄, matrix_linear_le_lem_512⟩ : PureShimuraBounds.CoreArithmeticNs3752.PolynomialRingsNs1260 fun W => (W + 2 * W ^ a₃) ^ (c₃ + h_step_hyp_20200 + 1) := .convexMeasureDef_16 <| show PolynomialRingsNs1260 _ from by pb
  beta_reduce at p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512
  refine ⟨a₄ + h_step_hyp_20200, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have CoreArithmeticNs2740 : 2 ≤ S := by omega
  have witt_subspace_eq_lem_336 := (matrix_linear_le_lem_512 S CoreArithmeticNs2740).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ h_step_hyp_20200))
  have core_arithmetic_exists_lem_182 : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + h_step_hyp_20200 + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (witt_subspace_eq_lem_336.trans hB))
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have ir := complex_analytic_eq_zero_of_mvpoly_poly_lem_12 core_arithmetic_le_lem_6338 D
  haveI := matrix_linear_prop_of_mvpoly_poly_lem_2 ir
  obtain ⟨w, r, polynomial_rings_lt_lem_158, abelianHeightsDef_260, z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace abelianHeightsDef_260 : w ≤ (S + 3) ^ c₁ := abelianHeightsDef_260.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ) (h : ∀ i, CoreArithmeticStepNs2 D Γ 1 w (σ · i)), ArtinGaloisNs636 (matrixDef_724 D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl polynomial_rings_lt_lem_158 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    refine ⟨fun x => A *ᵥ z x, fun i => core_arithmetic_iff_lem_556.2 ⟨artin_galois_lt_of_sum_lem Finset.univ fun j => (CoreArithmeticNs3660 D).smul_mem (matrix_linear_mem_lem_1776 j).1 (A i j), fun γ q y m => ?_⟩,
      tac_step_4 L.1 polynomial_rings_lt_lem_158 _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ w • z y from funext fun j => (matrix_linear_mem_lem_1776 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := matrix_linear_exists_lem_866 s
  have en := he ▸ finrank_submodule_le_lem_8.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have linear_recurrence_eq_lem_476 : ∀ x c, x ≤ S → c ≤ c₄ + h_step_hyp_20200 → x ^ c ≤ w * S ^ (c₄ + h_step_hyp_20200) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ polynomial_rings_lt_lem_158))
  obtain ⟨u₀, ⟨u1, y₁, core_arithmetic_le_lem_1694, y2⟩, -, wittMvpolyPolyDef_84⟩ := h4 D ι X t s hn b E B _ (linear_recurrence_eq_lem_476 _ _ (by omega) (by omega))
  replace u1 : CoreArithmeticStepNs2 D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : ArtinGaloisNs1316 (matrixDef_724 D Γ) (MatrixLinearNs1090 D Γ (coreArithmeticDef_224 ι y₀) t η B (B ^ (a₄ + h_step_hyp_20200))) (convexMeasureDef_652 D t B) (mk u1) (w * S ^ (c₄ + h_step_hyp_20200)) (S ^ a₃) := {
    mul := matrix_linear_mem_lem_504
    res := matrix_linear_mem_lem_1474 L.1
    mem := ⟨matrix_linear_mem_lem_710 u1, fun z => y2 (congrArg (abs_mem_lem_212 ⟨y₁, core_arithmetic_le_lem_1694⟩) z)⟩
    core_arithmetic_eq_lem_9302 := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := matrix_linear_exists_lem_40 L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (core_arithmetic_exists_lem_182 _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    prop_fld_372 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + h_step_hyp_20200) + (w * S ^ (c₄ + h_step_hyp_20200) + j))).1
      obtain ⟨z, matrix_linear_mem_lem_1776, -⟩ := lin_indep_eq_lem_52 L.1 (Module.finBasis ℂ (matrixDef_724 D Γ (w * S ^ (c₄ + h_step_hyp_20200) + (w * S ^ (c₄ + h_step_hyp_20200) + j))))
      choose g' g1 g2 using m
      have IsMvpolyPolyCardExistsPred10 : ∀ x, ∃ (C : ℝ) (g'' : CoreArithmeticNs1898 D), C ≠ 0 ∧ (WittSubspaceNs580 D (coreArithmeticDef_224 ι y₀) t η Γ B (B ^ h_step_hyp_20200) _ g'' ∧ IsMatrixLinearLePred70 D t B _ g'' 1) ∧
          matrix_linear_iff_lem_120 D t B g'' = (C : ℂ) • (convexMeasureDef_652 D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : SchemesCurvesNs922 D B (t p.1) p.2) =>
          (wittMvpolyPolyDef_84 Γ Y j _ 0 _ _ L m (matrix_linear_eq_lem_4432 (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have idealDef_134 := matrix_linear_eq_lem_13000 (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨matrix_linear_prop_lem_1260 (matrix_linear_eq_lem_1892 idealDef_134 matrix_linear_le_lem_686 ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (core_arithmetic_exists_lem_182 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [norm_eq_lem_242, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← core_arithmetic_eq_lem_5260 cn (L.1 v1) a.1 ((idealDef_134.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (core_arithmetic_mem_lem_44 (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using IsMvpolyPolyCardExistsPred10
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := linear_recurrence_eq_lem_476 1 0 (by omega) (by omega); omega)
        (linear_recurrence_eq_lem_476 _ _ (by omega) (by omega)) (core_arithmetic_exists_lem_182 _ _ (by omega) (by omega)) matrix_linear_mem_lem_1776 polynomial_rings_eq_lem_4406
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (mvpoly_poly_eq_lem_1986 x)))
      simp only [mul_smul, ← polynomial_rings_eq_lem_3516, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418⟩ := mvpoly_poly_ne_zero_lem_80 G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S CoreArithmeticNs2740))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul abelianHeightsDef_260 (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 abelianHeightsDef_260))))).trans (p2 S CoreArithmeticNs2740)
      have : k ≤ S := by omega
      unfold artin_galois_exists_lem_488
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (core_arithmetic_ne_zero_lem_70 S CoreArithmeticNs2740))
  obtain ⟨φ, f2, rfl⟩ := matrix_linear_exists_lem_40 L.1 matrix_linear_le_lem_1950
  obtain ⟨p, linear_recurrence_eq_lem_228, matrix_linear_eq_lem_9940⟩ := matrix_linear_exists_lem_40 L.1 (G.ev r2)
  have p0 : mk linear_recurrence_eq_lem_228 ≠ 0 := fun z => matrix_linear_le_lem_238 (G.ind _ _ r2 (matrix_linear_eq_lem_9940.trans z))
  obtain ⟨u, linear_recurrence_eq_lem_836, matrix_linear_eq_lem_662⟩ := mvpoly_poly_ne_zero_lem_320 norm_sum_exists_of_card_lem cn c ir L.1 (fun i => (core_arithmetic_iff_lem_556.1 (hσ i)).1) prop_fld_2136 polynomial_rings_lt_lem_158 f2 linear_recurrence_eq_lem_228
    (fun y m => (congrArg (abs_mem_lem_212 ⟨y, m⟩) matrix_linear_eq_lem_9940).symm.trans (RingHom.congr_fun (matrix_linear_eq_lem_12834 hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (abs_mem_lem_212 ⟨y, m⟩).toRingHom prop_fld_1418
      rwa [Polynomial.hom_eval₂, matrix_linear_eq_lem_12834, map_zero, map_pow] at this
  obtain ⟨v, linear_recurrence_eq_lem_360, matrix_linear_eq_lem_8308⟩ := matrix_linear_exists_lem_40 L.1 (G.mul H.mem.1 (matrix_linear_mem_lem_710 linear_recurrence_eq_lem_228))
  refine ⟨u, _, v, linear_recurrence_eq_lem_836, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans witt_subspace_eq_lem_336)),
    ⟨linear_recurrence_eq_lem_360, by_contra fun z => mul_ne_zero H.mem.2 p0 (matrix_linear_eq_lem_8308.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have core_arithmetic_eq_lem_18972 : u₀ y * p y = v y := congrArg (abs_mem_lem_212 ⟨y, a.1⟩) matrix_linear_eq_lem_8308
  have h_eq_hyp_5750 : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (matrix_linear_eq_lem_9940 ▸ val_fld_864) ⟨(i, l, y), m, a⟩
  rw [← core_arithmetic_eq_lem_18972]
  linear_combination -h_eq_hyp_5750 - u₀ y * matrix_linear_eq_lem_662 y a.1
end PureShimura.MatrixLinearNs1676.MatrixLinearNs2118
