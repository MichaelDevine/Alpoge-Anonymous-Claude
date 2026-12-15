import Proofs.MatrixLinear.CoreArithmeticNs1734LogExists10
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878 val_iff_lem_160)
theorem log_le_lem_1060 (coreArithmeticDef_2748 h_coeff_hyp_84 c₀ : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 coreArithmeticDef_2748).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 h_coeff_hyp_84).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 c₀))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun d => ∀ (X : ℝ) (r N B : ℕ), 2 ≤ X → ((B + 2 : ℕ) : ℝ) ≤ X → 0 < r → 0 < N → 0 < c₀ →
    Real.log r ≤ X ^ coreArithmeticDef_2748 → N ≤ (B + 2) ^ h_coeff_hyp_84 → Le X (Real.log (r * N * c₀ : ℕ)) d :=
  ⟨_, fun X r N B hX hB abelianHeightsDef_526 n0 c0 hr hN => ((Le.add (i := coreArithmeticDef_2748) ⟨hX, Real.log_natCast_nonneg r, hr⟩
    ((Le.polynomial_rings_exists_of_coeff_lem_6 (i := 1) ⟨hX, Nat.cast_nonneg _, by rwa [pow_one]⟩ h_coeff_hyp_84).polynomial_rings_eq_lem_2 hN)).add (Le.c hX c₀)).convexMeasureDef_16 (Real.log_natCast_nonneg _) (by
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
      linarith [Real.log_le_self (N.cast_nonneg (α := ℝ)), Real.log_le_self (c₀.cast_nonneg (α := ℝ))])⟩
theorem log_le_lem_58 (r₀ h_coeff_hyp_84 matrix_linear_prop_lem_1382 combinatoricsGraphDef_290 cS : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 r₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 h_coeff_hyp_84).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 matrix_linear_prop_lem_1382).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 combinatoricsGraphDef_290).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 cS))))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun d => ∀ (Z : ℝ) (p B N m N' : ℕ), Le Z p 1 → Le Z (B + 2 : ℕ) 1 → N ≤ (B + 2) ^ h_coeff_hyp_84 →
    m ≤ p ^ combinatoricsGraphDef_290 → (N' : ℝ) ≤ (N * p + Real.log (((r₀ * N) ^ (r₀ * N * p) ^ matrix_linear_prop_lem_1382) ^ m : ℕ)) ^ cS → Le Z N' d :=
  ⟨_, fun Z p B N m N' hp hB hN hm h =>
    have n := (hB.polynomial_rings_exists_of_coeff_lem_6 h_coeff_hyp_84).polynomial_rings_eq_lem_2 hN
    have a := (Le.c hp.1 r₀).val_iff_lem_8 n
    (((n.mul hp).add (((((a.val_iff_lem_8 hp).polynomial_rings_exists_of_coeff_lem_6 matrix_linear_prop_lem_1382).val_iff_lem_8 ((hp.polynomial_rings_exists_of_coeff_lem_6 combinatoricsGraphDef_290).polynomial_rings_eq_lem_2 hm)).val_iff_lem_8 a).convexMeasureDef_16 (Real.log_natCast_nonneg _)
      (by rw [← pow_mul]; exact log_le_lem_612 _ _))).pow cS).convexMeasureDef_16 N'.cast_nonneg h⟩
theorem matrix_linear_le_lem_448 (d₀ h_coeff_hyp_84 cN mvpoly_poly_eq_lem_1628 cH abelianHeightsDef_244 h_mem_hyp_3274 cont_deriv_norm_eq_lem_4 c matrixDef_284 artinGaloisDef_92 : ℕ) : PureShimuraBounds.Y.WittSubspaceNs304 ((PureShimuraBounds.Y.CoreArithmeticNs3798 d₀).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 h_coeff_hyp_84).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 cN).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 mvpoly_poly_eq_lem_1628).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 cH).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 abelianHeightsDef_244).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 h_mem_hyp_3274).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 cont_deriv_norm_eq_lem_4).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 c).core_arithmetic_eq_lem_264 ((PureShimuraBounds.Y.CoreArithmeticNs3798 matrixDef_284).core_arithmetic_eq_lem_264 (PureShimuraBounds.Y.CoreArithmeticNs3798 artinGaloisDef_92))))))))))) (PureShimuraBounds.Y.convex_measure_le_lem_54 1) PureShimuraBounds.Y.CoreArithmeticNs3798 fun d => ∀ (Z : ℝ) (p B N N' b f : ℕ), 1 < p → Le Z p 1 → Le Z (B + 2 : ℕ) 1 →
    N ≤ (B + 2) ^ h_coeff_hyp_84 → Le Z N' d₀ → p ^ b ≤ (N' * p) ^ cN → f ≤ p ^ mvpoly_poly_eq_lem_1628 → ∀ n, n = mvpoly_poly_eq_lem_1628 * (b + 1) → ∀ N₀,
    N₀ = p ^ (2 * n) * N' * p ^ (2 * n) → Le Z ((abelianHeightsDef_244 * mvpoly_poly_eq_lem_1628 * ((2 * n * p + 2) ^ cH + 1) * p ^ (n + 1)) ^ h_mem_hyp_3274 + N₀ +
      (N₀ + 2) ^ cont_deriv_norm_eq_lem_4 * p ^ c + ((N₀ + 2) ^ cont_deriv_norm_eq_lem_4 + (c + 1) * (f * matrixDef_284)) + (N * p) ^ artinGaloisDef_92 : ℕ) d :=
  ⟨_, fun Z p B N N' b f h1 hp hB hN h' hb hf n e N₀ e' =>
    have k := Le.c hp.1
    have suppCoeffSumDef_2 : Le Z (p ^ n : ℕ) _ := (((((h'.val_iff_lem_8 hp).polynomial_rings_exists_of_coeff_lem_6 cN).polynomial_rings_eq_lem_2 hb).val_iff_lem_8 hp).polynomial_rings_exists_of_coeff_lem_6 mvpoly_poly_eq_lem_1628).polynomial_rings_eq_lem_2 (by rw [e, ← pow_succ, ← pow_mul, mul_comm])
    have p2 : Le Z (p ^ (2 * n) : ℕ) _ := (suppCoeffSumDef_2.polynomial_rings_exists_of_coeff_lem_6 2).polynomial_rings_eq_lem_2 (by rw [← pow_mul, mul_comm])
    have n0 : Le Z N₀ _ := ((p2.val_iff_lem_8 h').val_iff_lem_8 p2).polynomial_rings_eq_lem_2 e'.le
    have d := (n0.sum_le_lem_288 (k 2)).polynomial_rings_exists_of_coeff_lem_6 cont_deriv_norm_eq_lem_4
    ((((((((k abelianHeightsDef_244).val_iff_lem_8 (k mvpoly_poly_eq_lem_1628)).val_iff_lem_8 ((((((k 2).val_iff_lem_8 (suppCoeffSumDef_2.polynomial_rings_eq_lem_2 (Nat.lt_pow_self h1).le)).val_iff_lem_8 hp).sum_le_lem_288 (k 2)).polynomial_rings_exists_of_coeff_lem_6 cH).sum_le_lem_288 (k 1))).val_iff_lem_8
      ((suppCoeffSumDef_2.val_iff_lem_8 hp).polynomial_rings_eq_lem_2 (pow_succ p n).le)).polynomial_rings_exists_of_coeff_lem_6 h_mem_hyp_3274).sum_le_lem_288 n0).sum_le_lem_288 (d.val_iff_lem_8 (hp.polynomial_rings_exists_of_coeff_lem_6 c))).sum_le_lem_288
      (d.sum_le_lem_288 ((k (c + 1)).val_iff_lem_8 (((hp.polynomial_rings_exists_of_coeff_lem_6 mvpoly_poly_eq_lem_1628).polynomial_rings_eq_lem_2 hf).val_iff_lem_8 (k matrixDef_284))))).sum_le_lem_288 ((((hB.polynomial_rings_exists_of_coeff_lem_6 h_coeff_hyp_84).polynomial_rings_eq_lem_2 hN).val_iff_lem_8 hp).polynomial_rings_exists_of_coeff_lem_6 artinGaloisDef_92)⟩
theorem matrix_linear_eq_lem_5232 : IsArtinGaloisEqPred1776 := by
  rintro S ⟨env, rec, root, core_arithmetic_prop_lem_288, grp, red, sum_eq_lem_2258, base, rat, core_arithmetic_eq_lem_19560, core_arithmetic_le_lem_1400, tor, pass, polynomial_rings_eq_lem_4332, theta, -, den, ord, -, sum_iff_lem_44⟩ polynomial_rings_exists_lem_648 hb complex_analytic_eq_lem_442 IsMatrixLinearExistsPred212 small
    sum_ne_zero_of_abs_lem linear_recurrence_eq_lem_804 schemesCurvesDef_654 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564 r₀ hr h2
  obtain ⟨g, c1, ζ, matrix_linear_mem_lem_1776, env⟩ := env D IsCoreArithmeticExistsPred526
  obtain ⟨matrixDef_284, ζ', hR, matrix_linear_ne_zero_lem_38, rec⟩ := rec D IsCoreArithmeticExistsPred526
  obtain ⟨convexMeasureDef_830, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, matrix_linear_mem_lem_616, polynomialRingsDef_754⟩ := core_arithmetic_eq_lem_11154 matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
  obtain ⟨abelianHeightsDef_244, hY, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, grp⟩ := grp D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, h3, sum_eq_lem_2258⟩ := sum_eq_lem_2258 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_634, -, base⟩ := base D _ g IsCoreArithmeticExistsPred526
  obtain ⟨combinatoricsGraphDef_290, -, rat⟩ := rat D _ g IsCoreArithmeticExistsPred526
  obtain ⟨polynomial_rings_prop_lem_1164, -, core_arithmetic_eq_lem_19560⟩ := core_arithmetic_eq_lem_19560 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1382, -, core_arithmetic_le_lem_1400⟩ := core_arithmetic_le_lem_1400 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_prop_lem_1058, -, tor⟩ := tor g.toPolynomialRingsNs1658
  obtain ⟨mvpoly_poly_eq_lem_1628, hP, pass⟩ := pass D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12148, -, polynomial_rings_eq_lem_4332⟩ := polynomial_rings_eq_lem_4332 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨h_mem_hyp_3274, -, ord⟩ := ord D _ g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_le_lem_1420, -, red⟩ := red D _ g IsCoreArithmeticExistsPred526
  obtain ⟨core_arithmetic_eq_lem_17624, -, complex_analytic_eq_lem_442⟩ := complex_analytic_eq_lem_442 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨h_le_hyp_14082, -, IsMatrixLinearExistsPred212⟩ := IsMatrixLinearExistsPred212 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨cS, -, small⟩ := small schemesCurvesDef_654 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨cN, -, sum_ne_zero_of_abs_lem⟩ := sum_ne_zero_of_abs_lem D _ g IsCoreArithmeticExistsPred526
  obtain ⟨artinGaloisDef_92, -, linear_recurrence_eq_lem_804⟩ := linear_recurrence_eq_lem_804 D _ g IsCoreArithmeticExistsPred526
  obtain ⟨coreArithmeticDef_2748, polynomial_rings_exists_lem_648⟩ := polynomial_rings_exists_lem_648 D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564 g z matrix_linear_mem_lem_616
  obtain ⟨cH, hb⟩ := hb D IsCoreArithmeticExistsPred526 convex_measure_eq_lem_564
  obtain ⟨h_coeff_hyp_84, theta⟩ := theta D
  obtain ⟨cont_deriv_norm_eq_lem_4, den⟩ := den D
  obtain ⟨c0, hc0⟩ : ∃ c0, c0 = c1 + matrixDef_284 + abelianHeightsDef_244 + c2 + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634 + combinatoricsGraphDef_290 + polynomial_rings_prop_lem_1164 + matrix_linear_prop_lem_1382 + matrix_linear_prop_lem_1058 + mvpoly_poly_eq_lem_1628 + matrix_linear_eq_lem_12148 + h_mem_hyp_3274 + matrix_linear_le_lem_1420 + core_arithmetic_eq_lem_17624 + h_le_hyp_14082 + cS + cN + artinGaloisDef_92 +
    cH + r₀ := ⟨_, rfl⟩
  have := PureShimuraBounds.Y.ArtinGaloisNs1958.polynomial_rings_prop_lem_664 hc0.le
  obtain ⟨d1, mvpoly_poly_eq_lem_1986⟩ := log_le_lem_1060 coreArithmeticDef_2748 h_coeff_hyp_84 c0.factorial
  obtain ⟨d2, polynomial_rings_eq_lem_4406⟩ := log_le_lem_58 r₀ h_coeff_hyp_84 matrix_linear_prop_lem_1382 combinatoricsGraphDef_290 cS
  obtain ⟨d3, polynomial_rings_eq_lem_3516⟩ := matrix_linear_le_lem_448 d2 h_coeff_hyp_84 cN mvpoly_poly_eq_lem_1628 cH abelianHeightsDef_244 h_mem_hyp_3274 cont_deriv_norm_eq_lem_4 (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284)) matrixDef_284 artinGaloisDef_92
  refine ⟨convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284), d1 + coreArithmeticDef_2748 + d3, by positivity, fun y k hη U t B matrix_linear_le_lem_2338 integrable_deriv_eq_of_cont_lem ho gen matrix_linear_eq_lem_1834 hB => ?_⟩
  intro X
  have hX : ((B + 2 : ℕ) : ℝ) ≤ X := by
    push_cast
    linarith [ho.1, (Module.finrank ℚ k).cast_nonneg (α := ℝ)]
  have hX2 : 2 ≤ X := le_trans (by exact_mod_cast Nat.le_add_left 2 B) hX
  have convex_measure_eq_lem_4552 := matrix_linear_eq_lem_8956 gen.1.2.2 fun a h => matrix_linear_eq_zero_lem_782 (gen.2.2.1 a h)
  obtain ⟨θ, N, hN, mvpolyPolyDef_720⟩ := theta y gen.1.1 t B hB convex_measure_eq_lem_4552
  obtain ⟨r, k₁, sum_exists_of_lin_indep_lem, abelianHeightsDef_526, abs_mem_lem_412, primeDef_224, fr, IsConvexMeasureLePred102, polynomial_rings_exists_lem_648⟩ := polynomial_rings_exists_lem_648 y k hη U t B integrable_deriv_eq_of_cont_lem ho gen matrix_linear_eq_lem_1834 hB
  refine ⟨r * N * c0.factorial, k₁, sum_exists_of_lin_indep_lem, Nat.mul_pos (Nat.mul_pos abelianHeightsDef_526 mvpolyPolyDef_720.1.1) c0.factorial_pos,
    (mvpoly_poly_eq_lem_1986 X r N B hX2 hX abelianHeightsDef_526 mvpolyPolyDef_720.1.1 c0.factorial_pos primeDef_224 hN).up (by omega), fr.trans (Nat.mul_le_mul_right _ (by omega)),
    fun q a b => ((IsConvexMeasureLePred102 q a b).mul_right _).mul_right _, fun p v u cp nd matrix_linear_le_lem_842 mk cg polynomial_rings_eq_lem_3886 => ?_⟩
  haveI := Fact.mk v.hp.1
  have hc : c0 < p := not_le.1 fun h => nd ((Nat.dvd_factorial v.hp.1.pos h).mul_left _)
  have h_computable_hyp_6 : N.Coprime p := (v.hp.1.coprime_iff_not_dvd.2 fun h => nd ((h.mul_left _).mul_right _)).symm
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (polynomialRingsDef_754 _ (matrix_linear_le_lem_842 z abs_mem_lem_412)).1
  replace grp := grp p e eg (by omega)
  replace sum_eq_lem_2258 := (sum_eq_lem_2258 p e eg (by omega)).2
  replace polynomial_rings_eq_lem_4332 := polynomial_rings_eq_lem_4332 p e eg (by omega)
  replace red := red p e eg (by omega)
  replace IsMatrixLinearExistsPred212 := fun γ => IsMatrixLinearExistsPred212 p e eg (by omega) r₀ U t y u γ θ N
  have G : ArtinGaloisNs1534 e := fun a h => ⟨(sum_eq_lem_2258 a (grp.2.1 h)).1, ((grp.1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : CoreArithmeticNs286 e (3 * r₀) matrixDef_284 convexMeasureDef_830 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (polynomialRingsDef_754 _ (matrix_linear_le_lem_842 z abs_mem_lem_412)).2, root p⟩
  obtain ⟨Y, core_arithmetic_prop_lem_288⟩ := core_arithmetic_prop_lem_288 p e eg (by omega)
  replace pass := pass p e eg (by omega) _ Y core_arithmetic_prop_lem_288
  obtain ⟨good, polynomial_rings_exists_lem_648⟩ := polynomial_rings_exists_lem_648 p e eg (fun h => nd ((h.mul_right _).mul_right _)) matrix_linear_le_lem_842
  obtain ⟨E₀, b₀, γ, IsSubmoduleAbsExistsPred58, bs₀⟩ := base p e eg (by omega) y u good mk
  obtain ⟨E, b, Λ, bs, ap⟩ := polynomial_rings_exists_lem_648 _ b₀ γ rfl bs₀
  have hγ := matrix_mem_lem_252 (e := e) bs.2.2.2.1
  obtain ⟨-, rat, linear_recurrence_eq_lem_644⟩ := rat p e eg (by omega) _ b γ bs
  have matrixLinearDef_1370 := core_arithmetic_eq_lem_19560 p e eg (by omega) _ b γ bs
  have cm : ∀ {η j η' j'}, AbelianHeightsNs16 _ η j → AbelianHeightsNs16 _ η' j' → η * η' = η' * η → j * j' = j' * j := fun a a' h =>
    ((rat _ _ ((rat _ _ a).1 _ _ a').1).1 _ _ ((rat _ _ a').1 _ _ a).1).2.1 h
  have h_eq_hyp_4460 := matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 (G γ hγ).1 (matrix_linear_eq_of_prime_lem_2 e.v.hp.1 (by omega) IsSubmoduleAbsExistsPred58 (sum_iff_lem_44 D _ _ y u mk t convex_measure_eq_lem_4552))
  have θy : CoreArithmeticNs3762.mvpoly_poly_eq_lem_4 θ y = y := submodule_eq_zero_lem_42 gen.1.2.2 fun a h => pow_one θ ▸ ((mvpolyPolyDef_720.2.2 1 one_pos).2 a).2 (gen.2.2.1 a h)
  have h_mvpoly_poly_hyp_146 : matrix_linear_prop_lem_860 p θ ∈ MatrixLinearNs806 D p := ⟨N, θ, 1, mvpolyPolyDef_720.1, (Matrix.mul_one _).symm, fun M _ _ => ⟨1, one_mem _, norm_le_lem_270.2 fun q => by
    rw [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, convex_measure_eq_lem_3208]; exact core_arithmetic_le_lem_1774 (norm_nonneg _)⟩⟩
  have r1 : PolynomialRingsNs6 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) ⟨y, 1, E⟩ := by
    obtain ⟨_, -, -, -, -, _, _, a, -⟩ := bs.2.1
    exact (red.1 _ a.2.1).1
  have h_step_hyp_37818 : ∀ i : ℕ, PolynomialRingsNs6 (⟨y, 1, E⟩ : ArtinGaloisNs1088 e) ⟨y, 1 * matrix_linear_prop_lem_860 p θ ^ i, E⟩ := fun i => by
    obtain ⟨-, -, β, -, e1, -⟩ := id mvpolyPolyDef_720.1
    induction i with
    | zero => rwa [pow_zero, Matrix.mul_one]
    | succ i ih => exact (((red.2.1 _ _).2 ih).2.1 ⟨y, _, E * CoreArithmeticNs3762.coeff_deg_sum_mem_lem β⟩ (.inr ⟨N, h_computable_hyp_6, θ, mvpolyPolyDef_720.1, θy.symm, by simp [pow_succ'],
        by rw [Matrix.mul_assoc, ← matrix_eq_lem_2252, e1, matrix_mem_lem_142, Matrix.mul_one]⟩)).matrixDef_10 E
  obtain ⟨h_step_hyp_3510, h_step_hyp_5946⟩ := linear_recurrence_eq_lem_644 _ (sum_eq_lem_2258 _ h_mvpoly_poly_hyp_146).2 (h_step_hyp_37818 matrix_linear_eq_lem_12938)
  obtain ⟨-, -, -, h_step_hyp_56342, h_le_hyp_4012, -, h_step_hyp_25348⟩ := (rat _ _ h_step_hyp_5946).2 (Commute.pow_left h_eq_hyp_4460.symm matrix_linear_eq_lem_12938)
  rw [← pow_mul] at h_step_hyp_25348
  obtain ⟨η, h_norm_le_hyp_56, h_norm_le_hyp_86, h_le_hyp_8664, val_fld_1200, h_step_hyp_27194, h_step_hyp_55488, i, h_step_hyp_14422⟩ := (core_arithmetic_le_lem_1400 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk IsSubmoduleAbsExistsPred58 matrix_linear_le_lem_2338
    cg).2 t θ N h_computable_hyp_6 mvpolyPolyDef_720 convex_measure_eq_lem_4552 polynomial_rings_eq_lem_3886
  obtain ⟨j, sj⟩ := linear_recurrence_eq_lem_644 η h_norm_le_hyp_56 h_norm_le_hyp_86
  obtain ⟨-, -, -, m, hm, hm', pp⟩ := (rat η j sj).2 h_le_hyp_8664
  have ηθ : η ^ m * matrix_linear_prop_lem_860 p θ ^ (matrix_linear_eq_lem_12938 * h_step_hyp_56342) = _ * _ := Commute.pow_pow (matrix_linear_eq_lem_12422 mvpolyPolyDef_720.2.1 (G η h_norm_le_hyp_56).1 h_step_hyp_27194) _ _
  have u0 := (rat _ _ pp.1).2 pp.2.1
  have h_eq_hyp_300 := (rat _ _ h_step_hyp_25348.1).2 h_step_hyp_25348.2.1
  classical
  obtain ⟨ϱ, t1, t2, matrix_linear_le_lem_2088⟩ := tor p e.toLoc (congrArg CoreArithmeticNs3436.toPolynomialRingsNs1658 eg) (by omega) b {j ^ m, h_step_hyp_3510 ^ h_step_hyp_56342} (artin_galois_mem_lem_520 bs.2.2.2.2.2).1 matrixLinearDef_1370.1
    bs.2.2.1 (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨u0.1, matrixLinearDef_1370.2 _ _ pp, u0.2.1, u0.2.2.1, ⟨trivial, cm pp.1 h_step_hyp_25348.1 ηθ⟩, pp.2.2⟩,
        h_eq_hyp_300.1, matrixLinearDef_1370.2 _ _ h_step_hyp_25348, h_eq_hyp_300.2.1, h_eq_hyp_300.2.2.1, ⟨cm h_step_hyp_25348.1 pp.1 ηθ.symm, trivial⟩, h_step_hyp_25348.2.2⟩)
  have matrix_linear_lt_lem_352 := matrix_linear_le_lem_2088 _ (Finset.mem_insert_self _ _)
  have matrix_linear_eq_lem_12402 := matrix_linear_le_lem_2088 _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  obtain ⟨B₀, hB₀⟩ := convex_measure_eq_lem_7126 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, mvpolyPolyIdealDef_138⟩ := pass ⊤ _ b γ ϱ B₀ bs (artin_galois_mem_lem_520 bs.2.2.2.2.2).2 t1 t2 hB₀
  obtain ⟨c, x, h, a1, a2⟩ := mvpolyPolyIdealDef_138.unit
  have submoduleDef_176 := (G.core_arithmetic_eq_lem_90 (matrix_mem_lem_252 mvpolyPolyIdealDef_138.on.1)).1
  obtain ⟨𝔱, δ₀, d₀, mt, i0, c₀, linear_recurrence_eq_lem_476, e0, -, linear_recurrence_eq_lem_96, -, ta, h_step_hyp_43372⟩ := polynomial_rings_eq_lem_4332 Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (mvpolyPolyIdealDef_138.fix _ _ pp matrix_linear_lt_lem_352) (val_fld_1200.pow hm)
  obtain ⟨δ', i', -, e'⟩ := mvpolyPolyIdealDef_138.artin_galois_exists_lem_704 R (by omega) mt
  obtain ⟨θ', h_step_hyp_27092⟩ := matrix_linear_exists_lem_692 (mvpolyPolyIdealDef_138.fix _ _ h_step_hyp_25348 matrix_linear_eq_lem_12402) submoduleDef_176 (ta _ h_step_hyp_25348.1.1 ηθ.symm)
  obtain ⟨tg, -, core_arithmetic_eq_lem_19620⟩ := IsMatrixLinearExistsPred212 γ Z.a 𝔱 Z.y δ' _ hr.out h2 (by omega) gen mk IsSubmoduleAbsExistsPred58 cg polynomial_rings_eq_lem_3886 mvpolyPolyDef_720 mvpolyPolyIdealDef_138.on.1 mt (ta γ hγ pp.2.1.symm)
    (Nat.mul_pos mvpolyPolyIdealDef_138.frob.1 hR) i' e' ⟨_, θ', Nat.mul_pos h3 h_le_hyp_4012, h_step_hyp_27092⟩
  have n0 := (h_step_hyp_55488.pow m).1
  obtain ⟨η₁, j₁, q, N', p1, a₁, n1, s1, g1, sp⟩ := small p e eg (by omega) _ b γ θ N Z.a 𝔱 δ₀ _ (i * m) bs h_computable_hyp_6 mvpolyPolyDef_720.1 θy h_eq_hyp_4460.symm tg i0
    linear_recurrence_eq_lem_96 n0 (matrix_linear_prop_lem_304 submoduleDef_176 (core_arithmetic_mem_lem_518 mvpolyPolyIdealDef_138.on.1) c₀ (artin_galois_eq_lem_7850 linear_recurrence_eq_lem_476) e0 (h_step_hyp_55488.pow m)) (by
      obtain ⟨l, hl⟩ : ((r₀ * N) ^ i) ^ m ∣ (((r₀ * N) ^ (r₀ * N * p) ^ matrix_linear_prop_lem_1382) ^ m) ^ (i * m) := by
        rw [← pow_mul]
        exact pow_dvd_pow_of_dvd ((dvd_pow_self _ (pow_pos (Nat.mul_pos (Nat.mul_pos hr.out.pos mvpolyPolyDef_720.1.1) e.v.hp.1.pos) _).ne').trans
          (dvd_pow_self _ hm.ne')) _
      have := CoreArithmeticNs3878.mul (matrix_prop_of_submodule_lem_4 submoduleDef_176 (core_arithmetic_mem_lem_518 mvpolyPolyIdealDef_138.on.1) c₀ (artin_galois_eq_lem_7850 linear_recurrence_eq_lem_476) e0 (h_step_hyp_14422.pow m)) (k := l)
        (Nat.pos_of_mul_pos_left (hl ▸ pow_pos n0 _))
      rwa [mul_comm, ← hl] at this)
  have u1 := (rat _ _ p1.1).2 p1.2.1
  have matrix_linear_prop_lem_1706 := (h_step_hyp_43372 ϱ t1 matrix_linear_lt_lem_352).2 j₁ p1.1.2.1 u1.2.1 (cm p1.1 pp.1 ((tg.2.2 _ p1.1.1).2 _ pp.1.1 a₁ (ta _ pp.1.1 rfl)))
  obtain ⟨h_step_hyp_8978, δ₁, d₁, m1, core_arithmetic_le_lem_4728, c₁, linear_recurrence_eq_lem_486, e1, e2, -, -, -, h_step_hyp_41028⟩ := polynomial_rings_eq_lem_4332 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (mvpolyPolyIdealDef_138.fix _ _ p1 matrix_linear_prop_lem_1706) g1
  obtain ⟨wn, h_step_hyp_29182, matrix_linear_eq_lem_1684, t8⟩ := complex_analytic_eq_lem_442 p e eg (by omega) U t Λ _ b γ η₁ j₁ ϱ gen ap bs p1 (core_arithmetic_eq_lem_19620 _ p1.1.1 a₁).1 (core_arithmetic_eq_lem_19620 _ p1.1.1 a₁).2 t1 t2 matrix_linear_prop_lem_1706
    (h_step_hyp_41028 ϱ t1 matrix_linear_prop_lem_1706).1
  obtain ⟨h_step_hyp_59852, B₁, t9, t10, hB₁, hB₂⟩ := sum_ne_zero_of_abs_lem p e eg (by omega) Λ h_step_hyp_29182 j₁ u1.1 Z.E δ₁ Z.y N' matrix_linear_eq_lem_1684 (t8 _ matrix_linear_prop_lem_1706)
    (h_step_hyp_41028 h_step_hyp_29182 (matrix_linear_eq_lem_11322 matrix_linear_eq_lem_1684) (t8 _ matrix_linear_prop_lem_1706)).1 (by
      rw [Matrix.rank, LinearMap.range_eq_top.2 (a1.surj_eq_lem a2.1), finrank_top, Module.finrank_fin_fun]) e2 m1.1.1
    (polynomial_rings_exists_of_coprime_lem linear_recurrence_eq_lem_486 (matrix_prop_of_submodule_lem_4 submoduleDef_176 (core_arithmetic_mem_lem_518 mvpolyPolyIdealDef_138.on.1) c₁ (artin_galois_eq_lem_7850 linear_recurrence_eq_lem_486) e1 n1)) (submodule_eq_zero_lem_42 m1.1.2.2 core_arithmetic_le_lem_4728.2.2)
  have h_le_hyp_7984 : matrix_linear_prop_lem_860 p θ ^ (matrix_linear_eq_lem_12938 * h_step_hyp_56342) * η₁ = _ * _ := Commute.pow_left ((tg.2.2 _ p1.1.1).1.2 a₁).2.symm _
  clear h_step_hyp_41028 e2 e1 linear_recurrence_eq_lem_486 c₁ core_arithmetic_le_lem_4728 m1 core_arithmetic_eq_lem_19620 tg h_step_hyp_27092 e' i' h_step_hyp_43372 ta linear_recurrence_eq_lem_96 e0 linear_recurrence_eq_lem_476 c₀ i0 mt submoduleDef_176 a1 a2 a₁ mvpolyPolyIdealDef_138
  obtain ⟨f, h₁, Q, Z, Δ, mvpolyPolyIdealDef_138⟩ := pass Λ _ b γ h_step_hyp_59852 B₁ bs (artin_galois_mem_lem_520 wn).2 t9 (t10 _ (t8 _ t2)) hB₂
  obtain ⟨c, x, h, a1, a2⟩ := mvpolyPolyIdealDef_138.unit
  have submoduleDef_176 := (G.core_arithmetic_eq_lem_90 (matrix_mem_lem_252 mvpolyPolyIdealDef_138.on.1)).1
  obtain ⟨𝔱, δ₂, d₂, mt, core_arithmetic_le_lem_2850, c₂, linear_recurrence_eq_lem_500, e0, -, -, rk, ta, -⟩ := polynomial_rings_eq_lem_4332 Z c x h _ _ q a1 a2 p1.1.1 p1.1.2.1
    (mvpolyPolyIdealDef_138.fix _ _ p1 (t10 _ (t8 _ matrix_linear_prop_lem_1706))) g1
  obtain ⟨θ', h_step_hyp_37228, val_fld_4770⟩ := matrix_linear_exists_lem_692 (mvpolyPolyIdealDef_138.fix _ _ h_step_hyp_25348 (t10 _ (t8 _ matrix_linear_eq_lem_12402))) submoduleDef_176 (ta _ h_step_hyp_25348.1.1 h_le_hyp_7984)
  obtain ⟨x, hx, w, w', E', kw, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y U t Λ _ b γ h_step_hyp_59852 _ f h₁ Q Z Δ _ hY hP core_arithmetic_prop_lem_288 gen ap bs wn mvpolyPolyIdealDef_138
    (hb p e.v _ (by omega))
  obtain ⟨α, β, a, b', matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, dα, matrix_linear_eq_lem_13958, matrix_linear_eq_lem_8308, core_arithmetic_le_lem_5312, mt', h_step_hyp_12992, δ, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364⟩ := mvpolyPolyIdealDef_138.core_arithmetic_eq_lem_18274 R G (by omega) hR bs.2.2.2.1 mt
    (ta γ hγ p1.2.1.symm) mv (mvpoly_poly_eq_lem_1628 * matrixDef_284)
  have tr : ∀ {z η}, matrix_linear_prop_lem_860 p z * Z.a = Z.a * η → matrix_linear_prop_lem_860 p (β * z * α) * w'⁻¹ = w'⁻¹ * η := fun h => by
    rw [matrix_eq_lem_1392, matrix_eq_lem_1392, Matrix.mul_assoc, ← matrix_linear_eq_lem_13958, Matrix.mul_assoc, h, matrix_linear_eq_lem_13958, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← matrix_eq_lem_1392, matrix_linear_eq_lem_9940,
      convex_measure_eq_lem_3208, Matrix.one_mul]
  have core_arithmetic_eq_lem_18972 : w'⁻¹⁻¹ = w' := inv_eq_right_inv matrix_linear_eq_lem_8308
  have tγ := (h_step_hyp_12992 γ).1 (ta γ hγ p1.2.1.symm)
  have i0 := core_arithmetic_le_lem_2850.map a b' matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
  have n0 := CoreArithmeticNs3878.det_eq_of_matrix_lem_82 (CoreArithmeticNs3878.det_eq_of_matrix_lem_82 (CoreArithmeticNs3878.core_arithmetic_eq_lem_90 dα matrix_linear_eq_lem_9940) (matrix_prop_of_submodule_lem_4 submoduleDef_176 (core_arithmetic_mem_lem_518 mvpolyPolyIdealDef_138.on.1) c₂ (artin_galois_eq_lem_7850 linear_recurrence_eq_lem_500) e0 n1)) dα
  have h_exists_hyp_290 : D.n ≤ (minpoly ℚ (β * δ₂ * α)).natDegree - 1 + Module.finrank ℚ (𝔱.map β.mulVecLin) := by
    have h4 := nat_deg_le_lem_38 matrix_linear_eq_lem_8308 (tr e0) q
    have h5 := Submodule.finrank_map_le α.mulVecLin (𝔱.map β.mulVecLin)
    rw [← Submodule.map_comp, ← mulVecLin_mul, matrix_linear_eq_lem_662, mulVecLin_one, Submodule.map_id] at h5
    exact rk.trans (Nat.add_le_add (sp.trans (Nat.sub_le_sub_right h4 1)) h5)
  have deriv_norm_integral_le_lem_2 := fun δ N' i => den _ x _ δ _ N' mt' i0 i n0 h_exists_hyp_290
  have hF := Nat.mul_pos mvpolyPolyIdealDef_138.frob.1 hR
  obtain ⟨tg, h_mem_hyp_1832, -⟩ := IsMatrixLinearExistsPred212 γ w'⁻¹ _ x (δ ^ (f * matrixDef_284)) (convexMeasureDef_830 * (mvpoly_poly_eq_lem_1628 * matrixDef_284) * (f * matrixDef_284)) hr.out h2 (by omega) gen mk IsSubmoduleAbsExistsPred58 cg polynomial_rings_eq_lem_3886 mvpolyPolyDef_720
    ((grp.1 _ (.inr ⟨3, rfl⟩)).2 _ kw).2.1 mt' (fun z h => by rw [core_arithmetic_eq_lem_18972, ← mulVec_mulVec, tγ z h, mulVec_mulVec, matrix_linear_eq_lem_8308, one_mulVec])
    (by positivity) (g2.pow _) (by
      rw [← Matrix.one_mul (matrix_linear_prop_lem_860 p _), ← matrix_linear_eq_lem_8308, Matrix.mul_assoc _ w', artin_galois_eq_lem_10278, Matrix.mul_assoc, Matrix.mul_assoc, mul_eq_one_comm.1 matrix_linear_eq_lem_8308,
        Matrix.mul_one]) ⟨_, _, Nat.mul_pos h3 h_le_hyp_4012, h_step_hyp_37228.map a b' matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662, tr val_fld_4770⟩
  rw [core_arithmetic_eq_lem_18972] at h_mem_hyp_1832
  obtain ⟨⟨s1', witt_subspace_le_lem_560⟩, s2⟩ := linear_recurrence_eq_lem_804 p e eg (by omega) _ b γ u t θ N w w' _ U x bs mk IsSubmoduleAbsExistsPred58 h_computable_hyp_6 mvpolyPolyDef_720 convex_measure_eq_lem_4552 lw tg hx h_mem_hyp_1832 fun M l => (st M l).1.2
  have IsConvexMeasureExistsPred82 : 2 ≤ X + p := le_add_of_le_of_nonneg hX2 p.cast_nonneg
  have lp : Le (X + p) p 1 := ⟨IsConvexMeasureExistsPred82, p.cast_nonneg, by rw [pow_one]; linarith⟩
  have h_le_hyp_10052 : Le (X + p) (B + 2 : ℕ) 1 := ⟨IsConvexMeasureExistsPred82, Nat.cast_nonneg _, by rw [pow_one]; exact le_add_of_le_of_nonneg hX p.cast_nonneg⟩
  refine ⟨_, _, x, w, _, _, δ, linear_recurrence_prop_of_prime_lem_4
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ IsSubmoduleAbsExistsPred58 lw (G.core_arithmetic_eq_lem_90 hγ).1 (fun q => (core_arithmetic_mem_lem_518 bs.2.2.2.1 q).2) matrix_linear_eq_lem_8308 core_arithmetic_le_lem_5312 mt' tγ i0 n0
    (deriv_norm_integral_le_lem_2 _ 1 i0).2.1 ⟨(deriv_norm_integral_le_lem_2 _ 1 i0).1, h_exists_hyp_290⟩ (fun δ N' i => (deriv_norm_integral_le_lem_2 δ N' i).2.2) g2 coreArithmeticDef_2204 hF artin_galois_eq_lem_10278 artin_galois_eq_lem_1364
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ ?_⟩) ?_ ?_ ?_, ?_,
    (polynomial_rings_eq_lem_3516 _ p B N N' B₁ f e.v.hp.1.one_lt lp h_le_hyp_10052 hN (polynomial_rings_eq_lem_4406 _ p B N m N' lp h_le_hyp_10052 hN hm' s1) hB₁ mvpolyPolyIdealDef_138.frob.2.1 _ rfl _ rfl).up (by omega),
    ⟨s1', fun N g a b c d f => (witt_subspace_le_lem_560 N g a b c d f).trans (Nat.cast_le.2 (Nat.le_add_left _ _))⟩, s2⟩
  iterate 4 omega
  rw [mul_comm convexMeasureDef_830]
  exact ((mul_dvd_mul_right mvpolyPolyIdealDef_138.frob.2.2.1 matrixDef_284).trans (artin_galois_le_lem_1790 hR)).trans ((dvd_mul_right _ _).trans (artin_galois_le_lem_1790 hT))
end PureShimura.CoreArithmeticNs1734
