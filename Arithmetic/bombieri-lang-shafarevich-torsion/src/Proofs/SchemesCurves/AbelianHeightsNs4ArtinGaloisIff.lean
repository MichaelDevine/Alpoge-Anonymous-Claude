import Proofs.CoreArithmetic.AbelianSettingComputableEq
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522MatrixExists182

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module CategoryTheory AlgebraicGeometry PolynomialRingsNs1366 Filter MonObj
open AbelianSetting (Ground AbelianVariety AbelianHeightsNs140 IsLogHeightFinrankExistsPred6)

variable {K : Ground} [NumberField K] {A : AbelianVariety K} {m : ℕ}

private def artin_galois_iff_of_mvpoly_poly_lem_72 (c : A.WittSubspaceNs1084 m) : WittSubspaceNs1084 A.coreArithmeticDef_1620.abelianHeightsDef_818.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩

private def IsAbelianHeightsExistsPred68 (P : A.WittSubspaceNs60) : ArtinGaloisNs1088 A.coreArithmeticDef_1620.abelianHeightsDef_818 (RingHom.id K) := Additive.ofMul P

omit [NumberField K] in
private theorem schemes_curves_le_lem_256 (P : A.WittSubspaceNs60) (j : ℤ) : IsAbelianHeightsExistsPred68 (P ^ j) = j • IsAbelianHeightsExistsPred68 P := rfl

private theorem schemes_curves_prop_lem_608 {g D D' : ℕ} {H H' : ℝ} {Ω : AbelianSetting.Siegel g} (h : IsLogHeightFinrankExistsPred6 Ω D H)
    (hD : D ≤ D') (hH : H ≤ H') : IsLogHeightFinrankExistsPred6 Ω D' H' := by
  obtain ⟨L, _, i, y, κ, a, b, c⟩ := h
  exact ⟨L, ‹_›, i, y, κ, a, b.trans hD, c.trans hH⟩

private theorem ArtinGaloisNs2078.matrix_linear_le_lem_14 {g k Γ} {X : PolynomialRingsNs1366 g k Γ} {D H} (h : X.ArtinGaloisNs2078 D H) : 1 ≤ H := by
  obtain ⟨S, -, h⟩ := h.IsDisjointAbsPrimeEventuallyPred
  exact (le_add_of_nonneg_right (Finset.sum_nonneg fun p _ => Real.log_natCast_nonneg p)).trans h

private theorem SchemesCurvesNs322.mono {g k Γ} {X : PolynomialRingsNs1366 g k Γ} {S T} (h : SchemesCurvesNs322 X S) (le : S ⊆ T) :
    SchemesCurvesNs322 X T := fun r r₀ hr F hF z => h r r₀ hr F hF fun x hx => z x (le hx)

private theorem core_arithmetic_iff_lem_298 (IsCombinatoricsGraphIffPred16 : AbelianHeightsNs140) (free : ArtinGaloisNs808) (rules : AbelianHeightsNs248) (abelian_heights_exists_lem_2 : ConvexMeasureNs1498)
    (principal : CoreArithmeticNs2288) (core_arithmetic_eq_lem_18102 : IsSubmoduleMatrixNeZeroPred) (lift : SchemesCurvesNs854) (law : CoreArithmeticNs3638) (prop_fld_2166 : SchemesCurvesNs230)
    (point : SchemesCurvesNs98) {e C} (core_arithmetic_eq_lem_20108 : MatrixLinearNs1664 e C) {c : A.WittSubspaceNs1084 m} {P : A.WittSubspaceNs60} {q : ℝ}
    (hq : c.IsTendstoEqPred22 P q) {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.coreArithmeticDef_1620.abelianHeightsDef_818) → _}
    {u : _ →+ ArtinGaloisNs1088 _ (ε.comp (algebraMap K AlgebraicNumbers))} (hu : SchemesCurvesStruct78 (X := A.coreArithmeticDef_1620.abelianHeightsDef_818) (U := U) t u) :
    ∃ (k : ℕ) (Z : AbelianHeightsBoundsNs2 (artin_galois_iff_of_mvpoly_poly_lem_72 c) u k) (X : _) (a : _) (W : PolynomialRingsNs1366 (8 * A.primeSpectrumDef_2) 1 _) (ψ : Hom X W)
      (χ : Hom W X), Z.MatrixLinearNs1238 (e := ε) X ∧ (∀ j : ℤ, Z.IsAbelianHeightsEqPred1194 (j • IsAbelianHeightsExistsPred68 P) (j • a) ∧
        (j • a ∈ X.matrixMatrixDef_12 ↔ j • IsAbelianHeightsExistsPred68 P = 0)) ∧ ψ.CoreArithmeticNs222 ∧
        (∀ x, χ.real (ψ.real x) = x) ∧ 0 ≤ q ∧ W.PolynomialRingsNs84 (ψ.real a) (abelianHeightsDef_484 e C (8 * A.primeSpectrumDef_2) (finrank ℚ K)) q := by
  obtain ⟨k, ⟨Z⟩⟩ := lift K _ ε m (artin_galois_iff_of_mvpoly_poly_lem_72 c) U t u hu
  obtain ⟨X, hX⟩ := law K _ ε m _ U t u hu k Z
  obtain ⟨nat_deg_ne_zero_of_coeff_lem, ne, -⟩ := prop_fld_2166 K _ ε m _ U t u hu k Z X hX
  obtain ⟨a, fixed, ha⟩ := point K _ ε m _ U t u hu k Z X (IsAbelianHeightsExistsPred68 P) hX
  obtain ⟨W, ψ, χ, hψ, hχ⟩ := principal _ _ _ X
  have index := finrank_ne_zero_lem_16 (K := K) (e := ε)
  have height : X.AbelianHeightsNs536 a q := by
    refine (rules _ _ _ X a q fixed).1 2 _ Z.artin_galois_prop_lem_18 index.1 nat_deg_ne_zero_of_coeff_lem ne fun δ δ₀ => ?_
    filter_upwards [hq.eventually_lt_const (show q < q + δ / 4 by linarith), eventually_gt_atTop 0] with j hj j₀
    intro L _ _ i y hy
    obtain ⟨⟨x, hx⟩, e₁, -⟩ := ((IsCombinatoricsGraphIffPred16.1 K A).2 (P ^ j)).2 m c
    obtain ⟨⟨x', hx'⟩, e₂, -⟩ := ((IsCombinatoricsGraphIffPred16.1 K A).2 (P ^ j)⁻¹).2 m c
    obtain ⟨w, hw, e₃⟩ := (ha j).2.2 x x' (by
      rw [natCast_zsmul]
      exact hx.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩) (by
      rw [natCast_zsmul]
      exact hx'.imp fun _ h => ⟨h.1, h.2.1.isUnit, h.2.2⟩)
    rw [natCast_zsmul] at hw
    have e₄ := free _ L K i _ _ y w hy hw
    have L₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
    rw [e₁ x hx, e₂ x' hx', div_lt_iff₀ (by positivity), ← add_div] at hj
    rw [← div_le_iff₀' L₀, e₄, e₃, mul_div_assoc]
    push_cast
    linarith
  have pass := abelian_heights_exists_lem_2 _ _ _ W _ _ X ψ a hψ
  exact ⟨k, Z, X, a, W, ψ, χ, hX, fun j => ⟨(ha j).1, (ha j).2.1⟩, hψ, hχ, height.1,
    core_arithmetic_eq_lem_18102 e C core_arithmetic_eq_lem_20108 _ _ W _ _ q index.1 index.2 (pass.1.2 fixed) ((pass.2 index.1 fixed q).2 height)⟩

omit [NumberField K] in
private theorem core_arithmetic_eq_lem_266 (σ : K →+* ℂ) : ∃ ε : AlgebraicNumbers →+* ℂ, ε.comp (algebraMap K AlgebraicNumbers) = σ := by
  let _ := σ.toAlgebra
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic K AlgebraicNumbers := .tower_top (K := ℚ) K
  exact ⟨_, (IsAlgClosed.lift : AlgebraicNumbers →ₐ[K] ℂ).comp_algebraMap⟩

private theorem abelian_heights_exists_lem_152 (A : AbelianVariety K) : ∃ (ε : AlgebraicNumbers →+* ℂ) (U : _) (t : Fin (dim A.coreArithmeticDef_1620.abelianHeightsDef_818) → _)
    (u : _ →+ ArtinGaloisNs1088 _ (ε.comp (algebraMap K AlgebraicNumbers))), SchemesCurvesStruct78 (X := A.coreArithmeticDef_1620.abelianHeightsDef_818) (U := U) t u := by
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨ε⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨_, u, U, t, -, h₁, h₂, h₃, h₄⟩ := ((AbelianSetting.IsCombinatoricsGraphIffPred16.1 K).2 A).2.2.2.1 (ε.comp (algebraMap K AlgebraicNumbers))
  exact ⟨ε, U, t, u, h₁, h₂, h₃, h₄⟩

private theorem schemes_curves_le_lem_118 (e C : ℕ → ℕ → ℕ) (g d : ℕ) : 128 * abelianHeightsDef_484 e C (8 * g) d ≤ abelianHeightsDef_26 e C g d ∧
    d * abelianHeightsDef_484 e C (8 * g) d ≤ abelianHeightsDef_26 e C g d := by
  unfold abelianHeightsDef_26
  constructor <;> gcongr <;> omega

private theorem core_arithmetic_prop_of_matrix_lem_4 {g k G Γ} {X : PolynomialRingsNs1366 g k Γ} {W : PolynomialRingsNs1366 G 1 Γ} {ψ : Hom X W} {χ : Hom W X}
    (h : ∀ x, χ.real (ψ.real x) = x) {ν : ℕ} {a} (o : ν • ψ.real a ∈ W.matrixMatrixDef_12) : ν • a ∈ X.matrixMatrixDef_12 := by
  have := χ.core_arithmetic_mem_lem_1064 o
  rwa [map_nsmul, h] at this

private theorem schemes_curves_prop_lem_102 (dense : ComplexAnalyticNs206) (h_step_hyp_7906 : SchemesCurvesNs154) {c : A.WittSubspaceNs1084 m}
    {P : A.WittSubspaceNs60} {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.coreArithmeticDef_1620.abelianHeightsDef_818) → _} {u : _ →+ ArtinGaloisNs1088 _ (ε.comp (algebraMap K AlgebraicNumbers))}
    (hu : SchemesCurvesStruct78 (X := A.coreArithmeticDef_1620.abelianHeightsDef_818) (U := U) t u) {k} {Z : AbelianHeightsBoundsNs2 (artin_galois_iff_of_mvpoly_poly_lem_72 c) u k} {X} (hX : Z.MatrixLinearNs1238 (e := ε) X)
    {a} (ha : Z.IsAbelianHeightsEqPred1194 ((1 : ℤ) • IsAbelianHeightsExistsPred68 P) ((1 : ℤ) • a)) (h : AbelianVariety.IsDense (AbelianVariety.submoduleDef_120 P)) :
    SchemesCurvesNs322 X (.range fun ρ : Hom X X => ρ.real a) := by
  rw [one_smul, one_smul] at ha
  choose ρ hρ using fun f => h_step_hyp_7906 K _ ε m _ U t u hu k Z X f hX
  refine (dense K _ ε m _ U t u hu k Z X _ (fun f : A.toGrp ⟶ A.toGrp => IsAbelianHeightsExistsPred68 (P ≫ f.hom.hom)) (fun f => (ρ f).real a)
    hX (fun f => ?_) fun O hO => ?_).mono (Set.range_comp_subset_range ρ fun ρ : Hom X X => ρ.real a)
  · refine (congrArg (·.left) (hρ f a)).trans ?_
    exact (congrArg (· ≫ f.hom.hom.left) ha).trans (Category.assoc _ _ _)
  · obtain ⟨_, ⟨f, rfl⟩, hf⟩ := h O hO
    exact ⟨f, hf⟩

private theorem schemes_curves_eq_lem_522 {B : ℕ → ℕ → ℕ} (schemes_curves_prop_lem_1272 : AbelianSetting.IsIdealNormIdealLogExistsPred B) {c'}
    (linear : AbelianSetting.PolynomialRingsNs100 c') : AbelianSetting.IsAbelianHeightsNeZeroPred60 fun g d => B g d * (c' (g, d, 1) + 1) := by
  intro K _ A m c P q hq g₀ h σ Λ hΛ
  obtain ⟨S, hS, sum⟩ := schemes_curves_prop_lem_1272 K A m c P q hq g₀ h
  obtain ⟨h₁, h₂⟩ := linear K A S σ Λ 1 hS hΛ one_ne_zero
  have s₀ : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have D₀ : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _
  beta_reduce
  generalize B A.primeSpectrumDef_2 (finrank ℚ K) = B at sum ⊢
  generalize c' (A.primeSpectrumDef_2, finrank ℚ K, 1) = D at h₁ h₂ ⊢
  have B₁ : 1 ≤ B := Nat.one_le_iff_ne_zero.2 (by
    rintro rfl
    simp only [Nat.cast_zero, zero_mul] at sum
    linarith)
  have hD : D ≤ B * (D + 1) := by nlinarith
  have hH : D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1) ≤
      (B * (D + 1) : ℕ) * (q + Real.log |(discr K : ℝ)|) := by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hD) D₀
    have := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) D)
    push_cast at *
    nlinarith
  exact ⟨h₁.imp fun _ o => ⟨o.1, schemes_curves_prop_lem_608 o.2 hD hH⟩, fun Ω o => schemes_curves_prop_lem_608 (h₂ Ω o) hD hH⟩

omit [NumberField K] in
private theorem schemes_curves_prop_of_matrix_lem {B : SchemesCurvesNs602 K} {ε : AlgebraicNumbers →+* ℂ} {g k g' k' : ℕ} {c : WittSubspaceNs1084 B.X (Fin m)}
    {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 B (ε.comp (algebraMap K AlgebraicNumbers))} {Z : AbelianHeightsBoundsNs2 c u k} {X} (hX : Z.MatrixLinearNs1238 X)
    {Ω : AbelianSetting.Siegel g'} {N : Matrix (Fin g') (Fin g) ℂ} {Q : Matrix (Fin g) (Fin g') ℂ} (h_step_hyp_51466 : Q * N = k' • 1)
    (hN : ∀ x ∈ X.matrixMatrixDef_12, ∃ l, N *ᵥ convex_measure_exists_lem_240 X.Ω x = convex_measure_exists_lem_240 Ω.1 (polynomial_rings_ne_zero_of_matrix_abs_lem l))
    (hQ : ∀ l, ∃ x ∈ X.matrixMatrixDef_12, Q *ᵥ convex_measure_exists_lem_240 Ω.1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) = convex_measure_exists_lem_240 X.Ω x) : AbelianSetting.IsMatrixExistsPred200 u.ker Ω k' := by
  have unit := Z.det_ne_zero.isUnit
  obtain ⟨R, hR⟩ := Z.absDef_314.polynomial_rings_prop_lem_1754
  rw [hX.period] at hN hQ
  refine ⟨N * Z.linear⁻¹, Z.linear * Q, ?_, fun z hz => ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, h_step_hyp_51466, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
      mul_nonsing_inv _ unit]
  · obtain ⟨x, hx⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    rw [hR] at hx
    obtain ⟨l, hl⟩ := hN x ((hX.periods x).2 (by
      rw [Z.schemes_curves_eq_lem_2768, hx, mulVec_mulVec, mul_nonsing_inv _ unit, one_mulVec]
      exact hz))
    exact ⟨Sum.elim l.1 l.2, (CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46 Ω.1 _).symm.trans (hl.symm.trans (by rw [hx, mulVec_mulVec]))⟩
  · rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx, e₁⟩ := hQ (n ∘ Sum.inl, n ∘ Sum.inr)
    rw [CoreArithmeticNs1650.CoreArithmeticNs2796.schemes_curves_eq_of_matrix_lem_46] at e₁
    have := (hX.periods x).1 hx
    rw [Z.schemes_curves_eq_lem_2768, ← e₁, mulVec_mulVec] at this
    exact this

section

variable (IsCombinatoricsGraphIffPred16 : AbelianHeightsNs140) (free : ArtinGaloisNs808) (rules : AbelianHeightsNs248) (abelian_heights_exists_lem_2 : ConvexMeasureNs1498)
  (principal : CoreArithmeticNs2288) (core_arithmetic_eq_lem_18102 : IsSubmoduleMatrixNeZeroPred) (lift : SchemesCurvesNs854) (law : CoreArithmeticNs3638) (prop_fld_2166 : SchemesCurvesNs230)
  (point : SchemesCurvesNs98) {e C : ℕ → ℕ → ℕ} (core_arithmetic_eq_lem_20108 : MatrixLinearNs1664 e C)
include IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108

private theorem schemes_curves_eq_lem_2466 : AbelianSetting.IsAbelianHeightsExistsPred112 (abelianHeightsDef_26 e C) := fun K _ A m c P q hq => by
  obtain ⟨ε, U, t, u, hu⟩ := abelian_heights_exists_lem_152 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, h_step_hyp_23374, hν, h⟩ :=
    core_arithmetic_iff_lem_298 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 hq hu
  have B := (schemes_curves_le_lem_118 e C A.primeSpectrumDef_2 (finrank ℚ K)).1
  refine h.imp (fun o => ⟨ν, h_step_hyp_23374, by omega, ?_⟩) fun ⟨_, _, _, _, Y, _, _, _, _, low⟩ => (ArtinGaloisNs2078.matrix_linear_le_lem_14 low).trans ?_
  · have := (ha ν).2.1 (natCast_zsmul a ν ▸ core_arithmetic_prop_of_matrix_lem_4 hχ o)
    rwa [natCast_zsmul] at this
  · gcongr
    omega

variable (MatrixLinearNs2798 : CoreArithmeticNs48) (dense : ComplexAnalyticNs206) (h_step_hyp_7906 : SchemesCurvesNs154)
include MatrixLinearNs2798 dense h_step_hyp_7906

private theorem schemes_curves_prop_lem_502 (abs_sum_le_of_matrix_det_lem : AbelianHeightsNs556) (good : SchemesCurvesNs850) :
    AbelianSetting.IsIdealNormIdealLogExistsPred (abelianHeightsDef_26 e C) := fun K _ A m c P q hq g₀ h => by
  obtain ⟨ε, U, t, u, hu⟩ := abelian_heights_exists_lem_152 A
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, -, hχ, q₀, ν, h_step_hyp_23374, -, hν⟩ :=
    core_arithmetic_iff_lem_298 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 hq hu
  obtain ⟨off, on⟩ := MatrixLinearNs2798 _ _ _ X a ν g₀ h_step_hyp_23374.ne' (schemes_curves_prop_lem_102 dense h_step_hyp_7906 hu hX (ha 1).1 h)
  obtain ⟨g', -, k', -, Y, φ, b, -, hb, low⟩ := hν.resolve_left fun o => off (core_arithmetic_prop_of_matrix_lem_4 hχ o)
  obtain ⟨S, hS, sum⟩ := low.IsDisjointAbsPrimeEventuallyPred
  obtain ⟨T, hT, out⟩ := (abs_sum_le_of_matrix_det_lem K).2.2 S
  replace hb := χ.core_arithmetic_mem_lem_1064 hb
  rw [map_sub, map_nsmul, hχ] at hb
  refine ⟨T, fun w hw => AbelianSetting.core_arithmetic_iff_lem_70.2 (CoreArithmeticNs1384.core_arithmetic_iff_lem_70.2 (good K _ ε m _ U t u hu k Z X S w hX
    (on _ _ Y (χ.comp φ) b hb S hS) (out w hw))), ?_⟩
  have d₁ : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (schemes_curves_le_lem_118 e C A.primeSpectrumDef_2 (finrank ℚ K)).2) q₀
  push_cast at this
  nlinarith [mul_le_mul_of_nonneg_left sum (zero_le_one.trans d₁)]

private theorem factor_zeros_in_closed_ball (inside : MatrixLinearNs1024) (classical : ArtinGaloisNs3184) {c : A.WittSubspaceNs1084 m} {P : A.WittSubspaceNs60} {q : ℝ}
    (hq : c.IsTendstoEqPred22 P q) (g₀ : dim A.coreArithmeticDef_1620.abelianHeightsDef_818 ≠ 0)
    (h : AbelianVariety.IsDense (AbelianVariety.abelianHeightsDef_8 P)) {ε : AlgebraicNumbers →+* ℂ} {U} {t : Fin (dim A.coreArithmeticDef_1620.abelianHeightsDef_818) → _}
    {u : _ →+ ArtinGaloisNs1088 _ (ε.comp (algebraMap K AlgebraicNumbers))} (hu : SchemesCurvesStruct78 (X := A.coreArithmeticDef_1620.abelianHeightsDef_818) (U := U) t u) :
    ∃ h ≤ 8 * A.primeSpectrumDef_2, ∃ (Ω : AbelianSetting.Siegel h) (k : ℕ), 0 < k ∧
      k ≤ abelianHeightsDef_26 e C A.primeSpectrumDef_2 (finrank ℚ K) ∧ AbelianSetting.IsMatrixExistsPred200 u.ker Ω k ∧ IsLogHeightFinrankExistsPred6 Ω
        (abelianHeightsDef_26 e C A.primeSpectrumDef_2 (finrank ℚ K)) (abelianHeightsDef_26 e C A.primeSpectrumDef_2 (finrank ℚ K) * q) := by
  obtain ⟨k, Z, X, a, W, ψ, χ, hX, ha, hψ, hχ, q₀, ν, h_step_hyp_23374, -, hν⟩ :=
    core_arithmetic_iff_lem_298 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 hq hu
  have off := (MatrixLinearNs2798 _ _ _ X a ν g₀ h_step_hyp_23374.ne' (schemes_curves_prop_lem_102 dense h_step_hyp_7906 hu hX (ha 1).1 fun O hO =>
    (h O hO).imp fun _ o => ⟨((IsCombinatoricsGraphIffPred16.1 K A).2 P).1 o.1, o.2⟩)).1
  obtain ⟨g', hg', k', hk', Y, φ, b, hφ, hb, low⟩ := hν.resolve_left fun o => off (core_arithmetic_prop_of_matrix_lem_4 hχ o)
  obtain ⟨N, Q, h_step_hyp_51466, hN, hQ⟩ := inside _ _ _ X _ W ψ χ g' k' Y φ a b ν hψ hχ hφ h_step_hyp_23374.ne'
    (dense K _ ε m _ U t u hu k Z X ℤ (fun j => j • IsAbelianHeightsExistsPred68 P) (fun j => j • a) hX (fun j => (ha j).1) fun O hO => by
      obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h O hO
      exact ⟨j, by rw [← schemes_curves_le_lem_256]; exact hj⟩) hb
  obtain ⟨L, _, _, i, y, hy, deg, height⟩ := low.matrixMatrixDef_44
  have B := (schemes_curves_le_lem_118 e C A.primeSpectrumDef_2 (finrank ℚ K)).1
  refine ⟨g', hg', ⟨Y.Ω, Y.absDef_314⟩, k', Y.ne_zero.bot_lt, by omega, schemes_curves_prop_of_matrix_lem hX h_step_hyp_51466 hN hQ,
    schemes_curves_prop_lem_608 (classical g' ⟨Y.Ω, Y.absDef_314⟩ L i y hy) (by omega) ?_⟩
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 B) q₀
  push_cast at this
  linarith

private theorem schemes_curves_prop_lem_724 (inside : MatrixLinearNs1024) (classical : ArtinGaloisNs3184) :
    AbelianSetting.IsAbelianHeightsExistsPred168 (abelianHeightsDef_26 e C) := fun K _ A m c P q hq g₀ h σ Λ hΛ => by
  obtain ⟨ε, rfl⟩ := core_arithmetic_eq_lem_266 σ
  obtain ⟨u, U, t, rfl, h₁, h₂, h₃, h₄⟩ := hΛ
  exact factor_zeros_in_closed_ball IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 MatrixLinearNs2798 dense h_step_hyp_7906
    inside classical hq g₀ h (t := t) (u := u) ⟨h₁, h₂, h₃, h₄⟩

end

theorem schemes_curves_prop_lem_20 : AbelianHeightsNs140 → ArtinGaloisNs808 → AbelianHeightsNs248 → ConvexMeasureNs1498 → CoreArithmeticNs2288 → AbelianHeightsNs556 → IsSubmoduleMatrixNeZeroPred →
    CoreArithmeticNs48 → MatrixLinearNs1024 → SchemesCurvesNs854 → CoreArithmeticNs3638 → SchemesCurvesNs230 → SchemesCurvesNs98 → ComplexAnalyticNs206 → SchemesCurvesNs154 → SchemesCurvesNs850 →
    ArtinGaloisNs3184 → ExplicitInequalities :=
  fun IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal abs_sum_le_of_matrix_det_lem core_arithmetic_eq_lem_18102 MatrixLinearNs2798 inside lift law prop_fld_2166 point dense h_step_hyp_7906 good
    classical _ _ core_arithmetic_eq_lem_20108 =>
  have schemes_curves_prop_lem_1272 := schemes_curves_prop_lem_502 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 MatrixLinearNs2798 dense
    h_step_hyp_7906 abs_sum_le_of_matrix_det_lem good
  ⟨schemes_curves_eq_lem_2466 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108, schemes_curves_prop_lem_1272,
    schemes_curves_prop_lem_724 IsCombinatoricsGraphIffPred16 free rules abelian_heights_exists_lem_2 principal core_arithmetic_eq_lem_18102 lift law prop_fld_2166 point core_arithmetic_eq_lem_20108 MatrixLinearNs2798 dense h_step_hyp_7906
      inside classical, fun _ => schemes_curves_eq_lem_522 schemes_curves_prop_lem_1272⟩

end CoreArithmeticNs2522.AbelianHeightsNs4
