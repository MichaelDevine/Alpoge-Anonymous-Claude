import Proofs.ArtinGalois.PolynomialRingsNs58AbsLe336
import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRings30
import Proofs.ComplexAnalytic.PolynomialRingsNs58ComplexAnalyticEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open MatrixLinearNs2372 Matrix Complex MvPolynomial ArtinGaloisNs298 ArtinGaloisNs298.PolynomialRingsNs58
open CoreArithmeticNs1418 (ContainsSpecialLinear E absDef_436 Le abs_le_lem_1444 matrix_linear_le_lem_1746 core_arithmetic_le_lem_5820 core_arithmetic_le_lem_4468 core_arithmetic_le_lem_5026 matrix_linear_prop_of_surj_lem_4)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g n M : ℕ}

def IsIdealAbsExistsPred (o : complexAnalyticDef_96 (n + 1)) : complexAnalyticDef_96 (n + 1) := if suppCoeffDef o 0 = 1 then some ⟨(0, 0), le_rfl⟩ else none
def coreArithmeticDef_1900 (o : complexAnalyticDef_96 (n + 1)) (j : Fin n) : complexAnalyticDef_96 (n + 1) := if suppCoeffDef o j.succ = 1 then some ⟨(j.succ, j.succ), le_rfl⟩ else none
theorem abelian_heights_eq_zero_lem_40 (o : complexAnalyticDef_96 (n + 1)) : suppCoeffDef (IsIdealAbsExistsPred o) 0 = suppCoeffDef o 0 ∧ ∀ j : Fin n, suppCoeffDef (IsIdealAbsExistsPred o) j.succ = 0 := by
  unfold IsIdealAbsExistsPred
  split_ifs with h
  · exact ⟨by rw [h]; simp [suppCoeffDef], fun j => by simp [suppCoeffDef]⟩
  · exact ⟨((abs_eq_zero_lem_122 o 0).resolve_right h).symm, fun _ => rfl⟩
theorem abelian_heights_eq_lem_850 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + (n + 1))} (h : T ∈ absDef_574 g (n + 1)) (o : complexAnalyticDef_96 (n + 1)) (c : MatrixLinearNs1568 g M) :
    co M T (IsIdealAbsExistsPred o, c) = convex_measure_eq_lem_120 M (tau_2 T) (fun i => polynomial_rings_eq_lem_2610 T i 0 * suppCoeffDef o 0) c * complexAnalyticDef_42 (PolynomialRingsNs58.core_arithmetic_le_lem_90 o 0 0 * matrixLinearDef_1370 T 0 0) := by
  rw [complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 h]
  congr 2
  · funext i; simp [mulVec, dotProduct, Fin.sum_univ_succ, (abelian_heights_eq_zero_lem_40 o).1, (abelian_heights_eq_zero_lem_40 o).2]
  · simp [matrix_linear_eventually_lem_106, PolynomialRingsNs58.core_arithmetic_le_lem_90, trace, mul_apply, Fin.sum_univ_succ, (abelian_heights_eq_zero_lem_40 o).1, (abelian_heights_eq_zero_lem_40 o).2]
theorem prod_eq_lem_390 (H : MatrixLinearNs44) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (o : complexAnalyticDef_96 (n + 1)) (c : MatrixLinearNs1568 g M) : co M (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrixLinearDef_900 y + t • single 0 0 1)) (o, c) =
      convex_measure_eq_lem_120 M τ (fun i => v i * suppCoeffDef o 0) c * complexAnalyticDef_42 (PolynomialRingsNs58.core_arithmetic_le_lem_90 o 0 0 * t) * ∏ j, if suppCoeffDef o j.succ = 1 then y j else 1 := by
  rw [complex_analytic_eq_lem_226 mvpoly_poly_eq_lem_1986 (H.convex_measure_mem_lem_12 hτ _ (matrix_linear_eq_zero_lem_574 y t)), H.matrix_linear_mem_lem_1160 hτ _ (matrix_linear_eq_zero_lem_574 y t), H.matrix_linear_eq_lem_10856 hτ _ (matrix_linear_eq_zero_lem_574 y t),
    H.matrix_linear_eq_lem_4888 hτ _ (matrix_linear_eq_zero_lem_574 y t), prod_eq_lem_380 (α := fun j => if suppCoeffDef o j.succ = 1 then 1 else 0) (fun j => by
      rcases abs_eq_zero_lem_122 o j.succ with h | h <;> simp [PolynomialRingsNs58.core_arithmetic_le_lem_90, h]) hy, mul_assoc]
  congr 2
  · funext i; simp [mulVec, dotProduct, IsNormLePred22, Fin.sum_univ_succ]
  · simp only [pow_ite, pow_one, pow_zero]
theorem abelian_heights_eq_lem_2088 (p : matrixLinearDef_306 g n) (t : ℂ) : matrixDef_298 p t = sumDef_8 p + combinatoricsGraphDef_12 g n t := by
  have : (diagonal (Fin.cons t fun j => log (p.2.2 j) / (Real.pi * I)) : ArtinGaloisNs1088 (n + 1)) = matrixLinearDef_900 p.2.2 + t • single 0 0 1 := by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [matrixLinearDef_900, diagonal_apply, single_apply, (Fin.succ_ne_zero _).symm]
  simp only [matrixDef_298, this]
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [sumDef_8, combinatoricsGraphDef_12, IsMatrixCoeffMatrixEqZeroPred, IsNormLePred22]
theorem abelian_heights_eq_lem_1480 (H : MatrixLinearNs44) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) (y : Fin n → ℂ) (t : ℂ) :
    sumDef_8 (τ, convex_measure_exists_lem_240 τ v, y) + combinatoricsGraphDef_12 g n t = IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrixLinearDef_900 y + (matrixLinearDef_44 τ v + t) • single 0 0 1) := by
  rw [matrix_linear_eq_lem_1898, combinatoricsGraphDef_12, ← H.convex_measure_eq_lem_7214 hτ _ (matrix_linear_eq_zero_lem_574 y _), add_assoc, ← add_smul]
theorem matrix_linear_mem_lem_2708 {κ ι : Type} [Fintype ι] (x : κ → ℂ) (a : κ) (f : ι → κ) :
    mvpolyPolySumDef_62 x (Finsupp.single a 1 + ∑ j, Finsupp.single (f j) 1) = x a * ∏ j, x (f j) := by
  rw [sum_prod_mem_lem_240, abs_sum_prod_mem_lem_20]; simp [mvpolyPolySumDef_62]
def IsDegExistsPred (g n M : ℕ) (β β' : tensorLiouvilleDef_74 g (n + 1) M →₀ ℕ) : Prop := β.degree = n + 1 ∧ β'.degree = n + 1 ∧
  ∀ p ∈ convex_measure_eq_lem g n, ∀ t, mvpolyPolySumDef_62 (co M (sumDef_8 p + combinatoricsGraphDef_12 g n t)) β = mvpolyPolySumDef_62 (co M (sumDef_8 p + combinatoricsGraphDef_12 g n t)) β'
theorem abelian_heights_exists_lem_188 (H : MatrixLinearNs44) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {T : ArtinGaloisNs1088 (g + (n + 1))} (h : T ∈ absDef_574 g (n + 1)) (off : ∀ o, ∃ c, co M T (o, c) ≠ 0)
    (hb : ∀ β β', IsDegExistsPred g n M β β' → mvpolyPolySumDef_62 (co M T) β = mvpolyPolySumDef_62 (co M T) β') :
    ∃ p ∈ convex_measure_eq_lem g n, ∃ t, co M T = co M (sumDef_8 p + combinatoricsGraphDef_12 g n t) := by
  obtain ⟨c₀, h₀⟩ := off none
  have key : ∀ o c, co M T (o, c) = co M T (IsIdealAbsExistsPred o, c) * ∏ j : Fin n, if suppCoeffDef o j.succ = 1 then
      co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) else 1 := fun o c => by
    have := hb (Finsupp.single (o, c) 1 + ∑ _j : Fin n, Finsupp.single (none, c₀) 1)
      (Finsupp.single (IsIdealAbsExistsPred o, c) 1 + ∑ j, Finsupp.single (coreArithmeticDef_1900 o j, c₀) 1) ⟨by simp [add_comm], by simp [add_comm],
        fun p hp t => by
          obtain ⟨τ, hτ, v, y, hy, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem hp
          rw [matrix_linear_mem_lem_2708, matrix_linear_mem_lem_2708, abelian_heights_eq_lem_1480 H hτ, prod_eq_lem_390 H mvpoly_poly_eq_lem_1986 hτ v hy _ o, prod_eq_lem_390 H mvpoly_poly_eq_lem_1986 hτ v hy _ (IsIdealAbsExistsPred o), mul_assoc _ (∏ _, _),
            mul_assoc _ (∏ _, _), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
          simp only [PolynomialRingsNs58.core_arithmetic_le_lem_90, of_apply, (abelian_heights_eq_zero_lem_40 o).1, (abelian_heights_eq_zero_lem_40 o).2, zero_ne_one, if_false, one_mul]
          refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
          unfold coreArithmeticDef_1900
          split_ifs
          · rw [matrix_linear_eq_lem_10134 H mvpoly_poly_eq_lem_1986 hτ v hy, mul_comm]
          · rw [one_mul]⟩
    rw [matrix_linear_mem_lem_2708, matrix_linear_mem_lem_2708] at this
    rw [eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun _ _ => h₀) this, mul_div_assoc, ← Finset.prod_div_distrib]
    refine congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
    unfold coreArithmeticDef_1900
    split_ifs
    exacts [rfl, div_self h₀]
  have hy : ∀ j : Fin n, co M T (some ⟨(j.succ, j.succ), le_rfl⟩, c₀) / co M T (none, c₀) ≠ 0 := fun j z => by
    obtain ⟨c, hc⟩ := off (some ⟨(j.succ, j.succ), le_rfl⟩)
    exact hc (by rw [key, Finset.prod_eq_zero (Finset.mem_univ j) (by rw [z]; simp [suppCoeffDef]), mul_zero])
  refine ⟨(tau_2 T, convex_measure_exists_lem_240 (tau_2 T) fun i => polynomial_rings_eq_lem_2610 T i 0, _), ⟨h.2, hy⟩, matrixLinearDef_1370 T 0 0 - matrixLinearDef_44 (tau_2 T) fun i => polynomial_rings_eq_lem_2610 T i 0,
    funext fun x => ?_⟩
  rw [abelian_heights_eq_lem_1480 H (τ := tau_2 T) h.2, add_sub_cancel, prod_eq_lem_390 H mvpoly_poly_eq_lem_1986 (τ := tau_2 T) h.2 _ hy _ x.1 x.2, ← abelian_heights_eq_lem_850 mvpoly_poly_eq_lem_1986 h, ← key]

def IsArtinGaloisIffPred26 : Prop := ∀ g M, ConvexMeasureSitesNs 6 g M → ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (TensorLiouvilleNs16 g r M 𝔲)
theorem core_arithmetic_eq_lem_2380 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (k : CoreArithmeticStruct312) (b : IsFinrankExistsPred178) (matrixDef_896 : IsDiffOnDiffMatrixLePred) (go : IsWittSubspaceEqPred1046) (sp : InjStruct50) (mu' : IsArtinGaloisIffPred26) (z : IsWittSubspaceEqPred242) :
    IsMvpolyPolyIffPred14 := by
  intro g n M hM hd Γ hN V coreArithmeticDef_800
  have H : MatrixLinearNs44 := ⟨G.f.val_fld_4024, G.f.val_fld_3636, l.val_fld_388, l.val_fld_346, l.val_fld_1226, l.val_fld_5166⟩
  have complex_analytic_eq_of_nat_deg_lem := core_arithmetic_eq_lem_10906 G.f.val_fld_4024
  have us := matrix_linear_prop_lem_2298 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_4914 l.val_fld_3120 l.val_fld_6568 b.hB1 b.val_fld_5832
  have lv := polynomial_rings_lt_lem_186 hM hd
  have core_arithmetic_le_lem_4034 : ConvexMeasureSitesNs 6 g M := lv.mono (by norm_num) le_rfl
  have tac_step_4 := (go g M core_arithmetic_le_lem_4034).good
  have coreArithmeticDef_2492 := b.val_fld_5832 g (n + 1) M _ _ tac_step_4
  obtain ⟨⟨h_step_hyp_59978, md'⟩, -⟩ := b.val_fld_2890 g (n + 1) M _ _ tac_step_4
  obtain ⟨D₀, e, d1, d2⟩ := core_arithmetic_prop_of_matrix_norm_lem l.val_fld_3830 coreArithmeticDef_2492 md'
  obtain ⟨D⟩ := mu' g M core_arithmetic_le_lem_4034 (n + 1) (submoduleDef_44 n) matrix_linear_mem_lem_44
  have s1 := sp g M core_arithmetic_le_lem_4034 _ _ D
  obtain ⟨P, hP⟩ := (l.val_fld_346 g (n + 1)).2.1
  obtain ⟨mvpoly_poly_eq_lem_1066, -⟩ := matrix_linear_prop_lem_1132 G.f l.val_fld_388 l.val_fld_346 l.val_fld_1226 l.val_fld_5166 l.val_fld_3830 l.val_fld_1450 l.val_fld_5060 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_2890 b.val_fld_6416 matrixDef_896 tac_step_4 hM
    dvd_rfl D₀ (sp g M core_arithmetic_le_lem_4034 _ _ D₀) (Γ := P) (fun γ => (hP γ).1) fun γ h _ => (hP γ).2 h
  obtain ⟨e1, e2⟩ := artin_galois_eq_lem_7150 mvpoly_poly_eq_lem_1066 D₀.PolynomialRingsNs272
  have matrix_linear_le_lem_1054 := (matrix_linear_eq_lem_10164 mvpoly_poly_eq_lem_1066 D₀.PolynomialRingsNs272).2.1 (G.f.val_fld_6206 _ _ _ _ _ _ _ _ _ D₀.model (sp g M core_arithmetic_le_lem_4034 _ _ D₀)).1
  obtain ⟨c1, supp_coeff_eq_lem_16⟩ := polynomial_rings_prop_lem_30 H complex_analytic_eq_of_nat_deg_lem l.val_fld_3830 G.f l.val_fld_1450 k.val_fld_4834 b.hB1 b.val_fld_5832 b.val_fld_6416 matrixDef_896 us
    (polynomial_rings_eq_lem_3550 H G.f.val_fld_528 G.f.val_fld_3590 l.val_fld_3830 b.hB1 b.val_fld_5832 complex_analytic_eq_of_nat_deg_lem) tac_step_4 hM dvd_rfl D s1 hN V coreArithmeticDef_800
  obtain ⟨-, 𝔶, SchemesCurvesNs588, v1, v2, v3, -⟩ := us g n M _ _ tac_step_4 D
  have sY : D.PolynomialRingsNs272 (up (absDef_574 g (n + 1)) D.θ sumDef_8 (convex_measure_eq_lem g n)) := ⟨𝔶, SchemesCurvesNs588, v1, v2, v3⟩
  have matrix_linear_le_lem_2338 := fun p (h : p ∈ convex_measure_eq_lem g n) => (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem h).1
  have c2 := polynomial_rings_prop_lem_1244 (s1.sub _ sY).1.1 c1
  have st : ∀ W, F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 W → ∀ p ∈ convex_measure_eq_lem g n, ∀ t, sumDef_8 p + combinatoricsGraphDef_12 g n t ∈ W ↔ sumDef_8 p ∈ W :=
    fun W c p hp t => witt_subspace_mem_lem_272 c (matrix_linear_le_lem_2338 p hp) (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t)
      ((matrix_linear_iff_lem_686 H l.val_fld_3830 D (matrix_linear_le_lem_2338 p hp) (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t)).2 ⟨1, one_mem _, t, (core_arithmetic_eq_lem_248 _).symm⟩)
  simp only [IsMvpolyPolyLogHeightIffPred, IsNcardAbsExistsPred34, IsMvpolyPolyExistsPred56, IsAbsExistsPred46, abelian_heights_eq_lem_2088]
  refine ⟨⟨{Q | (∃ j, Q.IsHomogeneous j) ∧ ∀ T ∈ up (absDef_574 g (n + 1)) D.θ sumDef_8 V, eval (co M T) Q = 0}, fun Q h => h.1,
    fun p hp t => ?_⟩, ?_⟩
  · rw [← matrix_linear_iff_of_matrix_lem_58 matrix_linear_le_lem_2338 c1 hp, ← st _ c2 p hp t]
    refine ⟨fun h Q x => x.2 _ h, fun h => by_contra fun x => ?_⟩
    obtain ⟨_, ⟨j, Q, witt_subspace_eq_lem_336, -, rfl⟩, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := polynomial_rings_exists_lem_650 ((linear_recurrence_iff_lem_94 b tac_step_4).1 c2).1 (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t) x
    exact matrix_linear_ne_zero_lem_334 (h Q ⟨⟨j, witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182⟩)
  rintro δ Dg AbelianHeightsNs252 h0 ⟨K, _, 𝒢, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, coreArithmeticDef_2818⟩
  have am : ∀ (x : tensorLiouvilleDef_74 g (n + 1) M → ℂ) β β', aeval x (monomial β (1 : K) - monomial β' 1) = 0 ↔ mvpolyPolySumDef_62 x β = mvpolyPolySumDef_62 x β' :=
    fun x β β' => by simp only [map_sub, aeval_monomial, map_one, one_mul, sub_eq_zero, mvpolyPolySumDef_62]
  have linear_recurrence_eq_lem_320 : ∀ Q ∈ 𝒢 ∪ {Q | ∃ β β', IsDegExistsPred g n M β β' ∧ Q = monomial β 1 - monomial β' 1},
      (∃ j ≤ δ + n + 1, Q.IsHomogeneous j) ∧ ∀ m, Height.logHeight₁ (Q.coeff m) ≤ AbelianHeightsNs252 * Module.finrank ℚ K := by
    rintro Q (h | ⟨β, β', x, rfl⟩)
    · exact ⟨(linear_recurrence_eq_lem_500 Q h).1.imp fun j y => ⟨by omega, y.2⟩, (linear_recurrence_eq_lem_500 Q h).2⟩
    · refine ⟨⟨n + 1, by omega, (isHomogeneous_monomial _ x.1).sub (isHomogeneous_monomial _ x.2.1)⟩, fun m =>
        le_trans (le_of_eq ?_) (by positivity : (0 : ℝ) ≤ _)⟩
      classical
      simp only [coeff_sub, coeff_monomial]
      split_ifs <;> simp
  obtain ⟨ω, ⟨n1, polynomial_rings_not_lem_24, -⟩, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := artin_galois_prop_of_mvpoly_poly_lem_428 z lv D₀ e d1 d2 h0 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 (Z := up (absDef_574 g (n + 1)) D.θ sumDef_8 V) (by
    rw [linear_recurrence_eq_lem_154 H complex_analytic_eq_of_nat_deg_lem l.val_fld_3830 coreArithmeticDef_2492 D (computable_eq_lem_108 coreArithmeticDef_800)]
    refine Set.Subset.antisymm ?_ fun T h => ?_
    · rintro _ ⟨γ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
      have m := matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p (computable_eq_lem_108 coreArithmeticDef_800 hp)) t
      refine ⟨H.mvpoly_poly_val_exists_lem_10 ((coreArithmeticDef_2492.mem γ).1 a).1 m, fun Q h => ?_⟩
      obtain ⟨j, -, y⟩ := (linear_recurrence_eq_lem_320 Q h).1
      refine artin_galois_eq_zero_of_mvpoly_poly_lem_62 y (((coreArithmeticDef_2492.mem γ).1 a).2 _ m) ?_
      rcases h with h | ⟨β, β', x, rfl⟩
      exacts [(coreArithmeticDef_2818 p (computable_eq_lem_108 coreArithmeticDef_800 hp) t).1 hp Q h, (am _ _ _).2 (x.2.2 p (computable_eq_lem_108 coreArithmeticDef_800 hp) t)]
    · obtain ⟨p, hp, t, x⟩ := abelian_heights_exists_lem_188 H complex_analytic_eq_of_nat_deg_lem b.hB1 h.1 (coreArithmeticDef_2492.off T h.1).2 fun β β' x => (am _ _ _).1 (h.2 _ (Or.inr ⟨β, β', x, rfl⟩))
      obtain ⟨γ, a, y⟩ := coreArithmeticDef_2492.sep _ (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) t) T h.1 (x ▸ combinatorics_graph_eq_lem_5790 _)
      exact ⟨γ, a, _, ⟨p, (coreArithmeticDef_2818 p hp t).2 fun Q q => x ▸ h.2 Q (Or.inl q), t, rfl⟩, y⟩)
  rw [e2] at abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128
  have of := fun W => abs_subset_lem_30 G l k b tac_step_4 s1 matrix_linear_le_lem_1054 c2 (W := W)
  have sub : {W | OptimalSubvarieties.Optimal (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) V W} ⊆ (fun W' => IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ)
      {p ∈ convex_measure_eq_lem g n | sumDef_8 p ∈ W'}) '' _ := fun W o => let ⟨⟨W', x, y, _⟩, _⟩ := supp_coeff_eq_lem_16 W o; ⟨W', (of W' x).1, y.symm⟩
  refine ⟨(abelianHeightsDef_260.image _).subset sub, le_trans (by
    exact_mod_cast ((Set.ncard_le_ncard sub (abelianHeightsDef_260.image _)).trans (Set.ncard_image_le abelianHeightsDef_260)).trans complexAnalyticDef_38) n1, fun W o => ?_⟩
  obtain ⟨⟨W', x1, -, core_arithmetic_le_lem_5916⟩, core_arithmetic_le_lem_306⟩ := supp_coeff_eq_lem_16 W o
  refine ⟨fun c => ?_, ?_⟩
  · obtain ⟨j, Q, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := mvpoly_poly_exists_lem_300 (x := fun T => co M T ∘ c) (abelianHeightsDef_260.subset (Set.sep_subset _ fun W' =>
      F.dim (absDef_574 g (n + 1)) (F.polynomial_rings_iff_lem_218 (co M)) W' = OptimalSubvarieties.dim (convex_measure_eq_lem g n) (IsSubmoduleAbsSumExistsPred2 Γ n) W + 1))
      ((Set.ncard_le_ncard (Set.sep_subset _ _) abelianHeightsDef_260).trans complexAnalyticDef_38) fun W' h => by
        have := (complexAnalyticDef_128 W' h.1).1
        rw [e1, h.2] at this
        exact this c
    refine ⟨j, Q, le_trans (by exact_mod_cast p1) polynomial_rings_not_lem_24, p2, core_arithmetic_ne_zero_lem_70, fun p hp t => ?_⟩
    obtain ⟨W', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := core_arithmetic_le_lem_306 p hp
    exact matrix_linear_le_lem_512 _ ⟨W', ⟨(of W' core_arithmetic_le_lem_1694).1, (complex_analytic_eq_lem_128 G l k b tac_step_4 core_arithmetic_le_lem_1694.1).2.trans (congrArg (· + 1) h_val_hyp_172)⟩,
      (st W' core_arithmetic_le_lem_1694.1.1 p (computable_eq_lem_108 o.1.1 hp) t).2 y2⟩
  · obtain ⟨_, core_arithmetic_le_lem_1694, 𝔥, T, y2, h_val_hyp_172, rfl⟩ := (complexAnalyticDef_128 W' (of W' x1).1).2
    rw [(of W' x1).2] at core_arithmetic_le_lem_1694
    have cS := (s1.sub _ core_arithmetic_le_lem_1694.1.1).1.1
    have IsWittSubspaceLtPred50 := abs_mem_lem_6 matrix_linear_le_lem_2338 cS (core_arithmetic_le_lem_1694.2 ⟨sY, x1.2.1.trans fun _ ⟨a, p, hp, x⟩ => ⟨a, p, computable_eq_lem_108 coreArithmeticDef_800 hp, x⟩⟩)
    refine ⟨_, core_arithmetic_le_lem_5916 _ ⟨fun _ h => h.1, IsWittSubspaceLtPred50.symm ▸ core_arithmetic_le_lem_1694.1.1⟩ (IsWittSubspaceLtPred50.symm ▸ core_arithmetic_le_lem_1694), 𝔥, ω, n1, h_val_hyp_172, congrArg _ (Set.ext fun p =>
      and_congr_right fun hp => ?_)⟩
    rw [← st _ cS p hp 0, ← (((l.val_fld_3830 g _).2.2 T y2.1).2.2.1 𝔥 y2).2]
    refine ⟨fun ⟨γ, a, T', x, y⟩ => ⟨T', x, y ▸ ((coreArithmeticDef_2492.mem γ).1 a).2 T' x.1⟩, fun ⟨T', x, y⟩ => ?_⟩
    obtain ⟨γ, a, w⟩ := coreArithmeticDef_2492.sep T' x.1 _ (matrix_linear_mem_lem_548 H (matrix_linear_le_lem_2338 p hp) 0) y
    exact ⟨γ, a, T', x, w⟩
end OptimalSubvarieties.PolynomialRingsNs58
