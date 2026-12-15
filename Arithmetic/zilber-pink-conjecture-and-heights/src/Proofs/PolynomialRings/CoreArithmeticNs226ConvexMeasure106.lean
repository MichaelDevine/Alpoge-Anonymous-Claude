import Proofs.PolynomialRings.CoreArithmeticNs226CoreArithmetic352

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.Z.CoreArithmeticNs226
open PureShimura PureShimura.Z PureShimura.Z.CoreArithmeticNs226 Matrix Complex MvPolynomial Filter Topology Metric PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.Z.ConvexMeasureSitesNs
open MatrixLinearNs2372.F (linear_recurrence_le_lem)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (CoreArithmeticNs1730 matrixMatrixDef_4 IsDiffAbsExistsPred)
variable {s : ℕ} {w : LinearRecurrenceNs138 s} {D : PolynomialRingsNs280} {c : ComplexAnalyticNs30 D} {k : ℕ}
section
variable {G x y z t u v j R : ℕ}
lemma convexMeasureDef_106 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) : x + y + z * t ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul c d, Nat.zero_le (G ^ 3)]
lemma polynomial_rings_le_lem_8 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : x + y + z ≤ (G + 3) ^ 3 := by nlinarith [Nat.zero_le (G ^ 3), Nat.zero_le (G ^ 2)]
lemma polynomial_rings_not_lem_24 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) : 2 * (x * (1 + 2 * y) + z) ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul a b, Nat.zero_le (G ^ 3)]
lemma polynomial_rings_le_lem_1608 (a : x ≤ G) : 8 * x ^ 2 ≤ (G + 3) ^ 3 := by nlinarith [Nat.pow_le_pow_left a 2, Nat.zero_le (G ^ 3)]
lemma polynomial_rings_le_lem_1756 (a : x ≤ G) (b : y ≤ G) (c : z ≤ G) (d : t ≤ G) (e : u ≤ G) : x * y * z + t + u * z ≤ (G + 3) ^ 3 := by
  nlinarith [Nat.mul_le_mul (Nat.mul_le_mul a b) c, Nat.mul_le_mul e c]
lemma polynomial_rings_le_lem_1080 (a : x ≤ G + 3) (b : y ≤ G) (c : z ≤ G) : x * (y * z) ≤ (G + 3) ^ 3 :=
  (Nat.mul_le_mul a (Nat.mul_le_mul (b.trans le_self_add) (c.trans le_self_add))).trans_eq (pow_three _).symm
lemma coreArithmeticDef_2748 (h : x ≤ (A j R + 3) ^ 3) : x ≤ A (j + 1) R := (polyDef_8 h).trans_eq (core_arithmetic_eq_lem_4466 j R).symm
lemma ArtinGaloisNs1958 {k : ℕ} (h : x ≤ A j y) (l : y ≤ A k R) : x ≤ A (j + k) R := h.trans ((mono_le_lem_88 j l).trans_eq (mono_eq_lem_66 j k R))
lemma artinGaloisDef_34 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (h : x ≤ (F^[j] R + 3) ^ 3) : x ≤ F^[j + 1] R := polynomial_rings_le_lem_1638 g ((polyDef_8 h).trans (core_arithmetic_le_lem_4240 (by omega) _))
end
attribute [local irreducible] A
lemma abelian_heights_le_lem_14 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {R X n s ρ m k e e₁ τ : ℕ} (hn : n ≤ R) (hs : s ≤ R) (hk : k ≤ R) (he : e ≤ R) (hτ : τ ≤ R) (hρ : ρ ≤ A 1 n)
    (hm : m ≤ A 1 (s + ρ)) (h1 : e₁ ≤ A 2 (s + ρ + n)) {q e' : ℕ} (hq : q + e' ≤ F^[3] (R + ρ + e₁ * (k * (1 + 2 * τ) + e))) :
    F (R + q) ≤ F^[9] R ∧ ∀ j, j ≤ 8 * (2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) ^ 2 →
      m * (2 * (k * (1 + 2 * τ) + e)) * j + ρ + e' * j ≤ F^[9] (R + X) := by
  have a1 : ρ ≤ A 1 R := hρ.trans (mono_le_lem_88 1 hn)
  have a2 : s + ρ + n ≤ A 2 R := coreArithmeticDef_2748 (polynomial_rings_le_lem_8 (hs.trans (matrix_linear_le_lem_576 1 R)) a1 (hn.trans (matrix_linear_le_lem_576 1 R)))
  have polynomial_rings_le_lem_1128 : m ≤ A 3 R := ArtinGaloisNs1958 hm (le_self_add.trans a2)
  have polynomial_rings_le_lem_1056 : 2 * (k * (1 + 2 * τ) + e) ≤ A 1 R := polyDef_8 (polynomial_rings_not_lem_24 hk hτ he)
  have polynomial_rings_exists_lem_148 : A 1 R ≤ A 4 R := core_arithmetic_le_lem_4240 (by omega) R
  have a7 : q + e' ≤ F^[4] R := hq.trans (g.mono.iterate 3 ((coreArithmeticDef_2748 (convexMeasureDef_106 (matrix_linear_le_lem_576 4 R) (a1.trans polynomial_rings_exists_lem_148) (ArtinGaloisNs1958 h1 a2)
    (((Nat.le_mul_of_pos_left _ two_pos).trans polynomial_rings_le_lem_1056).trans polynomial_rings_exists_lem_148))).trans (card_abs_le_lem_6 g (by omega) R)))
  refine ⟨(g.mono (artinGaloisDef_34 g (polynomial_rings_le_lem_8 (polynomial_rings_le_lem_860 g (Nat.zero_le 4) R) (le_self_add.trans a7) (Nat.zero_le _)))).trans
    ((Function.iterate_succ_apply' F 5 R).ge.trans (polynomial_rings_le_lem_860 g (by omega) R)), fun j hj => ?_⟩
  have y : ∀ j, R ≤ A j (R + X) := fun j => le_self_add.trans (matrix_linear_le_lem_576 j _)
  have polynomial_rings_eq_lem_4406 : (X + 2) * (R * (X + 2) ^ R) ≤ A 2 (R + X) :=
    coreArithmeticDef_2748 (polynomial_rings_le_lem_1080 (Nat.add_le_add (le_add_self.trans (matrix_linear_le_lem_576 1 _)) (by omega)) (y 1) (tensorPower (by omega) (by omega)))
  have polynomial_rings_exists_lem_690 : 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R ≤ A 4 (R + X) := (mul_assoc _ _ _).trans_le (coreArithmeticDef_2748 (polynomial_rings_le_lem_1080 (by omega) (y 3)
    ((tensorPower (polynomial_rings_eq_lem_4406.trans le_self_add) ((y 2).trans le_self_add)).trans_eq (core_arithmetic_eq_lem_4466 2 _).symm)))
  have up : ∀ {a j}, j ≤ 9 → a ≤ A j (R + X) → a ≤ F^[4] (R + X) := fun h l => l.trans ((card_abs_le_lem_6 g h _).trans (polynomial_rings_le_lem_860 (j := 1) g (by omega) _))
  exact (artinGaloisDef_34 g (polynomial_rings_le_lem_1756 (up (by omega) (polynomial_rings_le_lem_1128.trans (mono_le_lem_88 3 le_self_add))) (up (by omega) (polynomial_rings_le_lem_1056.trans (mono_le_lem_88 1 le_self_add)))
    (up (by omega) (hj.trans (coreArithmeticDef_2748 (polynomial_rings_le_lem_1608 polynomial_rings_exists_lem_690)))) (up (by omega) (a1.trans (mono_le_lem_88 1 le_self_add)))
    (le_add_self.trans (a7.trans (g.mono.iterate 4 le_self_add))))).trans (polynomial_rings_le_lem_860 g (by omega) _)

theorem sum_eq_lem_52 (finrankDef_12 : ComplexAnalyticNs6.ArtinGaloisStruct8) (cn : IsDiffAbsExistsPred) (det_norm_eq_lem_14 : complexAnalyticDef_18) (artin_galois_eq_lem_6632 : CoreArithmeticNs2176) (complex_analytic_eq_lem_536 : IsSumEventuallyPred4) (core_arithmetic_eq_of_matrix_lem_476 : CoreArithmeticNs2850) : IsComplexAnalyticEqPred28 := by
  intro pow wn cont_eq_lem_72 tb idealSubmoduleDef D C c F R matrixLinearDef_1292 core_arithmetic_prop_lem_1676 p₁ hp₁ c₁ s X I n₁ PolynomialRingsNs1846 h_step_hyp_9566
  obtain ⟨-, sz, k, h_step_hyp_3140, polynomial_rings_iff_lem_218⟩ := core_arithmetic_prop_lem_1676.sz
  have ex : ∀ {p}, p ∈ D.X → C.θ 3 p c₁ ≠ 0 → PolynomialRingsNs852 (linear_recurrence_le_lem (C.θ 3) c₁ p) I → ∀ {M a} {𝒜 : Fin (a + 1) → CoreArithmeticNs1920 D.n ℚ}, ConvexMeasureCellNs8 M 𝒜 → 𝒜 0 = 1 →
      ∃ c₀, C.θ M p c₀ ≠ 0 ∧ ∃ β z, AnalyticAt ℂ β (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ∧ SchemesCurvesNs922 c z 𝒜 c₀ β (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I) ∧
        CoreArithmeticNs3758 c (C.θ 3) c₁ p I z := fun {p} hp p1 bas {M a 𝒜} L PolynomialRingsNs498 => by
    obtain ⟨c₀, p0⟩ := Function.ne_iff.1 ((IsAbsAbsLePred L C).model.ne p hp)
    have b : PolynomialRingsNs852 (IsConvexMeasureLePred C M 𝒜 c₀ p) fun b => .inr (0, c₁, I b) := by
      rw [PolynomialRingsNs852, show (IsConvexMeasureLePred C M 𝒜 c₀ p ∘ fun b => .inr (0, c₁, I b)) = _ from congrArg (· ∘ I) (polynomial_rings_eq_lem_2382 PolynomialRingsNs498 c₁ p)]
      exact ⟨bas.1, fun j => ((core_arithmetic_eq_of_matrix_lem_476 D C M _ 𝒜 c₀ L p hp p0).2 c₁ j p1).adjoin_of_forall_isAlgebraic
        (by rintro _ ⟨⟨j, rfl⟩, -⟩; exact bas.2 j)⟩
    obtain ⟨f, linear_recurrence_eq_lem_96, hf⟩ := PureShimura.Z.A.coeffSumDef_2 s _ _ _ b
    obtain ⟨β, h, v, -⟩ := hf _ artin_galois_eq_lem_7946 linear_recurrence_eq_lem_96
    obtain ⟨e, z, l, r⟩ := matrix_linear_eq_lem_6612 (c := c) artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 L PolynomialRingsNs498 hp p0 h (v.self_of_nhds artin_galois_eq_lem_7946).symm
    rw [e] at h l
    exact ⟨c₀, p0, β, z, h.1, l, r⟩
  obtain ⟨_, _, _, l1, -⟩ := core_arithmetic_prop_lem_1676.fin 1 one_pos
  obtain ⟨-, -, -, z, -, -, matrix_linear_le_of_matrix_lem_2⟩ := ex hp₁ n₁ h_step_hyp_9566 l1.lv.1 l1.lv.2
  obtain ⟨v1, v2, -⟩ := c.bij.2 p₁ hp₁
  have matrixMatrixDef_208 : z (linear_recurrence_le_lem (C.θ 3) c₁ p₁ ∘ I) ∈ c.Ω := matrix_linear_le_of_matrix_lem_2.2.1 ▸ v1
  obtain ⟨U, matrix_linear_prop_lem_2132, h_step_hyp_32290, deriv_norm_integral_le_lem_2⟩ := complex_analytic_eq_lem_536 D 3 _ _ _ three_pos dvd_rfl (polynomial_rings_eq_lem_3516 C) c s _ I z c₁ p₁ hp₁ h_step_hyp_9566 matrix_linear_le_of_matrix_lem_2.1 matrix_linear_le_of_matrix_lem_2.2.1 n₁ matrix_linear_le_of_matrix_lem_2.2.2
  obtain ⟨ρ, hρ, g, ind, tb⟩ := tb D c U p₁ matrix_linear_prop_lem_2132
  have good : ∀ᶠ w in 𝓝 (linear_recurrence_le_lem (C.θ 3) c₁ p₁ ∘ I), AnalyticAt ℂ z w ∧ z w ∈ c.Ω ∧ (∀ᶠ w' in 𝓝 w, c.pt (z w') ∈ D.submoduleAbsDef U p₁) ∧
      CoreArithmeticStepNs2 (linear_recurrence_le_lem (C.θ 3) c₁ p₁) I (fun w => linear_recurrence_le_lem (C.θ 3) c₁ (c.pt (z w))) w ∧ C.θ 3 (c.pt (z w)) c₁ ≠ 0 ∧ ‖c.pt (z w)‖ ≤ X + 1 :=
    matrix_linear_le_of_matrix_lem_2.1.eventually_analyticAt.and ((matrix_linear_le_of_matrix_lem_2.1.continuousAt.eventually (c.op.1.mem_nhds matrixMatrixDef_208)).and (h_step_hyp_32290.eventually_nhds.and (matrix_linear_le_of_matrix_lem_2.2.2.ev.and
      (((polynomial_rings_eq_lem_5420 finrankDef_12 ((polynomial_rings_eq_lem_3516 C).artin_galois_prop_lem_1672 c₁) matrix_linear_le_of_matrix_lem_2.1 matrixMatrixDef_208).continuousAt.eventually_ne (by simpa only [matrix_linear_le_of_matrix_lem_2.2.1, v2] using n₁)).and
        (((c.matrix_linear_eq_lem_6810.1 _ matrixMatrixDef_208).continuousAt.comp matrix_linear_le_of_matrix_lem_2.1.continuousAt).norm.eventually_le_const (by
          simpa only [Function.comp_apply, matrix_linear_le_of_matrix_lem_2.2.1, v2] using PolynomialRingsNs1846.trans_lt (lt_add_one _)))))))
  obtain ⟨q₀, ⟨ρ', σ, P, polynomial_rings_lt_lem_158⟩, submoduleDef_162⟩ := ((wn s c.N ρ (fun a w => D.detDef_26 (g a) (c.pt (z w))) z _
    (fun a => polynomial_rings_eq_lem_5420 finrankDef_12 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _) matrix_linear_le_of_matrix_lem_2.1 matrixMatrixDef_208) matrix_linear_le_of_matrix_lem_2.1 (deriv_inj_prop_lem_4 finrankDef_12 (polynomial_rings_eq_lem_3516 C) hp₁ n₁ matrix_linear_le_of_matrix_lem_2) fun b h => ind b (deriv_norm_integral_le_lem_2 ρ g b h)).and_eventually
      good.eventually_nhds).exists
  obtain ⟨w, ⟨⟨norm_abs_le_lem_50, matrixMatrixDef_208, h_step_hyp_32290, sc, p1, PolynomialRingsNs1210⟩, polynomial_rings_lt_lem_158⟩, IsSumEqZeroPred24⟩ := den h_step_hyp_9566.1 (submoduleDef_162.and ((matrix_det_eq_lem_192 analyticAt_const
    (poly_mem_lem_2 (g := g) (P := P) (σ := σ) finrankDef_12 cn submoduleDef_162.self_of_nhds.1 submoduleDef_162.self_of_nhds.2.1)).continuousAt.eventually_ne polynomial_rings_lt_lem_158))
  obtain ⟨p, tensor_liouville_eq_lem⟩ : ∃ p, c.pt (z w) = p := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_le_lem_1694, primeSpectrumIdealPrimeSpectrumDef_10⟩ := sc.2.self_of_nhds
  have hp := complex_analytic_mem_lem_156 matrixMatrixDef_208
  have coreArithmeticDef_610 := (c.bij.1 _ matrixMatrixDef_208).2.symm
  have matrix_linear_eq_lem_7568 := h_step_hyp_32290.self_of_nhds
  beta_reduce at core_arithmetic_le_lem_1694 primeSpectrumIdealPrimeSpectrumDef_10
  rw [tensor_liouville_eq_lem] at core_arithmetic_le_lem_1694 primeSpectrumIdealPrimeSpectrumDef_10 hp coreArithmeticDef_610 matrix_linear_eq_lem_7568 p1 PolynomialRingsNs1210
  subst primeSpectrumIdealPrimeSpectrumDef_10
  obtain ⟨y2, bas⟩ := gen h_step_hyp_9566 core_arithmetic_le_lem_1694 IsSumEqZeroPred24
  have re := tensor_liouville_eq_of_matrix_lem_4 core_arithmetic_le_lem_1694 y2
  have matrix_linear_le_of_matrix_lem_2 : CoreArithmeticNs3758 c (C.θ 3) c₁ p I z := ⟨norm_abs_le_lem_50, coreArithmeticDef_610, by rw [CoreArithmeticStepNs2, IsArtinGaloisLtPred22, re]; exact sc⟩
  have h_step_hyp_40694 : D.submoduleAbsDef U p₁ = D.submoduleAbsDef U p := Set.ext fun y => and_congr_right fun _ =>
    ⟨fun h => sub_sub_sub_cancel_right y p p₁ ▸ sub_mem h matrix_linear_eq_lem_7568.2, fun h => sub_add_sub_cancel y p p₁ ▸ add_mem h matrix_linear_eq_lem_7568.2⟩
  obtain ⟨C₁, e₁, h1, tb⟩ := tb p matrix_linear_eq_lem_7568 s ρ ρ' σ P
  rw [h_step_hyp_40694] at tb h_step_hyp_32290
  obtain ⟨T, hT, t0⟩ := (polynomial_rings_eq_lem_3516 C).model.polynomial_rings_prop_of_mvpoly_poly_lem_412 p hp
  obtain ⟨e, he, u₀, mvpoly_poly_ideal_mem_lem_34, hs, hu⟩ := core_arithmetic_prop_lem_1676.mul
  obtain ⟨m, hm, cont_eq_lem_72⟩ := cont_eq_lem_72 s ρ
  obtain ⟨q, e', C', q0, hq, idealSubmoduleDef⟩ := idealSubmoduleDef D C c F R matrixLinearDef_1292 core_arithmetic_prop_lem_1676 _ (c.bij.2 p hp).1 ρ (e₁ * (k * (1 + 2 * T.card) + e))
  have K := coreArithmeticDef_352 (c₁ := c₁) finrankDef_12 cn (polynomial_rings_eq_lem_3516 C) hp hT cont_eq_lem_72 tb idealSubmoduleDef
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := abelian_heights_le_lem_14 (X := X) matrixLinearDef_1292 (le_self_add.trans sz) (by
    simpa using (Fintype.card_le_of_injective I (.of_comp IsSumEqZeroPred24.injective)).trans ((Fintype.card_fin _).trans_le (le_add_self.trans sz)))
    h_step_hyp_3140 he ((card_finset_fin_le T).trans (le_add_self.trans sz)) hρ hm h1 hq
  obtain ⟨u, J⟩ := matrix_linear_mem_of_norm_lem_8 cn det_norm_eq_lem_14 polynomial_rings_iff_lem_218 mvpoly_poly_ideal_mem_lem_34 hu (1 + 2 * T.card) (|C₁| ^ (k * (1 + 2 * T.card) + e) * |C'|) (by positivity)
  generalize |C₁| ^ (k * (1 + 2 * T.card) + e) * |C'| = C₀, 2 * (k * (1 + 2 * T.card) + e) = n at K J polynomial_rings_not_lem_24
  obtain ⟨M, a, 𝒜, CoreArithmeticNs1946, polynomial_rings_iff_lem_290⟩ := core_arithmetic_prop_lem_1676.fin q q0
  obtain ⟨L, PolynomialRingsNs498⟩ := CoreArithmeticNs1946.lv
  obtain ⟨c₀, p0, β, z', h, l, b⟩ := ex hp p1 bas L PolynomialRingsNs498
  have f1 := polynomial_rings_lt_lem_232 (θ := C.θ 3) (g := g) (P := P) (σ := σ) (T := T) (c₁ := c₁) n
  have statement_type_bridge := fun z' (b : CoreArithmeticNs3758 c (C.θ 3) c₁ p I z') γ => sum_eventually_lem_6 (W := D.submoduleAbsDef U p) f1
    ((polynomial_rings_eq_lem_6394 PureShimura.Z.A.coeffSumDef_2 artin_galois_eq_lem_6632 (polynomial_rings_eq_lem_3516 C) hp p1 bas matrix_linear_le_of_matrix_lem_2 b).fun_comp fun v => c.cd (arithmeticAction γ (c.pt v)))
  have core_arithmetic_eq_zero_lem_70 : ∀ z', CoreArithmeticNs3758 c (C.θ 3) c₁ p I z' → c.pt (z' (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I)) = p := fun z' b => b.2.1 ▸ (c.bij.2 p hp).2.1
  obtain ⟨_, _, gp, -⟩ := (cn D).2.2.2.2
  have mu : ∀ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ y ∈ D.X, matrixMatrixDef_4 D y ^ e * ‖(D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D δ) y)⁻¹ ^ (2 * e)‖ = matrixMatrixDef_4 D (arithmeticAction δ y) ^ e := fun δ d y o => by
    obtain ⟨ideal_zmod_eventually_lem, -, mvpolyPolyDef_950⟩ := CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 d) o
    rw [← mvpolyPolyDef_950, norm_pow, norm_inv, pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 ideal_zmod_eventually_lem), one_pow, mul_one]
  have inj : Function.Injective fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => (⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩ : D.core_arithmetic_eq_of_matrix_lem_476 3) := fun _ _ k => Subtype.ext (congrArg Subtype.val k :)
  have matrixLinearDef_936 := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => pow_pos (gp _ (polynomial_rings_mem_lem_224 γ.2 hp)).1 e
  have s1 := (mvpoly_poly_ideal_mem_lem_34.comp_injective inj).hasSum.mul_left ((1 + ‖p‖) ^ e)
  have s2 := Summable.of_nonneg_of_le (fun γ => (matrixLinearDef_936 γ).le) (fun γ => hu p hp ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩) s1.summable
  obtain ⟨x, x1, matrix_linear_eq_lem_8048⟩ := complex_analytic_eventually_lem_34 h ρ
  obtain ⟨δ, j, hj, nz⟩ := matrixMatrixDef_14 pow (a := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => core_arithmetic_eq_lem_20320 c (D.submoduleAbsDef U p) (coreArithmeticDef_2528 (C.θ 3) g P σ T c₁ n) (complexAnalyticDef_112 c γ z) (linear_recurrence_le_lem (C.θ 3) c₁ p ∘ I))
    (μ := fun δ γ => (D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D δ⁻¹.1) (arithmeticAction γ.1 p))⁻¹ ^ (2 * e)) (B := x ^ e' * (C₀ * ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) p))
    (S := 2 * R * ((X + 2) * (R * (X + 2) ^ R)) ^ R) matrixLinearDef_936 (fun γ => by
      have := coreArithmeticDef_106 K J.1 L PolynomialRingsNs498 polynomial_rings_iff_lem_290 l (A := submodule_eq_lem_354 s) analyticAt_const x1 (fun j _ => matrix_linear_eq_lem_8048.self_of_nhds j) c₁ γ.2
      rw [← l.self_of_nhds.2.2.2, show IsConvexMeasureLePred C M 𝒜 c₀ _ _ = _ from congrFun (polynomial_rings_eq_lem_2382 PolynomialRingsNs498 c₁ _) c₁, core_arithmetic_eq_zero_lem_70 z' b, linear_recurrence_le_lem, div_self p1,
        show of (submodule_eq_lem_354 s _) = 1 from Matrix.ext fun a b => by simp [submodule_eq_lem_354, one_apply, Pi.single_apply, eq_comm], det_one, one_pow,
        one_mul, mul_one, polynomial_rings_eq_lem_4214 cn (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 (core_arithmetic_le_lem_6248 (primeCardDef L) γ.2) hp, ← mul_assoc] at this
      exact (congrArg norm (statement_type_bridge z' b γ).symm).trans_le this) (by
      beta_reduce
      rw [sum_eventually_lem_6 (z := complexAnalyticDef_112 c (1 : D.core_arithmetic_eq_of_matrix_lem_476 M) z) (z' := z) f1 ((norm_abs_le_lem_50.continuousAt.eventually (c.op.1.mem_nhds matrixMatrixDef_208)).mono fun w h =>
        (congrArg c.cd (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 _)).trans (c.bij.1 _ h).2), core_arithmetic_eq_lem_20320, if_pos h_step_hyp_32290, coreArithmeticDef_2528, tensor_liouville_eq_lem]
      exact mul_ne_zero (mul_ne_zero p1 (pow_ne_zero 2 t0)) (pow_ne_zero n polynomial_rings_lt_lem_158))
    (fun δ γ => (mu _ δ⁻¹.2 _ (polynomial_rings_mem_lem_224 γ.2 hp)).trans (by rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950]; rfl)) s2 (by
      have u0 : ∀ γ, 0 ≤ u₀ γ := fun γ => nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) e).trans (hu p hp γ)) (by positivity)
      have c1 := (hasSum_le (fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => hu p hp ⟨γ, core_arithmetic_le_lem_6248 (primeCardDef L) γ.2⟩) s2.hasSum s1).trans
        (mul_le_mul_of_nonneg_left ((tsum_comp_le_tsum_of_inj mvpoly_poly_ideal_mem_lem_34 u0 inj).trans hs) (by positivity))
      have c2 : 1 + ‖p‖ ≤ X + 2 := by linarith
      have matrix_linear_eq_lem_12938 := (gp p hp).1.le
      have combinatoricsGraphDef_634 : (1 + ‖p‖) * 1 ≤ (X + 2) * (R * (X + 2) ^ R * matrixMatrixDef_4 D p) := mul_le_mul c2 ((core_arithmetic_prop_lem_1676.con p hp).1.trans (by gcongr)) one_pos.le
        (by positivity)
      have combinatoricsGraphDef_290 := (pow_le_pow_right₀ (CombinatoricsGraphNs1064.P.matrix_linear_le_lem_14 p) he).trans (pow_le_pow_left₀ (by positivity) ((mul_one _).ge.trans combinatoricsGraphDef_634) R)
      rw [← mul_assoc, mul_pow] at combinatoricsGraphDef_290
      have polynomial_rings_prop_lem_1164 := combinatoricsGraphDef_290.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one matrix_linear_eq_lem_12938 (gp p hp).2.1 he) (by positivity))
      rw [show arithmeticAction (1 : D.core_arithmetic_eq_of_matrix_lem_476 M).1 p = p from CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 p]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right polynomial_rings_prop_lem_1164 (Nat.cast_nonneg (α := ℝ) R)])
  obtain ⟨J', mvpoly_poly_eq_lem_1986⟩ := sum_le_lem_254 J ⟨_, core_arithmetic_le_lem_6248 (primeCardDef L) δ⁻¹.2⟩ (pow_nonneg (tsum_nonneg J.2.2.1) j)
  refine ⟨p, hp, p1, re, M, a, 𝒜, c₀, CoreArithmeticNs1946.mono n1, p0, idealMatrixDetDef (polynomial_rings_eq_of_norm_lem_6 K (ν := fun y => (D.detDef_26 (CombinatoricsGraphNs1064.IsAbsPropPred2 D δ⁻¹.1) y)⁻¹ ^ (2 * e))
    (Ψ₁ := fun y => C₀ * ConvexMeasureNs736 (C.θ 3) (C.𝒯 3) k (1 + 2 * T.card) (arithmeticAction δ⁻¹.1 y) * matrixMatrixDef_4 D (arithmeticAction δ⁻¹.1 y) ^ e) (fun y o =>
    ⟨?_, J.1 _, mvpoly_poly_eq_lem_1986 y o⟩) j) J' L PolynomialRingsNs498 polynomial_rings_iff_lem_290 p1 (polynomial_rings_not_lem_24 _ hj) artin_galois_eq_lem_6632 core_arithmetic_eq_of_matrix_lem_476 hp p0 (fun z z' w e => by rw [f1 z z' w e, e.self_of_nhds])
    (fun z w a o => ((polynomial_rings_prop_lem_1864 finrankDef_12 cn (polynomial_rings_eq_lem_3516 C) n z w a o).mul (((polynomial_rings_eq_lem_5420 finrankDef_12 (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _) a o).inv
      (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (CoreArithmeticNs3500.polynomial_rings_eq_lem_90 δ⁻¹.2) (complex_analytic_mem_lem_156 o)).1).pow _)).pow _) fun z' b' => (tsum_congr fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => ?_).trans_ne nz⟩
  · rw [mul_assoc, mu _ δ⁻¹.2 y o, polynomial_rings_eq_lem_4214 cn (polynomial_rings_eq_lem_3516 C) polynomial_rings_iff_lem_218 (core_arithmetic_le_lem_6248 (primeCardDef L) δ⁻¹.2) o]
  · refine Eq.trans ?_ (congrArg (fun t => (t * _) ^ (j + 1)) (statement_type_bridge z' b' γ))
    change core_arithmetic_eq_lem_20320 _ _ _ (complexAnalyticDef_112 c γ z') _ = (core_arithmetic_eq_lem_20320 _ _ _ (complexAnalyticDef_112 c γ z') _ * _) ^ _
    unfold core_arithmetic_eq_lem_20320
    split_ifs
    · beta_reduce
      rw [(complex_analytic_mem_lem_84 γ.2 (b'.2.1 ▸ (c.bij.2 p hp).1)).2, core_arithmetic_eq_zero_lem_70 z' b']
    · rw [zero_mul, zero_pow j.succ_ne_zero]
end PureShimuraBounds.Z.CoreArithmeticNs226
