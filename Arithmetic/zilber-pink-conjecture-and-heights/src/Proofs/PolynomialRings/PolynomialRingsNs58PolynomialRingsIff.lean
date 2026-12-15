import Proofs.MatrixLinear.PolynomialRingsNs58SchemesCurvesNs450
import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEq
import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}

def IsPolynomialRingsIffPred38 (H : MatrixLinearNs44) : Prop := ∀ g n M c 𝒯, CoreArithmeticNs3170 g M c 𝒯 → ∀ (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) (Γ : Subgroup (IsMultiplicativeSpectrumPoint g)),
  ∀ h ∈ D.polynomial_rings_iff_lem_218, ∃ f ∈ IsSubmoduleAbsSumExistsPred2 Γ n, ∀ p ∈ convex_measure_eq_lem g n, f p = 0 ↔ ∃ γ ∈ IsPrimeAbsMemPred H Γ n, h (sumDef_8 (matrixLinearDef_96 γ p)) = 0

variable (H : MatrixLinearNs44) {γ : IsMultiplicativeSpectrumPoint (g + (n + 1))} {p q : matrixLinearDef_306 g n}
include H
theorem matrix_linear_eq_lem_14052 {r : ℕ} (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (a : MatrixLinearNs1276 γ) {Z : Set (ArtinGaloisNs1088 (g + r))} (IsConvexMeasureExistsPred82 : Z ⊆ absDef_574 g r) :
    abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction γ.1 '' Z) = arithmeticAction γ.1 '' abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) Z := by
  obtain ⟨S, nm⟩ := coreArithmeticDef_2492.fin
  have tensorLiouvilleDef_126 := fun δ h => ((coreArithmeticDef_2492.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, h, _, ⟨z, hz, rfl⟩, rfl⟩
    have k := (nm _ (MatrixLinearNs1276.core_arithmetic_eq_lem_90 a)).1 δ h
    refine ⟨_, ⟨_, k, z, hz, rfl⟩, ?_⟩
    rw [← H.linear_recurrence_eq_lem_954 (tensorLiouvilleDef_126 _ k) a (IsConvexMeasureExistsPred82 hz), ← H.linear_recurrence_eq_lem_954 a (tensorLiouvilleDef_126 δ h) (IsConvexMeasureExistsPred82 hz)]
    congr 2
    group
  · rintro ⟨_, ⟨δ, h, z, hz, rfl⟩, rfl⟩
    have k := (nm γ a).1 δ h
    refine ⟨_, k, _, ⟨z, hz, rfl⟩, ?_⟩
    rw [← H.linear_recurrence_eq_lem_954 a (tensorLiouvilleDef_126 _ k) (IsConvexMeasureExistsPred82 hz), ← H.linear_recurrence_eq_lem_954 (tensorLiouvilleDef_126 δ h) a (IsConvexMeasureExistsPred82 hz), inv_mul_cancel_right]

variable (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred)
include complex_analytic_eq_of_nat_deg_lem
theorem polynomial_rings_eq_zero_lem_310 {f : matrixLinearDef_306 g n → ℂ} (hf : f ∈ IsSubmoduleAbsSumExistsPred2 Γ n) (a : γ ∈ IsPrimeAbsMemPred H Γ n) (h : p ∈ convex_measure_eq_lem g n) (z : f p = 0) :
    f (matrixLinearDef_96 γ p) = 0 := by
  obtain ⟨k, m, s, u, hu, rfl⟩ := hf
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem h
  obtain ⟨γ₀, b, l, x, d⟩ := matrix_linear_exists_lem_1216 H a
  rw [matrix_linear_eq_lem_3916 H d hτ]
  have e : ∀ α ∈ s, artinGaloisDef_1574 m (u α) (arithmeticAction γ₀.1 τ) (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = _ * (_ * artinGaloisDef_1574 m (u α) τ v) :=
    fun α hα => by
      obtain ⟨-, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := ((complex_analytic_eq_of_nat_deg_lem g).2 Γ k m (u α)).1 (hu α hα)
      exact (core_arithmetic_eq_lem_9840 _ (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ l).trans (congrArg _ (mvpolyPolyDef_950 γ₀ b τ hτ v))
  simp only [artinGaloisDef_1574] at e z ⊢
  generalize (toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) = w at e ⊢
  have e0 : complexAnalyticDef_42 (-(m * matrixLinearDef_44 (arithmeticAction γ₀.1 τ) w)) ≠ 0 := exp_ne_zero _
  refine (mul_eq_zero.1 ?_).resolve_right e0
  rw [Finset.sum_mul, ← mul_zero (complexAnalyticDef_42 (m * ((fun i => (l i : ℝ)) ⬝ᵥ J (Fin g) ℝ *ᵥ toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v : ℝ)) *
    (den γ₀.1 τ).det ^ k * complexAnalyticDef_42 (-(m * matrixLinearDef_44 τ v))), ← z, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α hα => by linear_combination (∏ j, y j ^ α j) * e α hα

variable (val_fld_5106 : IsMatrixLinearIffPred6) (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n))
include val_fld_5106 coreArithmeticDef_2492
theorem linear_recurrence_eq_lem_154 {Y : Set (matrixLinearDef_306 g n)} (hY : Y ⊆ convex_measure_eq_lem g n) : up (absDef_574 g (n + 1)) D.θ sumDef_8 Y =
    abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g (n + 1) M) {T | ∃ p ∈ Y, ∃ t, T = sumDef_8 p + combinatoricsGraphDef_12 g n t} := by
  ext T
  constructor
  · rintro ⟨h, p, hp, e⟩
    obtain ⟨δ, a, t, e⟩ := (matrix_linear_iff_lem_686 H val_fld_5106 D (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem (hY hp)).1 h).1 e
    exact ⟨δ, a, _, ⟨p, hp, t, rfl⟩, e⟩
  · rintro ⟨δ, a, _, ⟨p, hp, t, rfl⟩, rfl⟩
    have m := (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem (hY hp)).1
    have m' := H.mvpoly_poly_val_exists_lem_10 ((coreArithmeticDef_2492.mem δ).1 a).1 (matrix_linear_mem_lem_548 H m t)
    exact ⟨m', p, hp, (matrix_linear_iff_lem_686 H val_fld_5106 D m m').2 ⟨δ, a, t, rfl⟩⟩

theorem polynomial_rings_eq_lem_4162 (a : γ ∈ IsPrimeAbsMemPred H Γ n) {Y : Set (matrixLinearDef_306 g n)} (hY : Y ⊆ convex_measure_eq_lem g n) :
    up (absDef_574 g (n + 1)) D.θ sumDef_8 (matrixLinearDef_96 γ '' Y) = arithmeticAction γ.1 '' up (absDef_574 g (n + 1)) D.θ sumDef_8 Y := by
  rw [linear_recurrence_eq_lem_154 H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D hY, linear_recurrence_eq_lem_154 H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D (by rintro _ ⟨p, hp, rfl⟩; exact (matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a (hY hp)).1),
    ← matrix_linear_eq_lem_14052 H coreArithmeticDef_2492 a.1.1 (by rintro _ ⟨p, hp, t, rfl⟩; exact matrix_linear_mem_lem_548 H (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem (hY hp)).1 t)]
  have k : ∀ p ∈ Y, ∃ u, ∀ t, sumDef_8 (matrixLinearDef_96 γ p) + combinatoricsGraphDef_12 g n t = arithmeticAction γ.1 (sumDef_8 p + combinatoricsGraphDef_12 g n (u + t)) := fun p hp => by
    have m := (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem (hY hp)).1
    exact (matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a (hY hp)).2.imp fun u e t => by rw [e, ← matrix_linear_mem_lem_2532 H a.1.1 (matrix_linear_mem_lem_548 H m u), matrix_linear_eq_lem_6334 H m]
  congr 1
  ext T
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, t, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, _, rfl⟩, (e t).symm⟩
  · rintro ⟨_, ⟨p, hp, t, rfl⟩, rfl⟩
    obtain ⟨u, e⟩ := k p hp
    exact ⟨_, ⟨p, hp, rfl⟩, t - u, by rw [e, add_sub_cancel]⟩

theorem polynomial_rings_exists_lem_722 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hΓ : ∀ γ₀ : IsMultiplicativeSpectrumPoint g, TensorLiouvilleNs68 (2 * M) γ₀.1 1 → γ₀ ∈ Γ) (hp : p ∈ convex_measure_eq_lem g n) (hq : q ∈ convex_measure_eq_lem g n)
    (h : ConvexMeasureNs1122 (D.θ (sumDef_8 p)) (D.θ (sumDef_8 q))) : ∃ γ ∈ IsPrimeAbsMemPred H Γ n, q = matrixLinearDef_96 γ p := by
  obtain ⟨δ, a, t, e⟩ := (matrix_linear_iff_lem_686 H val_fld_5106 D (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem hp).1 (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem hq).1).1 h
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem hp
  obtain ⟨τ', hτ', v', y', hy', rfl⟩ := matrix_linear_exists_lem_118 complex_analytic_eq_of_nat_deg_lem hq
  obtain ⟨tensorLiouvilleDef_126, pr⟩ := (coreArithmeticDef_2492.mem δ).1 a
  obtain ⟨γ₀, b, κ, d⟩ := H.matrix_linear_exists_lem_22 tensorLiouvilleDef_126
  rw [matrix_linear_eq_lem_1898, matrix_linear_eq_lem_1898, combinatoricsGraphDef_12, ← H.convex_measure_eq_lem_7214 hτ _ (matrix_linear_eq_zero_lem_574 y _), add_assoc, ← add_smul] at e
  obtain ⟨s, -, hs⟩ := pr _ (H.convex_measure_mem_lem_12 hτ (IsNormLePred22 n v) (matrix_linear_eq_zero_lem_574 y (matrixLinearDef_44 τ v + t)))
  rw [← e] at hs
  obtain ⟨x, hx⟩ := (coreArithmeticDef_2492.off _ (H.convex_measure_mem_lem_12 hτ' (IsNormLePred22 n v') (matrix_linear_eq_zero_lem_574 y' (matrixLinearDef_44 τ' v')))).2 none
  obtain rfl : y' = y := funext fun j => mul_left_cancel₀ hx (by
    rw [← matrix_linear_eq_lem_10134 H mvpoly_poly_eq_lem_1986 hτ' v' hy', hs, Pi.smul_apply, Pi.smul_apply, matrix_linear_eq_lem_10134 H mvpoly_poly_eq_lem_1986 hτ v hy, smul_mul_assoc])
  rw [H.polynomial_rings_mem_lem_434 hτ _ (matrix_linear_eq_zero_lem_574 y' _) d] at e
  have IsMatrixSumEqPred2 := (matrix_linear_eq_zero_lem_574 y' (matrixLinearDef_44 τ v + t)).add (matrix_eq_zero_lem_192 (H.matrix_exists_lem_92 (combinatoricsGraphDef_32 γ₀.1) (matrixLinearDef_836 b) d.IsMatrixSumEqPred2 (IsNormLePred22 n v)))
  have e1 := congrArg tau_2 e
  have e2 := congrArg polynomial_rings_eq_lem_2610 e
  rw [H.matrix_linear_mem_lem_1160 hτ' _ (matrix_linear_eq_zero_lem_574 y' _), H.matrix_linear_mem_lem_1160 (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ IsMatrixSumEqPred2] at e1
  rw [H.matrix_linear_eq_lem_10856 hτ' _ (matrix_linear_eq_zero_lem_574 y' _), H.matrix_linear_eq_lem_10856 (PolynomialRingsNs244.polynomial_rings_mem_lem_578 H.sqrtNormIntegralDef γ₀ hτ) _ IsMatrixSumEqPred2, matrix_lt_lem_50] at e2
  obtain ⟨γ, u, w⟩ := CardStruct150 (n := n) H (hΓ γ₀ (H.matrix_linear_exists_lem_938 d ▸ (coreArithmeticDef_2492.polynomial_rings_prop_of_mvpoly_poly_lem_702 δ a).1.resolve_right fun c => n.succ_ne_zero c.1))
    fun i => b i 0
  refine ⟨γ, u, ?_⟩
  rw [matrix_linear_eq_lem_3916 H w hτ, e1, show v' = toR (combinatoricsGraphDef_32 γ₀.1) *ᵥ v + fun i => (b i 0 : ℝ) from funext fun i => by
    simpa [IsNormLePred22, submoduleMatrixMatrixDef_2, matrixLinearDef_836] using congrFun (congrFun e2 i) 0]

omit coreArithmeticDef_2492 in
theorem polynomial_rings_prop_lem_2018 (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (val_fld_2816 : IsMatrixLinearMemPred62) (tr : AbsStruct106) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (go : IsAbelianHeightsLtPred4) (hb : ConvexMeasureNs1604) (mu' : IsTensorLiouvilleMemPred10) (core_arithmetic_eq_lem_23704 : AbsStruct78) (al : IsFinrankLePred20)
    (matrixDef_896 : IsDiffOnDiffMatrixLePred) (matrix_linear_prop_lem_2298 : IsMatrixLinearIffPred72) (f2 : IsPolynomialRingsIffPred38 H) : IsPolynomialRingsEqPred406 := by
  rintro z g n Γ ⟨N, MatrixLinearNs996, hN⟩
  obtain ⟨M₀, p₀, h⟩ := (((go g).core_arithmetic_eq_lem_264 (mu' g)).core_arithmetic_eq_lem_264 (al g)).core_arithmetic_eq_lem_264 (z g)
  have val_iff_lem_160 : N ∣ M₀ * N := Dvd.intro_left M₀ rfl
  obtain ⟨⟨⟨⟨c, 𝒯, G⟩, mu'⟩, al⟩, z⟩ := h _ (Nat.mul_pos p₀ MatrixLinearNs996) (Dvd.intro N rfl)
  generalize M₀ * N = M at *
  obtain ⟨D⟩ := mu' (n + 1) (submoduleDef_44 n) matrix_linear_mem_lem_44
  have coreArithmeticDef_2492 := hb g (n + 1) M c 𝒯 G
  obtain ⟨sp, matrixLinearDef_510⟩ := al _ _ D
  obtain ⟨u1, 𝔥, T, v1, v2, v3, matrix_linear_le_lem_1238⟩ := matrix_linear_prop_lem_2298 g n M c 𝒯 G D
  have matrix_linear_le_lem_2338 := fun p (h : p ∈ convex_measure_eq_lem g n) => (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem h).1
  have polynomial_rings_eq_lem_2330 := fun p (a : p ∈ convex_measure_eq_lem g n) q (b : q ∈ convex_measure_eq_lem g n) =>
    polynomial_rings_exists_lem_722 (Γ := Γ) H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D mvpoly_poly_eq_lem_1986 (fun γ₀ h => hN γ₀ (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (val_iff_lem_160.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ convex_measure_eq_lem g n, ∀ Y' ⊆ convex_measure_eq_lem g n, up (absDef_574 g (n + 1)) D.θ sumDef_8 Y = up (absDef_574 g (n + 1)) D.θ sumDef_8 Y' →
      IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) Y ⊆ IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨matrix_linear_le_lem_2338 p (a hp), p, hp, combinatorics_graph_eq_lem_5790 _⟩
    obtain ⟨δ, y, rfl⟩ := polynomial_rings_eq_lem_2330 p' (b hp') p (a hp) k
    exact ⟨p', hp', (matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem (b hp')).2 ⟨_, mul_mem x y, (matrix_linear_eq_lem_6116 H complex_analytic_eq_of_nat_deg_lem y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, matrix_linear_eq_lem_14106 𝔥 B v₀ L w₀ ⊆ convex_measure_eq_lem g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine fin linear_recurrence_eq_lem_96.val_fld_2810 linear_recurrence_eq_lem_96.val_fld_1030 linear_recurrence_eq_lem_96.val_fld_1230 linear_recurrence_eq_lem_96.val_fld_5568 tr (a := matrixLinearDef_96) (Γ := IsPrimeAbsMemPred H Γ n) (σ := sumDef_8) (θ := D.θ)
    (linear_recurrence_eq_lem_96.val_fld_4112 _ _ _ _ _ D.model).1 (linear_recurrence_eq_lem_96.val_fld_6206 _ _ _ _ _ _ _ _ _ D.model sp).1 (fun V h => z _ _ D V h trivial) D.model.ne
    matrix_linear_le_lem_2338 ⟨𝔥, T, v1, v2, v3⟩ ?_
    (fun p a => ⟨by rw [matrixLinearDef_96, PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem a).2], fun γ b => ⟨(matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem b a).1,
      fun δ d => matrix_linear_eq_lem_6116 H complex_analytic_eq_of_nat_deg_lem b d a⟩⟩) (fun p a q => matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem a) (fun γ a W cl => ?_) ?_ polynomial_rings_eq_lem_2330
    (fun f hf => ⟨abs_eq_zero_lem_392 H linear_recurrence_eq_lem_96.val_fld_528 val_fld_5106 mvpoly_poly_eq_lem_1986 matrixDef_896 core_arithmetic_eq_lem_23704 complex_analytic_eq_of_nat_deg_lem G coreArithmeticDef_2492 D MatrixLinearNs996 hN val_iff_lem_160 hf, fun γ a p b => polynomial_rings_eq_zero_lem_310 H complex_analytic_eq_of_nat_deg_lem hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ convex_measure_eq_lem g n ∧ D.PolynomialRingsNs272 (up (absDef_574 g (n + 1)) D.θ sumDef_8 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have := matrixLinearDef_510 𝔥 T v1 v2
    rw [show Module.finrank ℚ (submoduleDef_44 n) = 1 from finrank_span_singleton fun e => by
      simpa using congrFun (congrFun e 0) 0, matrix_linear_le_lem_1238, ← v3] at this
    exact Nat.succ_injective this
  · have k : F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 {T ∈ absDef_574 g (n + 1) | arithmeticAction γ.1 T ∈ W} :=
      core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun T t mvpoly_poly_eq_lem_1152 => by
        obtain ⟨f', x, y, w⟩ := polynomial_rings_exists_lem_650 cl (H.mvpoly_poly_val_exists_lem_10 a.1.1 t) fun c => mvpoly_poly_eq_lem_1152 ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((core_arithmetic_eq_lem_23704 g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert ideal_prime_eq_zero_lem matrix_linear_le_lem_2338 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a hp
    have m := H.mvpoly_poly_val_exists_lem_10 a.1.1 (matrix_linear_le_lem_2338 p hp)
    exact (witt_subspace_mem_lem_272 cl m (matrix_linear_le_lem_2338 _ x) ((matrix_linear_iff_lem_686 H val_fld_5106 D m (matrix_linear_le_lem_2338 _ x)).2 ⟨1, one_mem _, t, by
      rw [PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, e, matrix_linear_mem_lem_2532 H a.1.1 (matrix_linear_le_lem_2338 p hp)]⟩)).trans (and_iff_right (matrix_linear_le_lem_2338 p hp)).symm
  · obtain ⟨S, nm⟩ := coreArithmeticDef_2492.fin
    obtain ⟨S', x, y⟩ := polynomial_rings_exists_lem_764 (Γ := IsPrimeAbsMemPred H Γ n) (Γ₁ := artin_galois_eq_lem_4852 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem (mul_mem (inv_mem h.2.1) a) hp
    exact (matrix_linear_iff_lem_686 H val_fld_5106 D (matrix_linear_le_lem_2338 p hp) (matrix_linear_le_lem_2338 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem x (hY hp)).1, ?_⟩⟩
    have polynomialRingsDef_1072 := ((H.log_sum_prod_exists_lem g _).2.2.1 γ x.1.1).1
    obtain ⟨h_step_hyp_25170, j⟩ := ArtinGaloisNs1838.det_exists_lem_54 (ArtinGaloisNs1838.det_iff_lem_4 polynomialRingsDef_1072) 𝔨
    obtain ⟨-, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := val_fld_2816 g _ _ polynomialRingsDef_1072
    obtain ⟨-, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := (linear_recurrence_eq_lem_500 𝔨 h_step_hyp_25170 j).2.2 T' a.1
    refine ⟨h_step_hyp_25170, _, linear_recurrence_eq_lem_320 a, (ArtinGaloisNs1838.matrix_linear_iff_of_det_lem_4 (ArtinGaloisNs1838.det_iff_lem_4 polynomialRingsDef_1072) (linear_recurrence_eq_lem_486 _) j).1 b, ?_⟩
    rw [polynomial_rings_eq_lem_4162 H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D x hY, e, ← matrix_linear_eq_lem_14052 H coreArithmeticDef_2492 x.1.1 fun _ h => h.1, ← linear_recurrence_eq_lem_844,
      show arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) from funext (matrix_linear_eq_lem_6006 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨matrix_linear_eq_lem_14106 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (absDef_574 g (n + 1)) D.θ sumDef_8 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := abs_mem_lem_6 matrix_linear_le_lem_2338 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end OptimalSubvarieties.PolynomialRingsNs58
