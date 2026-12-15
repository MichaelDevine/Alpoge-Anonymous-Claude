import Proofs.MatrixLinear.MatrixLinearNs1232ComplexAnalytic42
import Proofs.CoreArithmetic.PMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1232
open Matrix PureShimura.L MvPolynomial
variable {D D' : PolynomialRingsNs280}

theorem core_arithmetic_eq_lem_12130 {n n' : ℕ} (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : mvpoly_poly_eq_lem_10 (tendstoDef_18 x x') = tendstoDef_18 (mvpoly_poly_eq_lem_10 x) (mvpoly_poly_eq_lem_10 x') := core_arithmetic_eq_lem_16482 x x' fun t : ℝ => (t : ℂ)
theorem core_arithmetic_eq_lem_16358 {n n' : ℕ} (c : ℂ) (x : IsPolynomialRingsEqPred490 n ℂ) (x' : IsPolynomialRingsEqPred490 n' ℂ) : c • tendstoDef_18 x x' = tendstoDef_18 (c • x) (c • x') := ((coreArithmeticDef_2656 ℂ).map_smul c (x, x')).symm
theorem core_arithmetic_eq_of_det_lem_22 {n n' : ℕ} {A : CoreArithmeticNs1920 n ℂ} {B : CoreArithmeticNs1920 n' ℂ} (a : A.det ≠ 0) (b : B.det ≠ 0) : (matrixLinearDef_962 ℂ (A, B))⁻¹ = matrixLinearDef_962 ℂ (A⁻¹, B⁻¹) :=
  inv_eq_left_inv (by rw [← map_mul, Prod.mk_mul_mk, nonsing_inv_mul _ a.isUnit, nonsing_inv_mul _ b.isUnit]; exact map_one (matrixLinearDef_962 ℂ))
theorem core_arithmetic_eq_lem_13150 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : (coeffDef_22 D D').artinGaloisDef_152 (tendstoDef_18 x x') = matrixLinearDef_962 ℂ (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') :=
  (congrArg (ad (contDef_4 D.L D'.L) ℂ) (core_arithmetic_eq_lem_12130 x x')).trans (core_arithmetic_eq_lem_2720 _ _)
theorem core_arithmetic_eq_lem_19362 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : (coeffDef_22 D D').pm (tendstoDef_18 x x') = matrixLinearDef_962 ℂ (D.pm x, D'.pm x') := by
  have e : matrixLinearDef_962 ℂ (D.pm x, D'.pm x') = (2 : ℂ)⁻¹ • (Complex.I • matrixLinearDef_962 ℂ (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') - matrixLinearDef_962 ℂ (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') ^ 2) := by
    rw [← map_pow, ← map_smul, ← map_sub, ← map_smul]; rfl
  rw [e, ← core_arithmetic_eq_lem_13150]; rfl
theorem core_arithmetic_eq_lem_17730 (x : IsPolynomialRingsEqPred490 D.n ℝ) (x' : IsPolynomialRingsEqPred490 D'.n ℝ) : (coeffDef_22 D D').mvpoly_poly_coeff_ne_zero_lem (tendstoDef_18 x x') = matrixLinearDef_962 ℂ (D.mvpoly_poly_coeff_ne_zero_lem x, D'.mvpoly_poly_coeff_ne_zero_lem x') := by
  have e : matrixLinearDef_962 ℂ (D.mvpoly_poly_coeff_ne_zero_lem x, D'.mvpoly_poly_coeff_ne_zero_lem x') = -((2 : ℂ)⁻¹ • (Complex.I • matrixLinearDef_962 ℂ (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') + matrixLinearDef_962 ℂ (D.artinGaloisDef_152 x, D'.artinGaloisDef_152 x') ^ 2)) := by
    rw [← map_pow, ← map_smul, ← map_add, ← map_smul, ← map_neg]; rfl
  rw [e, ← core_arithmetic_eq_lem_13150]; rfl
theorem core_arithmetic_mem_lem_314 (x : IsPolynomialRingsEqPred490 D.n ℂ) (x' : IsPolynomialRingsEqPred490 D'.n ℂ) : (coeffDef_22 D D').e2 (tendstoDef_18 x x') = matrixLinearDef_962 ℂ (D.e2 x, D'.e2 x') := by
  have e : matrixLinearDef_962 ℂ (D.e2 x, D'.e2 x') = 1 + matrixLinearDef_962 ℂ (ad D.L ℂ x, ad D'.L ℂ x') + (2 : ℂ)⁻¹ • matrixLinearDef_962 ℂ (ad D.L ℂ x, ad D'.L ℂ x') ^ 2 := by
    rw [← map_pow, ← map_smul, ← map_one (matrixLinearDef_962 ℂ), ← map_add, ← map_add]; rfl
  rw [e, ← core_arithmetic_eq_lem_2720]; rfl
theorem core_arithmetic_eq_lem_5822 (ch : N.PolynomialRingsMapsNs) {y x : IsPolynomialRingsEqPred490 D.n ℝ} {y' x' : IsPolynomialRingsEqPred490 D'.n ℝ} (a : y ∈ D.X) (b : x ∈ D.X) (a' : y' ∈ D'.X) (b' : x' ∈ D'.X) :
    (coeffDef_22 D D').co (tendstoDef_18 y y') (tendstoDef_18 x x') = tendstoDef_18 (D.co y x) (D'.co y' x') := by
  have e : tendstoDef_18 (D.co y x) (D'.co y' x') = Complex.I • ((matrixLinearDef_962 ℂ (D.pm x, D'.pm x') * matrixLinearDef_962 ℂ (D.pm y, D'.pm y') +
      (1 - matrixLinearDef_962 ℂ (D.pm x, D'.pm x')) * (1 - matrixLinearDef_962 ℂ (D.pm y, D'.pm y')))⁻¹ *ᵥ (matrixLinearDef_962 ℂ (D.pm x, D'.pm x') *ᵥ tendstoDef_18 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y'))) := by
    have i := core_arithmetic_eq_of_det_lem_22 (((ch D).1 y a).2 x b).2.2.1 (((ch D').1 y' a').2 x' b').2.2.1
    rw [← map_one (matrixLinearDef_962 ℂ), ← map_sub, ← map_sub, ← map_mul, ← map_mul, ← map_add]
    refine Eq.trans ?_ (congrArg (fun M => Complex.I • (M *ᵥ (matrixLinearDef_962 ℂ (D.pm x, D'.pm x') *ᵥ tendstoDef_18 (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y')))) i.symm)
    rw [inj_lt_lem_12, inj_lt_lem_12, core_arithmetic_eq_lem_16358]; rfl
  rw [e, ← core_arithmetic_eq_lem_19362, ← core_arithmetic_eq_lem_19362, ← core_arithmetic_eq_lem_12130]; rfl
theorem mvpoly_poly_coeff_le_lem_62 (D : PolynomialRingsNs280) : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
theorem core_arithmetic_mem_lem_536 (ch : N.PolynomialRingsMapsNs) {x : IsPolynomialRingsEqPred490 D.n ℝ} {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    (coeffDef_22 D D').co (coeffDef_22 D D').y₀ (tendstoDef_18 x x') = tendstoDef_18 (D.co D.y₀ x) (D'.co D'.y₀ x') := core_arithmetic_eq_lem_5822 ch (mvpoly_poly_coeff_le_lem_62 D) b (mvpoly_poly_coeff_le_lem_62 D') b'
theorem core_arithmetic_eq_lem_17064 (ch : N.PolynomialRingsMapsNs) {x : IsPolynomialRingsEqPred490 D.n ℝ} {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) (g : CoreArithmeticNs1920 D.n ℂ) (g' : CoreArithmeticNs1920 D'.n ℂ) :
    (coeffDef_22 D D').detDef_26 (matrixLinearDef_962 ℂ (g, g')) (tendstoDef_18 x x') = D.detDef_26 g x * D'.detDef_26 g' x' := by
  have e : D.detDef_26 g x * D'.detDef_26 g' x' = (matrixLinearDef_962 ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀, D'.mvpoly_poly_coeff_ne_zero_lem D'.y₀) * matrixLinearDef_962 ℂ (g, g') * matrixLinearDef_962 ℂ (D.e2 (D.co D.y₀ x), D'.e2 (D'.co D'.y₀ x')) *
      matrixLinearDef_962 ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀, D'.mvpoly_poly_coeff_ne_zero_lem D'.y₀) + (1 - matrixLinearDef_962 ℂ (D.mvpoly_poly_coeff_ne_zero_lem D.y₀, D'.mvpoly_poly_coeff_ne_zero_lem D'.y₀))).det := by
    rw [← map_one (matrixLinearDef_962 ℂ), ← map_sub, ← map_mul, ← map_mul, ← map_mul, ← map_add, det_eq_zero_lem_10]; rfl
  rw [e, ← core_arithmetic_eq_lem_17730, ← core_arithmetic_mem_lem_314, ← core_arithmetic_mem_lem_536 ch b b']; rfl
theorem norm_le_lem_608 {n n' : ℕ} (x : IsPolynomialRingsEqPred490 n ℝ) (x' : IsPolynomialRingsEqPred490 n' ℝ) : 1 + ‖tendstoDef_18 x x'‖ ≤ (1 + ‖x‖) * (1 + ‖x'‖) := by
  have a := norm_nonneg x
  have b := norm_nonneg x'
  have : ‖tendstoDef_18 x x'‖ ≤ ‖x‖ + ‖x'‖ := (pi_norm_le_iff_of_nonneg (add_nonneg a b)).2 fun i => by
    obtain ⟨i | i, rfl⟩ := (complexAnalyticDef_42 n n').surjective i
    · rw [core_arithmetic_eq_lem_24196]; exact (norm_le_pi_norm x i).trans (le_add_of_nonneg_right b)
    · rw [core_arithmetic_eq_lem_24196]; exact (norm_le_pi_norm x' i).trans (le_add_of_nonneg_left a)
  nlinarith [mul_nonneg a b]
theorem cont_matrix_eq_of_diff_lem {n n' : ℕ} : Differentiable ℂ fun p : IsPolynomialRingsEqPred490 n ℂ × IsPolynomialRingsEqPred490 n' ℂ => tendstoDef_18 p.1 p.2 :=
  (LinearMap.toContinuousLinearMap (coreArithmeticDef_2656 ℂ (n := n) (n' := n'))).differentiable
theorem submodule_mem_lem_284 {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ} {C : ℝ} {k : ℕ} (h : ∀ y ∈ (coeffDef_22 D D').X, ‖f y‖ ≤ C * (1 + ‖y‖) ^ k)
    {x : IsPolynomialRingsEqPred490 D.n ℝ} {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) : ‖f (tendstoDef_18 x x')‖ ≤ |C| * ((1 + ‖x‖) * (1 + ‖x'‖)) ^ k :=
  (h _ ((core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩)).trans (mul_le_mul (le_abs_self C)
    (pow_le_pow_left₀ (add_nonneg zero_le_one (norm_nonneg _)) (norm_le_lem_608 x x') k)
    (pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) k) (abs_nonneg C))
theorem polynomial_rings_mem_lem_112 (ch : N.PolynomialRingsMapsNs) {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (coeffDef_22 D D').IsNormAbsExistsPred8) {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b' : x' ∈ D'.X) :
    (fun x => f (tendstoDef_18 x x')) ∈ D.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => tendstoDef_18 ξ (D'.co D'.y₀ x'), d.comp (cont_matrix_eq_of_diff_lem.comp (differentiable_id.prodMk (differentiable_const _))).differentiableOn ?_,
    fun x b => (e _ ((core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩)).trans (congrArg φ (core_arithmetic_mem_lem_536 ch b b'))⟩, |C| * (1 + ‖x'‖) ^ k, k, fun x b =>
      (submodule_mem_lem_284 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x, b, rfl⟩
  exact ⟨tendstoDef_18 x x', (core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩, core_arithmetic_mem_lem_536 ch b b'⟩
theorem polynomial_rings_mem_lem_244 (ch : N.PolynomialRingsMapsNs) {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ} (h : f ∈ (coeffDef_22 D D').IsNormAbsExistsPred8) {x : IsPolynomialRingsEqPred490 D.n ℝ} (b : x ∈ D.X) :
    (fun x' => f (tendstoDef_18 x x')) ∈ D'.IsNormAbsExistsPred8 := by
  obtain ⟨⟨φ, d, e⟩, C, k, c⟩ := h
  refine ⟨⟨φ ∘ fun ξ => tendstoDef_18 (D.co D.y₀ x) ξ, d.comp (cont_matrix_eq_of_diff_lem.comp ((differentiable_const _).prodMk differentiable_id)).differentiableOn ?_,
    fun x' b' => (e _ ((core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩)).trans (congrArg φ (core_arithmetic_mem_lem_536 ch b b'))⟩, |C| * (1 + ‖x‖) ^ k, k, fun x' b' =>
      (submodule_mem_lem_284 c b b').trans_eq (by rw [mul_pow]; ring)⟩
  rintro _ ⟨x', b', rfl⟩
  exact ⟨tendstoDef_18 x x', (core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩, core_arithmetic_mem_lem_536 ch b b'⟩
theorem polynomial_rings_eq_lem_6084 (ch : N.PolynomialRingsMapsNs) (lv : F.CanonicalHeights) {M k : ℕ} (h3 : 3 ∣ M) {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ} (h : (coeffDef_22 D D').ArtinGaloisNs1316 M k f)
    {γ δ} (g : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (g' : δ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 M) {x : IsPolynomialRingsEqPred490 D.n ℝ} {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b : x ∈ D.X) (b' : x' ∈ D'.X) :
    f (tendstoDef_18 (arithmeticAction γ x) (arithmeticAction δ x')) = (D.detDef_26 (artinGaloisDef_1108 ℂ γ) x * D'.detDef_26 (artinGaloisDef_1108 ℂ δ) x') ^ k * f (tendstoDef_18 x x') := by
  rw [← core_arithmetic_iff_lem_100, ← core_arithmetic_eq_lem_17064 ch b b', ← mvpoly_poly_supp_eq_lem_38]
  exact h.2 _ ((core_arithmetic_iff_lem_34 lv h3 _).2 ⟨γ, g, δ, g', rfl⟩) _ ((core_arithmetic_iff_lem_788 x x').2 ⟨b, b'⟩)
theorem polynomial_rings_eq_lem_5438 (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) {M k : ℕ} (h3 : 3 ∣ M) {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ}
    (h : (coeffDef_22 D D').ArtinGaloisNs1316 M k f) {x' : IsPolynomialRingsEqPred490 D'.n ℝ} (b' : x' ∈ D'.X) : D.ArtinGaloisNs1316 M k fun x => f (tendstoDef_18 x x') :=
  ⟨polynomial_rings_mem_lem_112 ch h.1 b', fun γ g x b => by
    have := polynomial_rings_eq_lem_6084 ch lv h3 h g (one_mem _) b b'
    rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248, matrix_eq_lem_1670, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn b', mul_one] at this⟩
theorem polynomial_rings_eq_lem_162 (ch : N.PolynomialRingsMapsNs) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) {M k : ℕ} (h3 : 3 ∣ M) {f : IsPolynomialRingsEqPred490 (D.n + D'.n) ℝ → ℂ}
    (h : (coeffDef_22 D D').ArtinGaloisNs1316 M k f) {x : IsPolynomialRingsEqPred490 D.n ℝ} (b : x ∈ D.X) : D'.ArtinGaloisNs1316 M k fun x' => f (tendstoDef_18 x x') :=
  ⟨polynomial_rings_mem_lem_244 ch h.1 b, fun γ g x' b' => by
    have := polynomial_rings_eq_lem_6084 ch lv h3 h (one_mem _) g b b'
    rwa [WittSubspaceNs26.core_arithmetic_eq_lem_248, matrix_eq_lem_1670, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_21562 cn b, one_mul] at this⟩

end PureShimura.MatrixLinearNs1232
