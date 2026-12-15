import Proofs.MatrixLinear.StdNormExists238
import Proofs.CombinatoricsGraph.PSumEq18
import Proofs.MatrixLinear.LMatrixLinearMemPart3
import Proofs.CoreArithmetic.LArtinGalois720
import Proofs.MatrixLinear.LMatrixLinearEqPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.Std
open Matrix Complex Filter Topology PureShimura.CoreArithmeticNs3740
open W (norm_integral_eq_of_measurable_lem artin_galois_iff_lem_86 coreArithmeticDef_224 IsMatrixMatrixExistsPred24 MatrixLinearReductionNs SchemesCurvesNs450 ConvexMeasureGenNs CoreArithmeticNs4008 IsMvpolyPolyIdealMemPred8 IsArtinGaloisEqPred1606 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 WittSubspaceNs304 IsMultiplicativeSpectrumPoint)
open CombinatoricsGraphNs1064 (IsAbsPropPred2 IsDiffAbsExistsPred CoreArithmeticNs1730)
open L (artinGaloisDef_1108)
open L (matrix_eq_lem_2850 matrix_eq_lem_870 submodule_abs_mem_lem_16 card_abs_eq_lem_4 matrix_linear_eq_lem_8980)
open W (IsMvpolyPolyExistsPred54)
open CombinatoricsGraphNs1064.P (det_norm_abs_exists_lem polynomial_rings_mem_lem_578 IsCoreArithmeticEqPred2272 norm_mem_lem)
variable {D₀ D D' : PolynomialRingsNs280} {γ : matrixLinearDef_768 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {l t α : CoreArithmeticNs1920 D.n ℚ} {B Z : ℕ}

theorem matrix_linear_eq_of_submodule_matrix_lem_16 {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ} {N X : ℕ} (b : IsMatrixPrimeNormExistsPred4 D₀ D' ι' N X) {t₀ : CoreArithmeticNs1920 D₀.n ℚ}
    {t' : CoreArithmeticNs1920 D'.n ℚ} {g : Matrix (Fin D.n) (Fin D'.n) ℝ} (a : t * ι = ι * t₀ ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω)
    (a' : t' * ι' = ι' * t₀ ∧ ∀ ω ∈ IsMvpolyPolyExistsPred54 D', ω * t' = t' * ω) (e : g * submoduleMatrixMatrixDef_2 ι' = submoduleMatrixMatrixDef_2 ι)
    (h : ∀ ω ∈ IsMvpolyPolyExistsPred54 D', ∃ ω' ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), g * artin_galois_iff_lem_86 ω = ω' * g) : submoduleMatrixMatrixDef_2 t * g = g * submoduleMatrixMatrixDef_2 t' := by
  have k := b.2.2.2.2.2.trans ((Submodule.span_le (p := LinearMap.ker ((submoduleMatrixMatrixDef_2 t * g - g * submoduleMatrixMatrixDef_2 t').mulVecLin.restrictScalars ℚ ∘ₗ
      (Algebra.linearMap ℚ ℝ).compLeft _))).2 (by
    rintro _ ⟨ω, x, w, rfl⟩
    obtain ⟨ω', w', e'⟩ := h ω w
    have c : ω' * submoduleMatrixMatrixDef_2 t = submoduleMatrixMatrixDef_2 t * ω' := (Submodule.span_le (p := LinearMap.eqLocus (LinearMap.mulRight ℝ (submoduleMatrixMatrixDef_2 t))
      (LinearMap.mulLeft ℝ (submoduleMatrixMatrixDef_2 t)))).2 (Set.forall_mem_image.2 fun z m => (matrix_eq_lem_2850 z t).symm.trans
        ((congrArg submoduleMatrixMatrixDef_2 (a.2 z m)).trans (matrix_eq_lem_2850 t z))) w'
    change (submoduleMatrixMatrixDef_2 t * g - g * submoduleMatrixMatrixDef_2 t') *ᵥ matrix_linear_prop_of_prime_lem_26 (ω *ᵥ ι' *ᵥ x) = 0
    rw [mulVec_mulVec, show matrix_linear_prop_of_prime_lem_26 ((ω * ι') *ᵥ x) = submoduleMatrixMatrixDef_2 (ω * ι') *ᵥ matrix_linear_prop_of_prime_lem_26 x from funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, mulVec, dotProduct],
      mulVec_mulVec, Matrix.sub_mul, Matrix.mul_assoc g, ← matrix_eq_lem_2850, ← Matrix.mul_assoc t', ← a'.2 ω w, Matrix.mul_assoc ω, a'.1,
      matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_2850, Matrix.mul_assoc, ← Matrix.mul_assoc g, ← Matrix.mul_assoc g, show g * submoduleMatrixMatrixDef_2 ω = _ from e',
      Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g, e, ← matrix_eq_lem_2850, ← a.1, matrix_eq_lem_2850, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c, sub_self, zero_mulVec]))
  refine sub_eq_zero.1 (Matrix.ext fun i j => ?_)
  have : (submoduleMatrixMatrixDef_2 t * g - g * submoduleMatrixMatrixDef_2 t') *ᵥ matrix_linear_prop_of_prime_lem_26 (Pi.single j 1) = 0 := k (Submodule.mem_top (x := Pi.single j 1))
  rw [show matrix_linear_prop_of_prime_lem_26 (Pi.single j 1) = Pi.single j 1 from funext fun i => by by_cases e : i = j <;> simp [matrix_linear_prop_of_prime_lem_26, e], mulVec_single_one] at this
  exact congrFun this i
theorem matrix_linear_eq_lem_10362 (a : D.MatrixLinearNs62 D l) (e : l * l = 1) : CoreArithmeticNs1730 D (artin_galois_iff_lem_86 l) ∧ artin_galois_iff_lem_86 l * artin_galois_iff_lem_86 l = 1 :=
  have k := (matrix_eq_lem_2850 l l).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans matrix_eq_lem_870)
  ⟨⟨⟨isUnit_det_of_right_inverse k, submodule_abs_mem_lem_16 a.2.2⟩, a.2.2.2⟩, k⟩
theorem artin_galois_exists_lem_806 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (gp : IsPolynomialRingsIffPred) (st : IsArtinGaloisEqPred1606) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (complexAnalyticDef_134 : IsSubmoduleExistsPred8) {η : ℝ} (val_fld_3528 : 0 < η) :
    IsSubmodulePropPred4 fun c D _ y t => ∃ c₁ ≤ c, complexAnalyticDef_106 c₁ η D y fun i => artin_galois_iff_lem_86 (t i) := fun D₀ y₀ t₀ C n => by
  have : ∀ m, ∃ c, ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n = m → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → complexAnalyticDef_106 c η D (coreArithmeticDef_224 ι y₀) fun i => artin_galois_iff_lem_86 (t i) := fun m => by
    by_cases h : ∃ D ι X t, IsPolynomialRingsNeZeroPred D ∧ D.n = m ∧ IsMatrixPrimeNormExistsPred4 D₀ D ι X X ∧ WittSubspaceNs304 D ι t₀ t
    swap
    · exact ⟨0, fun D ι X t a b c d => absurd ⟨D, ι, X, t, a, b, c, d⟩ h⟩
    obtain ⟨D', ι', X', t', a, rfl, b, d⟩ := h
    obtain ⟨_, _, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D₀ y₀ t₀ C D'.n
    obtain ⟨-, ⟨hy, -⟩, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complexAnalyticDef_134 D' ι' X' t' a le_rfl b d
    obtain ⟨c, hc⟩ := matrix_linear_exists_lem_178 cn tr gp st (IsCoreArithmeticEqPred2272 hy) (fun i => artin_galois_iff_lem_86 (t' i)) val_fld_3528 (fun i => let r := matrix_linear_eq_lem_10362 (polynomial_rings_eq_lem_4406 i).1 (polynomial_rings_eq_lem_4406 i).2.1
      ⟨⟨r.1.1, fun y m => (norm_mem_lem hy).ge (r.1.2 y ((norm_mem_lem hy).le m))⟩, r.2, (polynomial_rings_eq_lem_4406 i).2.2.1⟩) mvpoly_poly_eq_lem_1986
    refine ⟨c, fun D ι X t a' e b' d' => ?_⟩
    obtain ⟨g, g1, g2, coreArithmeticDef_2204⟩ := polynomial_rings_iff_lem_218 D₀ D' ι' D ι _ _ _ _ C.matrix_linear_eq_lem_14106.1 a a' b b' e.symm
    have k : g *ᵥ coreArithmeticDef_224 ι' y₀ = coreArithmeticDef_224 ι y₀ := (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ y₀) g2)
    exact k ▸ hc D g _ ⟨g1.1, g1.2.1, g1.2.2.1, k.symm ▸ b'.2.2.2.1 _ C.matrix_linear_eq_lem_14106.2.2.2⟩ fun i => matrix_linear_eq_of_submodule_matrix_lem_16 b (d' i) (d i) g2 coreArithmeticDef_2204
  choose c hc using this
  exact ⟨(Finset.range (n + 1)).sup c, (), trivial, fun D ι X t a l b d => ⟨_, Finset.le_sup (Finset.mem_range.2 (Nat.lt_succ_of_le l)),
    hc _ D ι X t a rfl b d⟩⟩

theorem polynomial_rings_eq_lem_90 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : IsMatrixLinearEqPred634 D.L D.y₀ γ := (((card_abs_eq_lem_4 D 3).1 γ).1 h).1
theorem matrix_eq_lem_926 (γ : matrixLinearDef_768 D.n) : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) = artinGaloisDef_1108 ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem matrix_mem_lem_62 (sum_eq_lem_2258 : IsCoprimeMemPred4) (s : IsPolynomialRingsNeZeroPred D) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : artinGaloisDef_1108 ℝ γ ∈ CoreArithmeticNs4008 D := by
  choose A hA using (((card_abs_eq_lem_4 D 3).1 γ).1 h).2
  exact matrix_eq_lem_926 γ ▸ sum_eq_lem_2258 D _ 1 s ((card_abs_eq_lem_4 D 3).2 γ (polynomial_rings_eq_lem_90 h)) (Nat.coprime_one_left 3) (by
    convert (IsIntegral.of_finite ℤ (of A)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom using 1
    ext i j
    have := congrArg (Int.cast : ℤ → ℚ) (hA i j)
    simp only [Matrix.sub_apply, Matrix.one_apply] at this
    push_cast at this
    simp [matrixMatrixDef_106, Matrix.one_apply, this])
theorem matrix_linear_eq_lem_13144 (gp : IsPolynomialRingsIffPred) (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (g : artinGaloisDef_1108 ℝ γ ∈ CoreArithmeticNs4008 D) (m : SchemesCurvesNs922 D B t l) : SchemesCurvesNs922 D B t (matrixMatrixDef_106 γ * l * matrixMatrixDef_106 γ⁻¹) := by
  obtain ⟨α, ⟨a1, a2, q, q0, witt_subspace_eq_lem_336, a3⟩, e⟩ := m
  have k := ((gp D).2.2.1 _ g).2.2 _ a2
  rw [← matrix_eq_lem_926, show artin_galois_iff_lem_86 α = submoduleMatrixMatrixDef_2 α from rfl, ← matrix_eq_lem_2850] at k
  refine ⟨matrixMatrixDef_106 γ * α, ⟨⟨(rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (matrix_linear_eq_lem_8980 γ).1)).trans a1.1, rfl,
    L.MatrixLinearNs2814.mul (L.matrix_linear_eq_lem_11240 (polynomial_rings_eq_lem_90 h)) a1.2.2.1, ((gp D).2.2.1 _ k).1.2⟩, k, q, q0, witt_subspace_eq_lem_336, fun i j => ?_⟩, by
      rw [mul_assoc, ← mul_assoc (matrixMatrixDef_106 γ⁻¹), show matrixMatrixDef_106 γ⁻¹ * matrixMatrixDef_106 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, one_mul, mul_assoc, e, mul_assoc]⟩
  rw [mul_apply]
  exact Finset.sum_induction _ (fun r : ℚ => r.den ∣ q) (fun a b p p' => (Rat.add_den_dvd_lcm a b).trans (Nat.lcm_dvd p p'))
    (one_dvd q) fun p _ => (Rat.mul_den_dvd _ _).trans (by simpa [matrixMatrixDef_106] using a3 p j)
theorem matrix_linear_le_lem_2120 (h : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : 0 ≤ euclid_norm_eq_lem_8 D y v := (CombinatoricsGraphNs1064.P.IsConvexMeasureExistsPred2 h).2.posSemidef.dotProduct_mulVec_nonneg v
theorem matrix_linear_mem_lem_2484 {Z' : ℕ} (h : MatrixLinearReductionNs D Z y) (l : Z ≤ Z') : MatrixLinearReductionNs D Z' y :=
  ⟨h.1, fun a n => (h.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 l) (matrix_linear_le_lem_2120 h.1 _))⟩
theorem matrix_linear_eq_lem_10338 (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) (m : MatrixLinearReductionNs D Z y) : MatrixLinearReductionNs D Z (arithmeticAction γ y) := ⟨polynomial_rings_mem_lem_578 (polynomial_rings_eq_lem_90 h) m.1, fun a n => by
  have e : γ.1 *ᵥ γ⁻¹.1 *ᵥ a = a := by rw [mulVec_mulVec, γ.mul_inv, one_mulVec]
  have := m.2 (γ⁻¹.1 *ᵥ a) fun z => n (by rw [← e, z, mulVec_zero])
  rwa [← euclid_norm_eq_lem_8, ← norm_exists_lem_238 (det_norm_abs_exists_lem (polynomial_rings_eq_lem_90 h)), show artinGaloisDef_1108 ℝ γ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (γ⁻¹.1 *ᵥ a)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 (γ.1 *ᵥ γ⁻¹.1 *ᵥ a)) from funext fun i => by
    generalize γ⁻¹.1 *ᵥ a = b; simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mulVec, dotProduct], e] at this⟩
theorem matrix_linear_eq_lem_13660 (tensorKronecker : ArtinGaloisStruct496) (nm : CoreArithmeticNs938) : IsMatrixLinearPropPred94 fun c D => ∀ Z x y, MatrixLinearReductionNs D Z y → ConvexMeasureGenNs D 1 x y → MatrixLinearReductionNs D (2 ^ c * Z) x := fun n =>
  (nm n).imp fun c h => ⟨h.1, fun D l Z x y m k => ⟨k.1, fun a z => (m.2 a z).trans (by
    rw [Nat.cast_mul, mul_comm _ (Z : ℝ), mul_assoc]
    refine mul_le_mul_of_nonneg_left (((h.2 D l y m.1 x k.1).2.2.2.1 _).trans (mul_le_mul_of_nonneg_right ?_ (matrix_linear_le_lem_2120 k.1 _)))
      Z.cast_nonneg
    rw [← ((tensorKronecker D y m.1).2.2.1 x k.1).2.2.1, Nat.cast_pow, Nat.cast_two]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.sqrt_le_one.2 (show derivDef_10 D y x ≤ 1 from k.2.trans_eq (one_pow 2))]) c)⟩⟩
theorem fin (h : y ∈ D.X) (r : ℝ) : {γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 | ConvexMeasureGenNs D r (arithmeticAction γ y) y}.Finite := by
  obtain ⟨C, C0, b⟩ := CombinatoricsGraphNs1064.P.norm_abs_exists_lem_24 (D := D) L.matrix_linear_eq_lem_10916
  obtain ⟨μ, _, core_arithmetic_ne_zero_lem_264, -, a⟩ := IsCoreArithmeticEqPred2 h
  obtain ⟨R, hR⟩ := exists_nat_ge (C * ((1 + ‖y‖) * (1 + (‖y‖ + √(r ^ 2 / μ)))))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-R : ℤ) R).preimage (f := fun γ : matrixLinearDef_768 D.n => γ.1)
    Units.val_injective.injOn).subset fun γ m i j => abs_le.1 ?_
  have k := Real.le_sqrt_of_sq_le ((le_div_iff₀' core_arithmetic_ne_zero_lem_264).2 ((a _).1.trans m.2.2))
  exact_mod_cast (b γ (polynomial_rings_eq_lem_90 m.1) y h i j).trans (le_trans (by gcongr; linarith [norm_sub_norm_le (arithmeticAction γ y) y]) hR)
theorem artin_galois_eq_lem_3910 {S B X k Z c₁ c a w b e : ℕ} (h : X + k + Z + 2 ≤ S) (l : c₁ ≤ c) (p : S ^ (c + (2 * a + 1) + (a + c + 4) * w + e) ≤ B) :
    (X + (2 ^ a * Z + c₁ * k ^ 2) + 2) ^ w ≤ B ∧ 2 ^ a * (2 ^ a * Z) ≤ B ∧ S ≤ B ∧ X + ((X + B + 2) ^ b + B) + 2 ≤ B ^ (2 * b + 3) := by
  have s : ∀ {i j}, i ≤ j → S ^ i ≤ S ^ j := Nat.pow_le_pow_right (by omega)
  have linear_recurrence_eq_lem_476 : 2 ^ a ≤ S ^ a := Nat.pow_le_pow_left (by omega) a
  have linear_recurrence_eq_lem_486 : 2 ^ a * Z ≤ S ^ (a + 1) := Nat.mul_le_mul linear_recurrence_eq_lem_476 (by omega)
  have linear_recurrence_eq_lem_500 : c₁ * k ^ 2 ≤ S ^ (c + 2) := pow_add S c 2 ▸ Nat.mul_le_mul (l.trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_left (by omega) 2)
  have linear_recurrence_eq_lem_320 : S ≤ B := (Nat.le_self_pow (by omega) S).trans p
  have linear_recurrence_eq_lem_844 : S ^ (a + c + 2) * 2 ^ 2 ≤ S ^ (a + c + 4) := pow_add S (a + c + 2) 2 ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have linear_recurrence_eq_lem_372 : B * 2 ≤ B ^ 2 := sq B ▸ Nat.mul_le_mul_left _ (by omega)
  have core_arithmetic_le_of_matrix_zmod_lem : B ^ (2 * b + 2) * 2 ≤ B ^ (2 * b + 3) := Nat.mul_le_mul_left _ (by omega)
  have core_arithmetic_eq_lem_21820 := (Nat.pow_le_pow_left (show X + B + 2 ≤ B ^ 2 by omega) b).trans ((pow_mul B 2 b).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ 2)))
  have core_arithmetic_eq_lem_17608 : B ^ 2 ≤ B ^ (2 * b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  refine ⟨(Nat.pow_le_pow_left (m := S ^ (a + c + 4)) ?_ w).trans ((pow_mul _ _ _).ge.trans ((s (by omega)).trans p)),
    (Nat.mul_le_mul linear_recurrence_eq_lem_476 linear_recurrence_eq_lem_486).trans ((pow_add _ _ _).ge.trans ((s (by omega)).trans p)), linear_recurrence_eq_lem_320, by omega⟩
  have := Nat.le_self_pow (n := a + c + 2) (by omega) S
  have := s (show a + 1 ≤ a + c + 2 by omega)
  have := s (show c + 2 ≤ a + c + 2 by omega)
  omega
theorem deriv_norm_le_lem_10 (cn : IsDiffAbsExistsPred) {Γ : Subgroup (matrixLinearDef_768 D.n)} {k : ℕ} {u : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {c : ℝ} (h : D.ComplexAnalyticNs154 u)
    (b : ∀ y ∈ D.X, norm_integral_eq_of_measurable_lem D k u y ≤ c ∧ ∀ γ ∈ Γ, u (arithmeticAction γ y) = D.detDef_26 (IsAbsPropPred2 D γ) y ^ k * u y) : CoreArithmeticStepNs2 D Γ 1 k u := by
  obtain ⟨C, e, a, -⟩ := (cn D).2.2.2.2
  refine ⟨⟨h, c * |C| ^ k, e * k, fun y m => ?_⟩, fun γ i _ y m => (b y m.1).2 γ i⟩
  obtain ⟨a1, a2, -, a3, -⟩ := a y m.1
  refine (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (n := k) (a3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) a1.le)))).trans ?_
  rw [mul_pow, mul_comm _ (CombinatoricsGraphNs1064.matrixMatrixDef_4 D y ^ k), ← mul_assoc, mul_assoc c, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (pow_le_of_le_one (by positivity)
    (pow_le_one₀ a1.le a2) two_ne_zero)) (norm_nonneg _)).trans (b y m.1).1) (by positivity)

theorem submodule_eq_lem_354 (cn : IsDiffAbsExistsPred) (tr : ArtinGaloisNs3102) (tensorKronecker : ArtinGaloisStruct496) (gp : IsPolynomialRingsIffPred) (nm : CoreArithmeticNs938) (polynomial_rings_iff_lem_218 : IsArtinGaloisExistsPred328) (sum_eq_lem_2258 : IsCoprimeMemPred4) (IsFinrankHasSumSumExistsPred : IsBijExistsPred2) (combinatoricsGraphDef_234 : IsMatrixLinearExistsPred504) (st : IsArtinGaloisEqPred1606)
    (complexAnalyticDef_134 : IsSubmoduleExistsPred8) : IsMatrixLinearExistsPred42 := fun η val_fld_3528 D₀ y₀ t₀ C n => by
  obtain ⟨c, _, -, finrankDef_12⟩ := artin_galois_exists_lem_806 cn tr gp st polynomial_rings_iff_lem_218 complexAnalyticDef_134 val_fld_3528 D₀ y₀ t₀ C n
  obtain ⟨b, _, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D₀ y₀ t₀ C n
  obtain ⟨w, _, -, IsFinrankHasSumSumExistsPred⟩ := IsFinrankHasSumSumExistsPred D₀ y₀ t₀ C n
  obtain ⟨e, combinatoricsGraphDef_234⟩ := combinatoricsGraphDef_234 n
  obtain ⟨a, -, mvpolyPolyDef_720⟩ := matrix_linear_eq_lem_13660 tensorKronecker nm n
  refine ⟨c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e, (), trivial, fun D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 Γ Y B v k Z f IsNormNormLePred p T q => ?_⟩
  obtain ⟨c₁, c1, finrankDef_12⟩ := finrankDef_12 D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨-, ⟨hy, -⟩, -, complexAnalyticDef_134⟩ := complexAnalyticDef_134 D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  replace IsFinrankHasSumSumExistsPred := IsFinrankHasSumSumExistsPred D ι X t s l mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  replace combinatoricsGraphDef_234 := combinatoricsGraphDef_234 D X l s mvpoly_poly_eq_lem_1986.2.2.2.2.1
  replace mvpolyPolyDef_720 := mvpolyPolyDef_720 D l
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := artin_galois_eq_lem_3910 (X := X) (k := k) (Z := Z) (b := b) (by omega) c1 p
  have core_arithmetic_iff_lem_736 := (Nat.pow_le_pow_left matrix_linear_le_lem_512 e).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_left _ (c + (2 * a + 1) + (a + c + 4) * w))))
  have linear_recurrence_eq_lem_476 : 0 < k ∧ c₁ ≤ k ∧ c₁ ≤ c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e := by omega
  generalize c + (2 * a + 1) + (a + c + 4) * w + (2 * b + 3) * e = c' at *
  generalize coreArithmeticDef_224 ι y₀ = y at *
  have matrixLinearDef_900 := fun γ (m : γ ∈ Γ) => matrix_mem_lem_62 sum_eq_lem_2258 s (v.1 m)
  obtain ⟨-, g1, g2, -, coreArithmeticDef_2204⟩ := gp D
  have mvpoly_poly_le_of_submodule_lem : ∀ i l, SchemesCurvesNs922 D B (t i) l → ∃ α ∈ CoreArithmeticNs4008 D, artin_galois_iff_lem_86 l * α = α * artin_galois_iff_lem_86 (t i) ∧ α *ᵥ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := fun i l ⟨α, m, e⟩ =>
    have e' : artin_galois_iff_lem_86 l * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * artin_galois_iff_lem_86 (t i) := (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans (matrix_eq_lem_2850 _ _))
    ⟨_, m.2.1, e', m.1.2.2.2 y hy, by rw [mulVec_mulVec, e', ← mulVec_mulVec, show artin_galois_iff_lem_86 (t i) *ᵥ y = y from (complexAnalyticDef_134 i).2.2.1]⟩
  letI : MulAction Γ {q : Fin 2 × CoreArithmeticNs1920 D.n ℚ // SchemesCurvesNs922 D B (t q.1) q.2} :=
    { smul := fun γ q => ⟨(q.1.1, matrixMatrixDef_106 γ.1 * q.1.2 * matrixMatrixDef_106 γ.1⁻¹), matrix_linear_eq_lem_13144 gp (v.1 γ.2) (matrixLinearDef_900 _ γ.2) q.2⟩
      one_smul := fun q => Subtype.ext (Prod.ext rfl (show matrixMatrixDef_106 1 * _ * matrixMatrixDef_106 1⁻¹ = _ by
        rw [inv_one, show matrixMatrixDef_106 1 = 1 from L.matrix_eq_lem_1670, one_mul, mul_one]))
      mul_smul := fun γ δ q => Subtype.ext (Prod.ext rfl (show artinGaloisDef_1108 ℚ (γ.1 * δ.1) * _ * artinGaloisDef_1108 ℚ (γ.1 * δ.1)⁻¹ =
        artinGaloisDef_1108 ℚ γ.1 * (artinGaloisDef_1108 ℚ δ.1 * _ * artinGaloisDef_1108 ℚ δ.1⁻¹) * artinGaloisDef_1108 ℚ γ.1⁻¹ by simp only [_root_.mul_inv_rev, L.matrix_eq_lem_940, mul_assoc])) }
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := finrankDef_12 k linear_recurrence_eq_lem_476.2.1 Γ {x | MatrixLinearReductionNs D (2 ^ a * Z) x} {q : Fin 2 × CoreArithmeticNs1920 D.n ℚ // SchemesCurvesNs922 D B (t q.1) q.2} (·.1.1)
    (fun q => artin_galois_iff_lem_86 q.1.2) (fun q => f q.1.1 q.1.2)
    ⟨fun q x m => by
      obtain ⟨α, a1, a2, a3⟩ := mvpoly_poly_le_of_submodule_lem _ _ q.2
      obtain ⟨z, -, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (coreArithmeticDef_2204 _ a3.1).2.2.1 x m.1
      have r := (complexAnalyticDef_134 _).2.2.2.2 B _ q.2
      have r := (matrix_linear_eq_lem_10362 r.1 r.2.1).1
      have cm : Commute (artin_galois_iff_lem_86 q.1.2) (ad D.L ℝ z) := (r.1.2 z).trans (by rw [matrix_linear_ne_zero_lem_38 _ r m.2 a3.2])
      exact ⟨_, (g2 _ (g1 z)).2.2 α a1, by rw [← mulVec_mulVec, ← matrix_linear_mem_lem_1776], by rw [← mul_assoc, cm.exp_right.eq, mul_assoc, a2, mul_assoc]⟩,
    fun h h1 h2 i => by
      obtain ⟨α, ⟨a1, a2, q, q0, witt_subspace_eq_lem_336, a3⟩, polynomial_rings_le_lem_1128⟩ := IsFinrankHasSumSumExistsPred _ h h1 (matrix_linear_mem_lem_2484 h2 (Nat.le_add_right _ (c₁ * k ^ 2)))
      have d : IsUnit α.det := Ne.isUnit fun z => (g2 _ a2).1.1.1.ne_zero (((Rat.castHom ℝ).map_det α).symm.trans (by rw [z, map_zero]))
      have e := nonsing_inv_mul_cancel_right α (α * t i) d
      refine ⟨⟨(i, _), α, ⟨a1, a2, q, q0, witt_subspace_eq_lem_336.trans p1, a3⟩, e⟩, rfl, _, a2, (matrix_eq_lem_2850 _ _).symm.trans ((congrArg submoduleMatrixMatrixDef_2 e).trans
        (matrix_eq_lem_2850 _ _)), fun v => (mul_le_mul_of_nonneg_right ?_ (matrix_linear_le_lem_2120 h2.1 _)).trans (polynomial_rings_le_lem_1128 v)⟩
      exact_mod_cast Nat.le_add_left _ _,
    fun h h1 h2 q witt_subspace_eq_lem_336 x m d => by
      have r := fun i => (complexAnalyticDef_134 _).2.2.2.2 B _ (q i).2
      obtain ⟨x', x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := combinatoricsGraphDef_234 ((X + B + 2) ^ b + B) (fun i => (q i).1.2) x (by omega) (fun i => ⟨(r i).1, (r i).2.2.imp
        fun _ z => ⟨z.1, z.2.1.trans (Nat.le_add_right _ _), z.2.2⟩, (m i).2⟩) (matrix_linear_mem_lem_2484 (mvpolyPolyDef_720 _ _ _ h2 d) (by omega))
      refine ⟨x', fun i => ⟨core_arithmetic_le_lem_5742.1, core_arithmetic_le_lem_5916 i⟩, ?_, core_arithmetic_le_lem_5742.1, core_arithmetic_le_lem_5742.2.trans (pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le
        (Nat.cast_pos.2 linear_recurrence_eq_lem_476.1) (Nat.cast_le.2 (by omega))) 2)⟩
      rw [(witt_subspace_eq_lem_336 0).1, (witt_subspace_eq_lem_336 1).1]
      exact T.2 (fun i => (q i).1.2) x' (fun i => (witt_subspace_eq_lem_336 i).1.subst (motive := fun z => SchemesCurvesNs922 D B (t z) _) (q i).2) ⟨⟨matrix_linear_mem_lem_2484 x1.1 core_arithmetic_iff_lem_736, x1.2.1, x1.2.2.imp fun _ z =>
        ⟨z.1.trans core_arithmetic_iff_lem_736, z.2⟩⟩, core_arithmetic_le_lem_5916, h, h1, fun i => (witt_subspace_eq_lem_336 i).2⟩,
    fun γ m => ⟨matrixLinearDef_900 γ m, fun _ => matrix_linear_eq_lem_10338 (v.1 m), fun x n e => congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl n ⟨γ, v.1 m⟩ e)⟩,
    fun r => (fin hy r).subset fun γ m => ⟨v.1 m.1, m.2⟩,
    fun γ q => ⟨rfl, by
      change submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ.1 * q.1.2 * matrixMatrixDef_106 γ.1⁻¹) * _ = _
      rw [matrix_eq_lem_2850, matrix_eq_lem_2850, matrix_eq_lem_926, matrix_eq_lem_926, mul_assoc, (matrix_linear_eq_lem_8980 γ.1).2, mul_one]; rfl, fun x m => (T.1 _ _ q.2 x m).2 γ γ.2⟩,
    fun z => ⟨let ⟨_, _, _, m⟩ := mvpoly_poly_le_of_submodule_lem _ _ z.2; (T.1 _ _ z.2 _ m).1.1, q _ _ z.2⟩⟩
  exact ⟨u, deriv_norm_le_lem_10 cn u1 core_arithmetic_eq_lem_20322, fun x m => (core_arithmetic_eq_lem_20322 x m).1.trans (Nat.cast_le.2 linear_recurrence_eq_lem_476.2.2), fun i l m x n z => wittMvpolyPolyDef_84 ⟨(i, l), m⟩ x n fun _ => mvpolyPolyDef_720 _ _ _ z⟩

end PureShimura.MatrixLinearNs1676.Std
