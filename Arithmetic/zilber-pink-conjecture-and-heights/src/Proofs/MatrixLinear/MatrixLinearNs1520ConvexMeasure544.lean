import Proofs.MatrixLinear.MatrixLinearNs1520MvpolyPolyMvpoly
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520
open Matrix NumberField MatrixLinearNs2200
open L (MatrixLinearNs2814 matrixDef_210 matrix_eq_lem_1910 matrix_linear_eq_zero_lem_1314 matrix_linear_eq_lem_7996 matrix_linear_eq_lem_7480 sum_mem_lem_2116 sum_eq_zero_lem_176 matrix_linear_eq_lem_2948 matrix_linear_eq_lem_290)
open E (AlgClosureLoc10)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 euclid_norm_eq_lem_8)
open W (coreArithmeticDef_224)
section
variable {n m : ℕ} {L : MatrixMatrixSumStruct n} {L₁ : MatrixMatrixSumStruct m} {T : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} (R : MatrixLinearNs932 L T) {e ε π : CoreArithmeticNs1920 n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : MatrixLinearNs904 L L₁ J J' ε) {Y : IsPolynomialRingsEqPred490 m ℂ} {u : IsPolynomialRingsEqPred490 n ℂ}
include p
end
variable {D D' : PolynomialRingsNs280} {i : ArtinGaloisNs846 D D'} {c q c₁ C C' q₁ : ℕ} {s : CoreArithmeticNs1540 i c q} {τ : CoreArithmeticNs1994 s} (κ : MatrixLinearNs2634 τ c₁ C C' q₁)
theorem convexMeasureDef_544 [PureShimuraBounds.T.Sc] (prod_mem_of_submodule_lem_12 : PureShimura.CoreArithmeticNs2568.T.IsMvpolyPolyExistsPred266) (artin_galois_eq_lem_2298 : IsFinrankPrimeNormExistsPred2) (artin_galois_eq_lem_918 : IsFinrankLogPrimeExistsPred) (core_arithmetic_eq_lem_20068 : IsContExistsPred12) : PureShimura.CoreArithmeticNs2568.T.CurveReduction := by
  intro c c₁
  refine (prod_mem_of_submodule_lem_12 c₁).core_arithmetic_eq_lem_240 fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e matrixLinearDef_216 pa matrix_linear_le_lem_2338
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := deriv_eq_lem_6 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := sum_eq_lem_696 κ.b s.det_le_lem_16.1.fa.2.2.1
  have q0 := κ.b.complexAnalyticDef_134.2.1
  have IsAbsLePred194 : polynomial_rings_eq_of_matrix_lem_166 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) := matrix_sum_eq_lem_132 (Rat.castHom ℂ) y'
  have coreArithmeticDef_1150 : IsNilpotent (ad κ.D₁.L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))) := IsAbsLePred194 ▸ matrixLinearDef_216.map (Rat.castHom ℂ).mapMatrix
  have ce := matrix_linear_eq_zero_lem_170 s.R' p (complexAnalyticDef_58 s core_arithmetic_eq_lem_20068) coreArithmeticDef_1150 (IsAbsLePred194 ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) = κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') := fun σ =>
    (matrix_eq_lem_2548 σ _ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => artin_galois_le_lem_16 s.R' (p.map σ) (r := matrix_linear_prop_of_prime_lem_26 y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.complexAnalyticDef_134.2.2.1.2.2.2.1 _ s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.1.1)) (by
      rw [MatrixLinearNs2634.x', coreArithmeticDef_224, L.matrix_linear_eq_of_matrix_lem_1158, show Matrix.map _ Complex.ofReal = (matrixMatrixDef_208 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [matrixMatrixDef_208],
        mulVec_mulVec, ← complex_analytic_eq_of_matrix_lem_20, matrix_eq_lem_2552 p κ.b.combinatoricsGraphDef_306.2.2.2.1]
      exact matrix_linear_mem_lem_1748 s.R' (p.map σ).e (L.convex_measure_iff_lem_52.2 fun φ =>
        L.matrix_linear_iff_lem_1258.1 s.IsMvpolyPolyCoeffNeZeroPred.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (linear_recurrence_eq_of_computable_lem s κ.b.rat.1 σ) (linear_recurrence_eq_of_computable_lem s κ.b.rat.2.1 σ) k (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr k).2.2.2.2.1
  have sum_le_lem_288 : ∀ (l : CoreArithmeticInjNs2) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [MatrixLinearNs1282.matrix_lt_lem_16 _ h]; exact one_le_pow₀ (sum_le_lem_8 l)
    have h_step_hyp_48574 : ConvexMeasureSitesNs (polynomialRingsDef_1212 l) 1 (Rat.castHom ℚ_[l] ∘ submoduleDef_248 y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have mvpolyPolyMvpolyDef_202 : Rat.castHom ℚ_[l] ∘ y' = (convexMeasureDef_662 l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ submoduleDef_248 y) := e ▸ matrix_eq_lem_2548 _ _ _
    rw [show mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, polynomialRingsDef_192, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine matrix_linear_le_lem_1370 κ artin_galois_eq_lem_918 m (by positivity) ce (fun z => matrix_le_lem_144 (sp l m k ((κ.on l m).2.2.1 ▸ polynomialRingsDef_192) _ z ?_) ?_) σ j
      · rw [mvpolyPolyMvpolyDef_202, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ MatrixLinearNs2280.suppCoeffDef kK.1.2.1.1 h_step_hyp_48574 one_pos.le one_pos.le
      · rw [pow_mul', ← MatrixLinearNs1282.matrix_lt_lem_16 (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine IsMvpolyPolyCardExistsPred10 κ artin_galois_eq_lem_918 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [mvpolyPolyMvpolyDef_202]
      refine (MatrixLinearNs2280.suppCoeffDef ((tr.2.2 l).1 m).1 h_step_hyp_48574 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← matrix_norm_eq_lem_2 (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have IsMvpolyPolyMatrixExistsPred80 : ∀ k, (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      core_arithmetic_eq_lem_90 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π j) (κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (IsMvpolyPolyMatrixExistsPred80 k)
        (core_arithmetic_eq_lem_90 (A := matrix_linear_mem_lem_2370 D.L ℂ) (fun _ _ => intCast_mem _ _) (core_arithmetic_eq_lem_90 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.1 a b)) IsMvpolyPolyMatrixExistsPred80) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * IsMvpolyPolyMvpolyLePred2 D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y')) := fun φ => by
      obtain ⟨σ, h⟩ := PolynomialRingsNs606.PolynomialRingsNs402.artin_galois_eq_lem_8568 (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.IsMvpolyPolyCoeffNeZeroPred.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [matrix_linear_eq_lem_10408, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := artin_galois_eq_lem_2298 _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * euclid_norm_eq_lem_8 κ.D₁ κ.x' (matrix_linear_prop_of_prime_lem_26 y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (sum_le_lem_288 ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) matrix_linear_le_lem_2338 Module.finrank_pos.ne').not_ge this)
  have t := convex_measure_mem_lem_12 s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 y') = 0 := L.matrix_linear_eq_zero_lem_210 D.mem (sum_eq_of_matrix_lem_110 s.R' (fun b w => by rw [zero_mulVec, (s.R'.norm_le_of_matrix_abs_lem_2 _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.norm_le_of_matrix_abs_lem_2 _ t).2 k).1, nil' p coreArithmeticDef_1150 (s.R'.matrix_linear_iff_of_submodule_lem_24 k).1 ((s.R'.norm_le_of_matrix_abs_lem_2 _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (prime_exists_of_ideal_lem_2 κ.b fun σ => by rw [← sY, u, MatrixLinearNs1282.artin_galois_eq_zero_lem]) k))
  have : submoduleDef_248 y = 0 := by rw [← one_mulVec (submoduleDef_248 y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs1520
