import Proofs.MatrixLinear.CoreArithmeticNs170ArtinGaloisEq
import Proofs.CoreArithmetic.AbelianHeightsNs314
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearPred2
import Proofs.MatrixLinear.CoreArithmeticNs170MatrixLinearExists
import Proofs.CoreArithmetic.MatrixLinearNs2072CoreArithmeticExists
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
open Matrix Finset NormedSpace Filter Topology
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 IsPolynomialRingsNeZeroPred CoreArithmeticNs4008 Pair IsMatrixMatrixExistsPred24 MatrixLinearReductionNs IsMatrixPrimeNormExistsPred4 WittSubspaceNs304)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 matrixMatrixDef_106 MatrixLinearNs974 ArtinGaloisNs2300 IsMatrixLinearExistsPred494)
open CoreArithmeticNs3740.A
variable {D : PolynomialRingsNs280} {m : ℕ} {ρ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ} {z A B : CoreArithmeticNs1920 m ℝ} {t : Fin 2 → CoreArithmeticNs1920 D.n ℚ} {e : Fin 2 → CoreArithmeticNs1920 m ℚ}
  {g h : CoreArithmeticNs1920 D.n ℝ} {x y : IsPolynomialRingsEqPred490 D.n ℝ}
open MatrixLinearNs1676.MatrixLinearNs2072
theorem matrix_linear_eq_lem_7184 : IsMatrixLinearEqPred1222 := by
  intro _ _ matrix_sum_eq_zero_lem_18 _ core_arithmetic_eq_lem_10090 sum_eq_lem_2258 n m
  obtain ⟨c, hc⟩ := matrix_linear_exists_lem_1416 matrix_sum_eq_zero_lem_18 core_arithmetic_eq_lem_10090 n m
  refine ⟨8 * c + 8 * m + (m * m + 2), fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, mvpolyPolyIdealDef_138⟩ := R.pair
  obtain ⟨x, d, P, P', N, w, w', Δ, i, coreArithmeticDef_482, int, W⟩ := hc D ρ ψ a z y t e X q l R
  have IsPolynomialRingsIffPred36 := fun b => submodule_lt_lem_10 (x := b) (R := matrixMatrixDef_34.range) (j := m * m + 1) int
  have lv : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∃ G, Lift ρ ψ a (matrixMatrixDef_34 γ.1) G ∧ ∀ b ∈ Submodule.span ℤ (CoreArithmeticNs3620 ρ a d) ^ (m * m + 1),
      ∃ b' ∈ Submodule.span ℤ (CoreArithmeticNs3620 ρ a d) ^ (m * m + 1), G * b * G⁻¹ = b + 3 • b' := fun γ u => by
    obtain ⟨u1, core_arithmetic_eq_lem_20322⟩ := ((L.card_abs_eq_lem_4 D 3).1 γ).1 u
    choose C hC using core_arithmetic_eq_lem_20322
    have e1 : γ.1 = 1 + 3 • of C := eq_add_of_sub_eq' (Matrix.ext fun i j => (hC i j).trans (by simp))
    obtain ⟨G, v⟩ := artin_galois_exists_lem_154 p _ (sum_eq_lem_2258 D (matrixMatrixDef_106 γ) 1 R.cut.1 ((L.card_abs_eq_lem_4 D 3).2 γ u1) (by norm_num) (by
      convert (Matrix.isIntegral (of C)).map (Int.castRingHom ℚ).mapMatrix.toIntAlgHom
      ext i j
      by_cases k : i = j <;> simp [matrixMatrixDef_106, e1, k]))
    rw [show artin_galois_iff_lem_86 (matrixMatrixDef_106 γ) = matrixMatrixDef_34 γ.1 from matrix_eq_lem_926 _] at v
    have := submodule_exists_lem_54 (k := 1) (r := 3) (d := d) (j := m * m + 1) v (det_abs_eq_lem_8 p v).1 (.inl rfl) fun v => ⟨of C *ᵥ v, by
      rw [one_smul, matrix_linear_eq_lem_12642, e1, map_add, map_one, map_nsmul, add_mulVec, one_mulVec, smul_mulVec]⟩
    exact ⟨G, v, by simpa only [one_pow, one_smul] using this⟩
  refine ⟨artin_galois_exists_lem_154 p, fun x => matrix_linear_eq_lem_5316 p R.cut.2.1 mvpolyPolyIdealDef_138, fun B α j ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ => ?_, fun γ u => ?_⟩
  · obtain ⟨A, v⟩ := artin_galois_exists_lem_154 p _ core_arithmetic_eq_lem_20322
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := det_abs_eq_lem_8 p v
    obtain ⟨k, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_808 wittMvpolyPolyDef_84
    obtain ⟨r, abelianHeightsDef_526, r1, r2⟩ := matrix_eq_lem_1448.1 (R.den.2.2.2.2.2 j).2
    obtain ⟨-, -, -, e1, -, e2, matrix_linear_eq_lem_9940⟩ := p.inv j
    have matrix_linear_eq_lem_13958 : Commute (artin_galois_iff_lem_86 (e j)) (artin_galois_iff_lem_86 a) := Commute.map e2.symm matrixDef_730
    have hm : Δ.natAbs • r • artin_galois_iff_lem_86 (e j) ∈ Submodule.span ℤ (CoreArithmeticNs3620 ρ a d) ^ (m * m + 1) := by
      rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul, (W.eq _ (matrix_linear_eq_lem_13958.smul_left r)).1]
      refine Submodule.smul_mem _ _ (sum_mem fun i _ => ?_)
      obtain ⟨Y, h⟩ := mul_mem r2 (IsPolynomialRingsIffPred36 _ (W.mem i).2.1)
      rw [← h, card_abs_le_lem_106, Int.cast_smul_eq_zsmul]
      exact Submodule.smul_mem _ _ (W.mem i).1
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := submodule_exists_lem_54 (k := k) (r := 1) (d := d) v core_arithmetic_le_lem_4728 (.inr rfl) (fun v => let ⟨y, h⟩ := linear_recurrence_eq_lem_500 v; ⟨y - v, by
      rw [matrix_linear_eq_lem_7686, ← Nat.cast_smul_eq_nsmul ℝ, ← Rat.cast_natCast, ← matrix_linear_exists_of_matrix_lem_18, ← h]
      exact funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]⟩) (Δ.natAbs • r • artin_galois_iff_lem_86 (e j)) (j := m * m + 1) hm
    have polynomial_rings_eq_lem_3516 : (k ^ (m * m + 1) * (Δ.natAbs * r)) • (A * artin_galois_iff_lem_86 (e j) * A⁻¹) ∈ Submodule.span ℤ (CoreArithmeticNs3620 ρ a d) ^ (m * m + 1) := by
      refine Set.mem_of_eq_of_mem (Eq.trans ?_ polynomial_rings_eq_lem_4406) (add_mem hm (nsmul_mem mvpoly_poly_eq_lem_1986 1))
      simp only [mul_smul, mul_smul_comm, smul_mul_assoc]
    have MatrixLinearNs996 : 0 < k ^ (m * m + 1) * (Δ.natAbs * r) := by have := Int.natAbs_pos.2 W.le.2.1; positivity
    have WittSubspaceWeightNs10 : k ^ (m * m + 1) * (Δ.natAbs * r) ≤ (X + B + 2) ^ (8 * c + 8 * m + (m * m + 2)) := by
      have : Δ.natAbs ≤ (X + 2) ^ c := by
        have := W.le.2.2
        rw [← Int.cast_abs, ← Nat.cast_natAbs] at this
        exact_mod_cast this
      refine (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : k ≤ X + B + 2) _) (Nat.mul_le_mul (this.trans
        (Nat.pow_le_pow_left (by omega : _ ≤ X + B + 2) _)) (by omega : r ≤ X + B + 2))).trans ?_
      rw [← pow_succ, ← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    generalize k ^ (m * m + 1) * (Δ.natAbs * r) = N at polynomial_rings_eq_lem_3516 MatrixLinearNs996 WittSubspaceWeightNs10
    obtain ⟨Y, hY⟩ := IsPolynomialRingsIffPred36 _ polynomial_rings_eq_lem_3516
    have matrix_linear_eq_lem_662 : artin_galois_iff_lem_86 ((N : ℚ)⁻¹ • PolynomialRingsNs1684.matrixMatrixDef_106 Y) = A * artin_galois_iff_lem_86 (e j) * A⁻¹ := by
      rw [sum_eq_lem_954, map_smul, ← sum_eq_lem_954, matrix_eq_lem_926, hY, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 MatrixLinearNs996.ne')]
    have matrix_linear_eq_lem_8308 := (congrArg (· * A) matrix_linear_eq_lem_662).trans ((mul_assoc _ _ _).trans ((congrArg _ core_arithmetic_le_lem_4728).trans (mul_one _)))
    refine ⟨_, ⟨A, v, matrix_linear_eq_lem_8308⟩, matrix_eq_lem_1448.2 ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10, matrix_linear_eq_lem_662 ▸ ⟨Y, hY⟩⟩, fun γ u h => ?_⟩
    obtain ⟨G, g1, g2⟩ := lv γ u
    obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, -⟩ := det_abs_eq_lem_8 p g1
    refine ⟨G * A, (congrArg (Lift ρ ψ a · (G * A)) ((map_mul matrixDef_730 (matrixMatrixDef_106 γ) α).trans (congrArg (· * artin_galois_iff_lem_86 α) (matrix_eq_lem_926 γ.1)))).mpr
      (matrix_linear_eq_lem_102 g1 v), ?_⟩
    let C := fun b => Commute b (artin_galois_iff_lem_86 a) ∧ ∀ x, t j *ᵥ x = x → Commute b (combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 (α *ᵥ x)))
    have IsNormLePred22 : ∀ {G G' u v : CoreArithmeticNs1920 m ℝ} (i : G' * G = 1), G * u = v * G → val_lt_lem_128 i u = v := fun i h =>
      (congrArg (· * _) h).trans ((mul_assoc _ _ _).trans ((congrArg _ (mul_eq_one_comm.1 i)).trans (mul_one _)))
    have c0 : ∀ x, val_lt_lem_128 core_arithmetic_le_lem_4728 (combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 x)) = combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 (α *ᵥ x)) := fun x => IsNormLePred22 core_arithmetic_le_lem_4728 (matrix_linear_eq_lem_7686 α x ▸ v.2.2 _)
    have c1 : ∀ b, C b → Commute b (val_lt_lem_128 core_arithmetic_le_lem_4728 (artin_galois_iff_lem_86 (e j))) := fun b k => by
      obtain ⟨b, rfl⟩ : ∃ b', val_lt_lem_128 core_arithmetic_le_lem_4728 b' = b := ⟨A⁻¹ * (b * A), IsNormLePred22 core_arithmetic_le_lem_4728 (by rw [← mul_assoc, core_arithmetic_le_lem_2850, one_mul])⟩
      have mvpolyPolyAbsDef_78 : Function.Injective (val_lt_lem_128 core_arithmetic_le_lem_4728) := fun x y h => (IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_2850).mul_left_cancel
        ((IsUnit.of_mul_eq_one _ core_arithmetic_le_lem_4728).mul_right_cancel h)
      refine Commute.map (matrix_linear_mem_of_submodule_lem_230 (W := LinearMap.eqLocus (.mulRight ℝ (artin_galois_iff_lem_86 (e j))) (.mulLeft ℝ (artin_galois_iff_lem_86 (e j)))) (S := (fun b => (b, b)) ''
        insert a ((fun x => ∑ k, x k • ρ k) '' {x | t j *ᵥ x = x})) (fun c h => Commute.map (R.cen j c (h _ ⟨_, .inl rfl, rfl⟩)
          fun x u => h _ ⟨_, .inr ⟨x, u, rfl⟩, rfl⟩) matrixDef_730) (Set.forall_mem_image.2 (Set.forall_mem_insert.2 ⟨Commute.of_map mvpolyPolyAbsDef_78 ?_,
            Set.forall_mem_image.2 fun x u => Commute.of_map mvpolyPolyAbsDef_78 ?_⟩))) _
      exacts [(congrArg _ (IsNormLePred22 core_arithmetic_le_lem_4728 v.2.1)).mpr k.1, (congrArg _ ((congrArg _ (sum_eq_lem_2360 x)).trans (c0 x))).mpr (k.2 x u)]
    have coreArithmeticDef_2204 : matrixMatrixDef_106 γ * matrixMatrixDef_106 γ⁻¹ = 1 := (map_mul (Int.castRingHom ℚ).mapMatrix _ _).symm.trans (by rw [γ.mul_inv, map_one])
    have a1 := artinGaloisDef_752 u1
    have := matrix_linear_eq_of_submodule_lem_42 IsPolynomialRingsIffPred36 (val_lt_lem_128 mvpolyPolyDef_950) g2 MatrixLinearNs996 polynomial_rings_eq_lem_3516 ((map_mul (val_lt_lem_128 core_arithmetic_le_lem_4728) _ _).symm.trans (congrArg _ ((map_mul matrixDef_730 _ _).symm.trans (congrArg _ e1))))
      fun k => c1 _ (by
        induction k with
        | zero => exact ⟨(congrArg _ (IsNormLePred22 core_arithmetic_le_lem_4728 v.2.1)).mp (matrix_linear_eq_lem_13958.map (val_lt_lem_128 core_arithmetic_le_lem_4728)), fun x u => (congrArg _ ((congrArg _ (sum_eq_lem_2360 x)).trans (c0 x))).mp
            ((Commute.map ((matrix_linear_eq_lem_9940 x).1 u).symm matrixDef_730).map (val_lt_lem_128 core_arithmetic_le_lem_4728))⟩
        | succ k ih =>
          rw [pow_succ']
          refine ⟨(congrArg _ (IsNormLePred22 mvpolyPolyDef_950 g1.2.1)).mp (ih.1.map (val_lt_lem_128 mvpolyPolyDef_950)), fun x u => (congrArg _ (IsNormLePred22 mvpolyPolyDef_950 ((g1.2.2 _).trans ?_))).mp
            ((ih.2 ((α⁻¹ * matrixMatrixDef_106 γ⁻¹ * α) *ᵥ x) ?_).map (val_lt_lem_128 mvpolyPolyDef_950))⟩
          · rw [← matrix_eq_lem_926, matrix_linear_eq_lem_7686, mulVec_mulVec, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_assoc _ α, a1, mul_one]
            exact congrArg (fun b => combinatoricsGraphDef_26 ρ (matrix_linear_prop_of_prime_lem_26 (b *ᵥ x)) * G) ((congrArg (· * α) coreArithmeticDef_2204).trans (one_mul α))
          · have := congrArg (α⁻¹ * matrixMatrixDef_106 γ⁻¹ * · * matrixMatrixDef_106 γ⁻¹ * α) h
            simp only [mul_assoc, ← mul_assoc (matrixMatrixDef_106 γ⁻¹) (matrixMatrixDef_106 γ), ← mul_assoc (matrixMatrixDef_106 γ) (matrixMatrixDef_106 γ⁻¹), ← mul_assoc α⁻¹ α, coreArithmeticDef_2204, mul_eq_one_comm.1 coreArithmeticDef_2204,
              mul_eq_one_comm.1 a1, one_mul, mul_one] at this
            simp only [mulVec_mulVec, mul_assoc, this]
            simp only [← mulVec_mulVec, u])
    rw [mul_assoc G, ← matrix_linear_eq_lem_8308, matrix_linear_eq_lem_662, ← mul_assoc _ G]
    exact (congrArg (· * G * A) this.symm).trans (congrArg (· * A) ((mul_assoc _ _ _).trans ((congrArg _ mvpolyPolyDef_950).trans (mul_one _))) |>.trans
      (mul_assoc _ _ _))
  obtain ⟨G, g1, g2⟩ := lv γ u
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68⟩ := det_abs_eq_lem_8 p g1
  have PolynomialRingsNs1210 : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  have cm : ∀ {b c : CoreArithmeticNs1920 m ℚ}, Commute (artin_galois_iff_lem_86 b) (artin_galois_iff_lem_86 c) → b * c = c * b := Commute.of_map matrix_inj_eq_lem_40
  obtain ⟨κ, ⟨A, hA⟩, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := matrix_linear_exists_lem_10 PolynomialRingsNs1210 (Nat.pos_of_ne_zero fun z => a0 (Matrix.ext fun i => (Fin.cast z i).elim0)) W i core_arithmetic_eq_lem_9840 g1.2.1 prop_fld_68
    (fun b u => ⟨(Subring.mem_centralizer_iff.1 (submodule_lt_lem_10 (R := Subring.centralizer {artin_galois_iff_lem_86 a}) (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩) _ rfl
      exacts [Commute.one_right _, rfl, (matrix_linear_eq_lem_3282 p _).symm.smul_right _]) u) _ rfl).symm, IsPolynomialRingsIffPred36 b u,
        let ⟨b', u', h⟩ := g2 b u; h ▸ add_mem (IsPolynomialRingsIffPred36 b u) (nsmul_mem (IsPolynomialRingsIffPred36 b' u') 3)⟩) (by
      rintro _ ⟨Z, rfl⟩ h n
      rw [← matrix_eq_lem_926] at h n ⊢
      exact (polynomialRingsDef_528 p.cm.2.2.2.1 (R.convex_measure_eq_lem_564 _ (cm (h _ (.refl _)).symm) fun k => cm (h _ (submodule_mem_lem_64 (ρ := ρ) k ▸ matrix_linear_eq_lem_3282 p _)).symm)
        fun z => n (z ▸ map_zero matrixDef_730)).map matrixDef_730) fun u v h => by
      have st : ∀ s, a * s = s * a → ∀ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (submoduleDef_248 v)),
          s *ᵥ x ∈ (Subalgebra.centralizer ℚ {a}).toSubmodule.map ((mulVecBilin ℚ ℚ).flip (submoduleDef_248 v)) := by
        rintro s k _ ⟨b, m, rfl⟩
        exact ⟨s * b, (Subalgebra.centralizer ℚ {a}).mul_mem (fun _ z => z ▸ k) m, (mulVec_mulVec (submoduleDef_248 v) s b).symm⟩
      refine (matrix_linear_mem_of_submodule_lem_140 p mvpolyPolyIdealDef_138 R.convex_measure_eq_lem_564 _ (st a rfl) fun k => st _ (p.lie k k).2.2).symm.imp (fun z => ?_) fun z => funext fun i => ?_
      · obtain ⟨b, m, e⟩ := z.ge (Submodule.mem_top (x := submoduleDef_248 u))
        have := h (artin_galois_iff_lem_86 b) (Commute.map (m a rfl).symm matrixDef_730)
        rw [show (fun i => (v i : ℝ)) = matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 v) from funext fun _ => (Rat.cast_intCast _).symm, matrix_linear_eq_lem_7686, show b *ᵥ submoduleDef_248 v = submoduleDef_248 u from e,
          show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 u) = fun i => (u i : ℝ) from funext fun _ => Rat.cast_intCast _, dotProduct_self_eq_zero] at this
        exact funext fun i => Int.cast_eq_zero.1 (congrFun this i)
      · exact Int.cast_eq_zero.1 (congrFun (z.le ⟨1, (Subalgebra.centralizer ℚ {a}).one_mem, one_mulVec _⟩ : submoduleDef_248 v = 0) i)
  have a1 : PolynomialRingsNs1684.matrixMatrixDef_106 A * a = a * PolynomialRingsNs1684.matrixMatrixDef_106 A := cm (by rw [matrix_eq_lem_926, hA]; exact Commute.mul_left g1.2.1 (linear_recurrence_eq_lem_486 _ (.refl _)).symm)
  have a2 : ∀ x, artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A) * combinatoricsGraphDef_26 ρ x = combinatoricsGraphDef_26 ρ (matrixMatrixDef_34 γ.1 *ᵥ x) * artin_galois_iff_lem_86 (PolynomialRingsNs1684.matrixMatrixDef_106 A) := fun x => by
    rw [matrix_eq_lem_926, hA, mul_assoc, ← (linear_recurrence_eq_lem_486 _ (matrix_linear_eq_lem_3282 p x)).eq, ← mul_assoc, g1.2.2, mul_assoc]
  refine ⟨A, fun z => ?_, Rat.cast_le (K := ℝ).1 ?_, a1, a2⟩
  · obtain ⟨v, v0, v1⟩ := (exists_mulVec_eq_zero_iff (M := PolynomialRingsNs1684.matrixMatrixDef_106 A)).2 ((Int.cast_det A).symm.trans (Int.cast_eq_zero.2 z))
    have st : ∀ s s', PolynomialRingsNs1684.matrixMatrixDef_106 A * s = s' * PolynomialRingsNs1684.matrixMatrixDef_106 A → ∀ x ∈ LinearMap.ker (PolynomialRingsNs1684.matrixMatrixDef_106 A).mulVecLin, s *ᵥ x ∈ LinearMap.ker (PolynomialRingsNs1684.matrixMatrixDef_106 A).mulVecLin :=
      fun s s' k x (m : _ *ᵥ x = 0) => (mulVec_mulVec x _ s).trans (by rw [k, ← mulVec_mulVec, m, mulVec_zero])
    refine (matrix_linear_mem_of_submodule_lem_140 p mvpolyPolyIdealDef_138 R.convex_measure_eq_lem_564 _ (st a a a1) fun k => st _ (∑ l, (matrixMatrixDef_106 γ *ᵥ Pi.single k 1) l • ρ l) (matrix_inj_eq_lem_40 ?_)).elim (fun z => v0 (z.le v1))
      fun z => linear_recurrence_eq_lem_476 ((IsUnit.of_mul_eq_one _ core_arithmetic_eq_lem_9840).mul_right_eq_zero.1 ?_)
    · rw [map_mul, map_mul, ← sum_eq_lem_954, ← sum_eq_lem_954, ← sum_eq_lem_954, sum_eq_lem_2360, ← submodule_mem_lem_64, a2, ← matrix_linear_eq_lem_7686, show artin_galois_iff_lem_86 (matrixMatrixDef_106 γ) = matrixMatrixDef_34 γ.1 from matrix_eq_lem_926 _,
        show matrix_linear_prop_of_prime_lem_26 (Pi.single k 1) = Pi.single k 1 from funext fun i => by by_cases h : i = k <;> simp [matrix_linear_prop_of_prime_lem_26, h]]
    · rw [← hA, ← matrix_eq_lem_926, toLin'.map_eq_zero_iff.1 (LinearMap.ker_eq_top.1 z), sum_eq_lem_954, map_zero]
  have core_arithmetic_le_lem_3670 : artin_galois_iff_lem_86 ψ * artin_galois_iff_lem_86 ψ⁻¹ = 1 := (map_mul matrixDef_730 _ _).symm.trans (by rw [mul_nonsing_inv _ p.cm.2.1.isUnit, map_one])
  have core_arithmetic_le_lem_3792 := L.core_arithmetic_eq_lem_19690 ((Real.pi / 2) • matrixDef_326 ρ z x)
  have := (matrix_linear_le_lem_264 (y := exp (-((Real.pi / 2) • matrixDef_326 ρ z x)) * (artin_galois_iff_lem_86 ψ⁻¹ * (κᵀ * artin_galois_iff_lem_86 ψ)) * wittSubspaceDef_1018 ρ z x) i (by
    simp only [← coreArithmeticDef_482, ← mul_assoc, mul_assoc (artin_galois_iff_lem_86 ψ) _ (exp _), core_arithmetic_le_lem_3792, core_arithmetic_le_lem_3670, mul_one, one_mul]) PolynomialRingsNs1210 linear_recurrence_eq_lem_500).trans
      (computable_le_lem_16 PolynomialRingsNs1210 (by omega : _ ≤ 8 * c + 8 * m + (m * m + 2)))
  rw [mul_assoc, (linear_recurrence_eq_lem_486 _ (matrix_linear_mem_lem_486 p (.refl _) (matrix_linear_eq_lem_3282 p x).symm).symm).eq, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_3792, one_mul,
    ← g1.1] at this
  rw [show ∀ b : CoreArithmeticNs1920 m ℚ, (b.trace : ℝ) = (matrixDef_730 b).trace from fun b => by simp [matrixDef_730, trace], map_mul, map_mul, map_mul, submodule_mem_lem_234, ← sum_eq_lem_954 (PolynomialRingsNs1684.matrixMatrixDef_106 A),
    matrix_eq_lem_926, hA]
  simpa only [transpose_mul, mul_assoc, sum_eq_lem_954, Rat.cast_pow, Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using this
end PureShimura.MatrixLinearNs1676.CoreArithmeticNs170
