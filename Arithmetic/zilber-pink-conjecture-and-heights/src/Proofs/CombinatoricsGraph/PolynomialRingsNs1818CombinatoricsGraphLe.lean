import Proofs.AbelianHeights.ZCardStruct40
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208
import Proofs.MatrixLinear.LMatrixMatrix250

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z.PolynomialRingsNs1818
open PureShimura PureShimura.Z PureShimura.Z.ConvexMeasureSitesNs PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806 Matrix PolynomialRingsNs274
attribute [local irreducible] tensorPower
variable {n k l R X a b q d : ℕ} {F : ℕ → ℕ} {D : PolynomialRingsNs280} {L : MatrixMatrixSumStruct n} {M N g g' : CoreArithmeticNs1920 n ℝ} {y : IsPolynomialRingsEqPred490 n ℝ}
theorem combinatorics_graph_le_lem_1364 (h : k ≤ l) : A k R ≤ A l R := Function.monotone_iterate_of_id_le (f := ack 6) (fun x => (lt_ack_right 6 x).le) h R
theorem polynomial_rings_eq_lem_4284 (g : PolynomialRingsNs712 F) (b : ContainsSpecialLinear R) (k : ℕ) (h : k ≤ 99 := by omega) : tensorPower^[k] R ≤ F R := (mvpoly_poly_le_lem_174 b).trans ((combinatorics_graph_le_lem_1364 (by omega)).trans (g.le R))
theorem combinatorics_graph_le_lem_3060 (g : PolynomialRingsNs712 F) (h : k ≤ 99) : F^[k] R ≤ IsCombinatoricsGraphLePred60 F R :=
  Function.monotone_iterate_of_id_le (f := F) (fun x => (combinatorics_graph_le_lem_1364 (Nat.zero_le 9)).trans (g.le x)) h R
theorem tensor_liouville_eq_of_abs_lem_2 {K : Type} [CommRing K] {z : K} {u v : ℤ} (p : 0 < u) (h : u ≤ b) (h' : |v| ≤ b) (e : u * z = v) : PolynomialRingsNs410 b z := by
  have c : ∀ i, (Polynomial.C u * .X + .C (-v)).coeff i = (if i = 1 then u else 0) + if i = 0 then -v else 0 :=
    fun i => by rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  have d : 1 ≤ b := by omega
  refine ⟨Polynomial.C u * Polynomial.X + Polynomial.C (-v), fun z => ?_, (Polynomial.natDegree_linear_le (a := u) (b := -v)).trans d,
    fun i => ?_, ?_⟩
  · have := c 1
    rw [z, Polynomial.coeff_zero, if_pos rfl, if_neg one_ne_zero] at this
    omega
  · rw [c, abs_le]
    rw [abs_le] at h'
    split_ifs <;> omega
  · rw [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X, eq_intCast, eq_intCast, e, Int.cast_neg, add_neg_cancel]
theorem combinatorics_graph_eq_of_abs_lem {r : ℚ} (h : r.den ≤ b) (h' : |r.num| ≤ b) : PolynomialRingsNs410 b r :=
  tensor_liouville_eq_of_abs_lem_2 (Nat.cast_pos.2 r.den_pos) (Nat.cast_le.2 h) h' ((congrArg (· * r) (Int.cast_natCast _)).trans r.den_mul_eq_num)
def AbelianHeightsNs314 (X k : ℕ) (M : CoreArithmeticNs1920 n ℝ) : Prop := ∀ i j, |M i j| ≤ (X : ℝ) ^ k
theorem matrix_linear_le_lem_2338 (c : n ≤ X) {f : Fin n → ℝ} (h : ∀ i, |f i| ≤ (X : ℝ) ^ k) : |∑ i, f i| ≤ (X : ℝ) ^ (k + 1) :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => h i).trans (by
    rw [Finset.card_fin, nsmul_eq_mul, pow_succ']; gcongr))
theorem artin_galois_le_lem_818 {u v : ℝ} (h : |u| ≤ (X : ℝ) ^ k) (h' : |v| ≤ (X : ℝ) ^ l) : |u * v| ≤ (X : ℝ) ^ (k + l) := by rw [abs_mul, pow_add]; gcongr
theorem AbelianHeightsNs314.mul (h : AbelianHeightsNs314 X k M) (c : n ≤ X) (h' : AbelianHeightsNs314 X l N) : AbelianHeightsNs314 X (k + l + 1) (M * N) := fun _ _ => matrix_linear_le_lem_2338 c fun _ => artin_galois_le_lem_818 (h _ _) (h' _ _)
theorem combinatoricsGraphDef_40 {B : CoreArithmeticNs1920 n ℤ} (h : ∀ i j, |B i j| ≤ X) : AbelianHeightsNs314 X 1 (B.map Int.cast) := fun i j => by
  rw [pow_one, map_apply]; exact_mod_cast h i j
theorem matrixLinearDef_962 (s : ConvexMeasurePermNs L X) : AbelianHeightsNs314 X 4 (matrix_linear_mem_lem_2370 L ℝ) := fun i j => by
  have := matrix_linear_le_lem_2338 s.1 fun a => (combinatoricsGraphDef_40 (s.2 i)).mul s.1 (combinatoricsGraphDef_40 (s.2 j)) a a
  simpa [matrix_linear_mem_lem_2370, trace, mul_apply] using this
theorem sumProdDef_16 (s : ConvexMeasurePermNs L X) (c : 3 ≤ X) (h : ∀ i, |y i| ≤ X) : AbelianHeightsNs314 X 13 (matrixMatrixDef_250 L y) := fun i j => by
  have a : AbelianHeightsNs314 X 3 (ad L ℝ y) := fun i j => by
    rw [ad, Matrix.sum_apply]; exact matrix_linear_le_lem_2338 s.1 fun a => artin_galois_le_lem_818 ((h a).trans_eq (pow_one _).symm) (combinatoricsGraphDef_40 (s.2 a) i j)
  refine (abs_neg _).trans_le ((matrixLinearDef_962 s).mul (l := 8) s.1 (fun i j => ?_) i j)
  have t : |(ad L ℝ y * ad L ℝ y) i j| ≤ (X : ℝ) ^ 7 := a.mul s.1 a i j
  have x : (3 : ℝ) ≤ X := by exact_mod_cast c
  have o : |(1 : CoreArithmeticNs1920 n ℝ) i j| ≤ (X : ℝ) ^ 7 := le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (by linarith))
  change |(1 : CoreArithmeticNs1920 n ℝ) i j + 2 * (ad L ℝ y ^ 2) i j| ≤ _
  rw [pow_two, pow_succ _ 7]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  linarith [mul_le_mul_of_nonneg_left x ((abs_nonneg _).trans o)]
theorem combinatorics_graph_eq_lem_3962 (h : MatrixLinearNs2814 L g) (e : g * g' = 1) (y v) : g *ᵥ v ⬝ᵥ matrixMatrixDef_250 L (g *ᵥ y) *ᵥ g *ᵥ v = v ⬝ᵥ matrixMatrixDef_250 L y *ᵥ v := by
  have t : matrixDef_210 L (g *ᵥ y) * g = g * matrixDef_210 L y := by
    rw [matrixDef_210, matrixDef_210, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, pow_two, pow_two, mul_assoc, ← h y, ← mul_assoc, ← h y,
      mul_assoc]
  change _ ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L _)) *ᵥ _ = _ ⬝ᵥ (-(matrix_linear_mem_lem_2370 L ℝ * matrixDef_210 L _)) *ᵥ _
  rw [mulVec_mulVec, neg_mul, mul_assoc, t, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mul_neg, ← mul_assoc, ← mul_assoc, h.matrix_linear_mem_lem_2370 e]
theorem combinatorics_graph_le_lem_1756 (h : y ∈ matrix_linear_nonempty_lem_12 L) (u w) : (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ w) ^ 2 ≤ (u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ u) * (w ⬝ᵥ matrixMatrixDef_250 L y *ᵥ w) := by
  have IsMatrixSumEqPred2 : ∀ M : CoreArithmeticNs1920 n ℝ, Mᵀ = M → ∀ u w, u ⬝ᵥ M *ᵥ w = w ⬝ᵥ M *ᵥ u := fun M e u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, e, dotProduct_comm]
  have e : ∀ w, matrixMatrixDef_250 L y *ᵥ w = -(matrix_linear_mem_lem_2370 L ℝ *ᵥ matrixDef_210 L y *ᵥ w) := fun w => by rw [mulVec_mulVec, ← neg_mulVec]; rfl
  have := discrim_le_zero (a := u ⬝ᵥ matrixMatrixDef_250 L y *ᵥ u) (b := -2 * (u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ w)) (c := w ⬝ᵥ matrixMatrixDef_250 L y *ᵥ w) fun t => by
    have := (matrix_linear_eq_lem_5762 h).posSemidef.dotProduct_mulVec_nonneg (t • u + matrixDef_210 L y *ᵥ w)
    rw [star_trivial, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, IsMatrixSumEqPred2 (matrixMatrixDef_250 L y) (matrix_linear_eq_lem_5762 h).1 (matrixDef_210 L y *ᵥ w) (t • u), e (matrixDef_210 L y *ᵥ w), coeff_abs_eq_zero_lem h,
      dotProduct_neg (matrixDef_210 L y *ᵥ w), IsMatrixSumEqPred2 (matrix_linear_mem_lem_2370 L ℝ) (Matrix.ext fun _ _ => congrArg Int.cast (trace_mul_comm _ _)) (matrixDef_210 L y *ᵥ w), ← dotProduct_neg,
      ← e] at this
    simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_neg] at this
    linarith
  rw [discrim] at this
  linarith
theorem combinatorics_graph_eq_lem_3614 {α γ} (q0 : 0 < q) (h : MatrixLinearNs2350 D q α) (m : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) : MatrixLinearNs2350 D q (submoduleDef_162 γ * α) :=
  ⟨det_eq_lem_328 (core_arithmetic_mem_lem_410 m) h.1, core_arithmetic_dvd_lem_56 q0 (by rw [← mul_smul_comm]; exact mul_mem ⟨γ.1, rfl⟩ (matrix_lt_lem_142 h.2))⟩

theorem combinatorics_graph_eq_lem_3284 : IsAbelianHeightsEqPred644 := fun F matrixLinearDef_1292 matrix_linear_exists_lem_470 _ D R b s l q matrixDef_730 q0 α h => by
  obtain ⟨γ, m, P, artinGaloisDef_1286, artinGaloisDef_632, χ, -, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := (matrix_linear_exists_lem_470 D R s).1 _ (core_arithmetic_mem_lem_602 h.1 (mem_connectedComponentIn D.mem))
  have h' := combinatorics_graph_eq_lem_3614 q0 h m
  rw [← core_arithmetic_mem_lem_614, ← submodule_eq_lem_418] at artinGaloisDef_632 complexAnalyticDef_38 complexAnalyticDef_128
  refine ⟨γ, m, ?_⟩
  generalize submoduleDef_162 γ * α = β at *
  have x1 : R + 1 ≤ F R := le_trans (by nlinarith) ((sqrt_norm_sum_le_lem R).trans (polynomial_rings_eq_lem_4284 matrixLinearDef_1292 s.1 1))
  have mvpoly_poly_eq_lem_126 : 65536 ≤ F R := le_trans s.1 (by omega)
  replace l : F R ^ 18 ≤ b := (artin_galois_le_of_nat_deg_lem (by omega) (by omega)).trans ((polynomial_rings_eq_lem_4284 matrixLinearDef_1292 mvpoly_poly_eq_lem_126 1).trans ((combinatorics_graph_le_lem_3060 (k := 2) matrixLinearDef_1292 (by omega)).trans l))
  generalize F R = X at *
  have c : D.n ≤ X := s.2.1.1.trans (by omega)
  have x0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have B := sumProdDef_16 (L := D.L) (y := D.y₀) ⟨c, fun i j k => (s.2.1.2 i j k).trans (by omega)⟩ (by omega) fun i => by
    obtain ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := s.2.2 (i, ())
    have := (K.MatrixLinearNs2644.norm_le_lem_130 R (D.y₀ i) ⟨p, p1, p2, core_arithmetic_ne_zero_lem_70, (Polynomial.aeval_algHom_apply Complex.ofRealHom.toIntAlgHom _ p).trans
      ((congrArg _ matrix_linear_le_lem_512).trans (map_zero _))⟩).1
    rw [Complex.norm_real] at this
    exact this.trans (by exact_mod_cast x1)
  have e : submoduleMatrixMatrixDef_2 β * submoduleMatrixMatrixDef_2 β⁻¹ = 1 := by rw [← matrix_eq_lem_2850, mul_nonsing_inv _ (det_mem_lem_28 h'.1), matrix_eq_lem_870]
  have hm : MatrixLinearNs2814 D.L (submoduleMatrixMatrixDef_2 β) := submodule_abs_mem_lem_16 h'.1.2.2
  have coreArithmeticDef_660 : P.1.map (Int.cast : ℤ → ℝ) * P⁻¹.1.map Int.cast = 1 := (map_mul (Int.castRingHom ℝ).mapMatrix _ _).symm.trans (by simp)
  have v : ∀ j, submoduleMatrixMatrixDef_2 β *ᵥ Pi.single j 1 ⬝ᵥ matrixMatrixDef_250 D.L (submoduleMatrixMatrixDef_2 β *ᵥ D.y₀) *ᵥ submoduleMatrixMatrixDef_2 β *ᵥ Pi.single j 1 ≤ (X : ℝ) ^ 13 := fun j => by
    rw [combinatorics_graph_eq_lem_3962 hm e]; simpa using (le_abs_self _).trans (B j j)
  have IsNormLePred22 : ∀ (T : CoreArithmeticNs1920 D.n ℝ) u, u ⬝ᵥ (Tᵀ * D.exp_norm_exists_lem_6 (matrix_linear_eq_lem_120 D β D.y₀) * T) *ᵥ u = T *ᵥ u ⬝ᵥ matrixMatrixDef_250 D.L (submoduleMatrixMatrixDef_2 β *ᵥ D.y₀) *ᵥ T *ᵥ u := fun T u => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_lt_lem_142 h'.2
  have lo : ∀ i, 1 ≤ (X : ℝ) ^ 16 * χ i := fun i => by
    have t : ∀ j, ((P.1ᵀ * matrix_linear_mem_lem_2370 D.L ℤ * Z) i j : ℝ) = q * (P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ submoduleMatrixMatrixDef_2 β *ᵥ Pi.single j 1) := fun j => by
      have : (Int.castRingHom ℝ).mapMatrix (P.1ᵀ * matrix_linear_mem_lem_2370 D.L ℤ * Z) = (q : ℝ) • ((P.1.map Int.cast)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 β) := by
        rw [map_mul, map_mul, ← mul_smul_comm]
        exact congrArg _ (Matrix.ext fun a j => by simpa [submoduleMatrixMatrixDef_2] using congrArg (Rat.cast : ℚ → ℝ) (congrFun₂ IsConvexMeasureExistsPred82 a j))
      rw [← vecMul_transpose (P.1.map _), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_single_one, single_one_dotProduct]
      exact congrFun₂ this i j
    obtain ⟨j, n⟩ : ∃ j, (P.1ᵀ * matrix_linear_mem_lem_2370 D.L ℤ * Z) i j ≠ 0 := by_contra fun z => by
      have : matrixMatrixDef_208 _ (P.1ᵀ * matrix_linear_mem_lem_2370 D.L ℤ * Z) = (submoduleDef_162 P)ᵀ * matrix_linear_mem_lem_2370 D.L ℚ * q • β := by rw [map_mul, map_mul, IsConvexMeasureExistsPred82]; rfl
      replace := congrArg det this
      rw [← RingHom.map_det, det_eq_zero_of_row_eq_zero i (not_exists_not.1 z), map_zero, det_mul, det_mul, det_transpose,
        ← Nat.cast_smul_eq_nsmul ℚ, det_smul] at this
      exact mul_ne_zero (mul_ne_zero ((isUnit_iff_isUnit_det _).1 (P.isUnit.map (matrixMatrixDef_208 _))).ne_zero (det_ne_zero_lem_14 D.mem))
        (mul_ne_zero (by positivity) (det_mem_lem_28 h'.1).ne_zero) this.symm
    have a := combinatorics_graph_le_lem_1756 (connectedComponentIn_subset _ _ artinGaloisDef_632) (P.1.map Int.cast *ᵥ Pi.single i 1) (submoduleMatrixMatrixDef_2 β *ᵥ Pi.single j 1)
    have u : P.1.map Int.cast *ᵥ Pi.single i 1 ⬝ᵥ matrixMatrixDef_250 D.L (submoduleMatrixMatrixDef_2 β *ᵥ D.y₀) *ᵥ P.1.map Int.cast *ᵥ Pi.single i 1 ≤ X * χ i := by
      rw [← IsNormLePred22, mulVec_single_one, single_one_dotProduct]
      exact (le_abs_self _).trans ((inv_mul_le_iff₀ x0).1 (one_div (X : ℝ) ▸ complexAnalyticDef_38 i i))
    have o : (1 : ℝ) ≤ ((P.1ᵀ * matrix_linear_mem_lem_2370 D.L ℤ * Z) i j : ℝ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs _).2 (Int.one_le_abs n)
    have := abelianHeightsDef_260 i
    rw [t, mul_pow] at o
    exact o.trans ((mul_le_mul (pow_le_pow_left₀ q.cast_nonneg (Nat.cast_le.2 (by omega : q ≤ X)) 2) (a.trans (mul_le_mul u (v j)
      ((matrix_linear_eq_lem_5762 (connectedComponentIn_subset _ _ artinGaloisDef_632)).posSemidef.dotProduct_mulVec_nonneg _) (by positivity))) (sq_nonneg _)
        (sq_nonneg _)).trans_eq (by ring))
  have mvpoly_poly_le_lem_86 : AbelianHeightsNs314 X 15 (P⁻¹.1.map Int.cast * submoduleMatrixMatrixDef_2 β) := fun i j => abs_le_of_sq_le_sq (by
    have := complexAnalyticDef_128 ((P⁻¹.1.map Int.cast * submoduleMatrixMatrixDef_2 β) *ᵥ Pi.single j 1)
    rw [IsNormLePred22, mulVec_mulVec _ (P.1.map _), ← mul_assoc, coreArithmeticDef_660, one_mul, one_div, inv_mul_le_iff₀ x0, mulVec_single_one (_ * _)] at this
    have := ((Finset.single_le_sum (fun a _ => mul_nonneg (abelianHeightsDef_260 a).le (sq_nonneg _)) (Finset.mem_univ i)).trans this).trans
      (mul_le_mul_of_nonneg_left (v j) x0.le)
    exact (le_mul_of_one_le_left (sq_nonneg _) (lo i)).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left this
      (by positivity)).trans_eq (by ring)))) (by positivity)
  intro i j
  have := (combinatoricsGraphDef_40 fun i j => (artinGaloisDef_1286 i j).1).mul c mvpoly_poly_le_lem_86 i j
  rw [← mul_assoc, coreArithmeticDef_660, one_mul] at this
  have d : (β i j).den ≤ X := (Nat.le_of_dvd q0 (h'.2 i j)).trans (by omega)
  refine polynomial_rings_le_lem_1476 (combinatorics_graph_eq_of_abs_lem (d.trans (Nat.le_self_pow (by omega) X)) ?_) l
  have := artin_galois_le_lem_818 (k := 1) (u := (β i j).den) (by rw [Nat.abs_cast, pow_one]; exact_mod_cast d) this
  rw [show ((β i j).den : ℝ) * submoduleMatrixMatrixDef_2 β i j = (β i j).num by rw [submoduleMatrixMatrixDef_2, map_apply]; exact_mod_cast Rat.den_mul_eq_num _] at this
  exact_mod_cast this

theorem matrix_log_supp_eq_lem (q0 : 0 < q) (d0 : 0 < d) {B₀} (hA : matrixMatrixDef_208 _ B₀ = d • (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) (S : CoreArithmeticNs1920 D.n ℚ → Prop) (s1 : S 1)
    (s2 : ∀ α, MatrixLinearNs2350 D q α → ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, S (submoduleDef_162 γ * α)) : ∃ 𝒜 : Fin (((3 * (d * q) ^ 2) ^ D.n) ^ D.n + 1) → CoreArithmeticNs1920 D.n ℚ, 𝒜 0 = 1 ∧
      ConvexMeasureCellNs8 (3 * (d * q) ^ 2) 𝒜 ∧ (∀ i, S (𝒜 i)) ∧ ∀ α, MatrixLinearNs2350 D q α → ∃ i, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α = submoduleDef_162 δ * 𝒜 i := by
  have CoreArithmeticNs3418 := Nat.mul_pos d0 q0
  have linear_recurrence_eq_lem_486 : ∀ α, MatrixLinearNs2350 D q α → (d * q) • α ∈ MatrixLinearNs2774 D.n ∧ (d * q) • α⁻¹ ∈ MatrixLinearNs2774 D.n := fun α h => by
    obtain ⟨B, e⟩ := matrix_lt_lem_142 h.2
    refine ⟨by rw [mul_smul]; exact nsmul_mem (matrix_lt_lem_142 h.2) d, B₀ * Bᵀ * matrix_linear_mem_lem_2370 D.L ℤ, ?_⟩
    rw [map_mul, map_mul, hA, show matrixMatrixDef_208 _ Bᵀ = (q • α)ᵀ from congrArg transpose e, show matrixMatrixDef_208 _ (matrix_linear_mem_lem_2370 D.L ℤ) = matrix_linear_mem_lem_2370 D.L ℚ from rfl,
      inv_eq_left_inv (A := α) (B := (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹ * αᵀ * matrix_linear_mem_lem_2370 D.L ℚ) (by
        rw [mul_assoc _ αᵀ, mul_assoc, core_arithmetic_exists_lem_1358 h.1, nonsing_inv_mul _ (det_ne_zero_lem_14 D.mem).isUnit])]
    simp only [transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm q]
  have o : MatrixLinearNs2350 D q 1 := ⟨core_arithmetic_eq_lem_15778, core_arithmetic_dvd_lem_56 q0 (nsmul_mem (one_mem _) _)⟩
  generalize d * q = Q at CoreArithmeticNs3418 linear_recurrence_eq_lem_486
  haveI : NeZero (3 * Q ^ 2) := ⟨by positivity⟩
  choose! B hB using fun α h => (linear_recurrence_eq_lem_486 α h).1
  choose r r1 r2 using fun t : CoreArithmeticNs1920 D.n (ZMod (3 * Q ^ 2)) => show ∃ β, MatrixLinearNs2350 D q β ∧ ∀ α, MatrixLinearNs2350 D q α →
      (B α).map (Int.castRingHom _) = t → (B β).map (Int.castRingHom _) = t from
    (em (∃ α, MatrixLinearNs2350 D q α ∧ (B α).map (Int.castRingHom _) = t)).elim (fun ⟨α, a, b⟩ => ⟨α, a, fun _ _ _ => b⟩)
      fun z => ⟨1, o, fun α a b => absurd ⟨α, a, b⟩ z⟩
  choose! γ g1 g2 using s2
  have e : CoreArithmeticNs1920 D.n (ZMod (3 * Q ^ 2)) ≃ Fin (((3 * Q ^ 2) ^ D.n) ^ D.n) :=
    Fintype.equivFinOfCardEq (α := Fin D.n → Fin D.n → ZMod (3 * Q ^ 2)) (by simp)
  have linear_recurrence_eq_lem_500 : ∀ i, MatrixLinearNs2350 D q ((Fin.cons 1 fun i => submoduleDef_162 (γ (r (e.symm i))) * r (e.symm i) : Fin (_ + 1) → CoreArithmeticNs1920 D.n ℚ) i) :=
    Fin.cases o fun i => combinatorics_graph_eq_lem_3614 q0 (r1 _) (g1 _ (r1 _))
  refine ⟨_, rfl, ⟨by positivity, ⟨Q, dvd_rfl, fun i => ⟨⟨(linear_recurrence_eq_lem_500 i).1, core_arithmetic_dvd_lem_56 CoreArithmeticNs3418 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).1⟩, det_eq_lem_346 (linear_recurrence_eq_lem_500 i).1, core_arithmetic_dvd_lem_56 CoreArithmeticNs3418 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).2⟩⟩,
    fun i γ g => ?_⟩, Fin.cases s1 fun i => g2 _ (r1 _), fun α h => ?_⟩
  · obtain ⟨S, s, c⟩ := val_exists_lem_92 (linear_recurrence_eq_lem_500 i).1 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).1 (linear_recurrence_eq_lem_486 _ (linear_recurrence_eq_lem_500 i)).2 dvd_rfl (core_arithmetic_mem_lem_1012 g)
    obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 (linear_recurrence_eq_lem_500 i).1 (core_arithmetic_mem_lem_410 g)) (det_eq_lem_346 (linear_recurrence_eq_lem_500 i).1)) s c
    exact ⟨δ, mvpoly_poly_eq_lem_1986, by rw [polynomial_rings_eq_lem_4406, nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 (linear_recurrence_eq_lem_500 i).1)]⟩
  · obtain ⟨S, s, c⟩ := core_arithmetic_iff_lem_728.1 (matrix_norm_iff_of_prime_lem.2 (r2 _ α h rfl).symm)
    refine ⟨(e ((B α).map (Int.castRingHom _))).succ, ?_⟩
    rw [Fin.cons_succ, e.symm_apply_apply]
    have b := r1 ((B α).map (Int.castRingHom _))
    generalize r _ = β at b c
    rw [hB α h, hB β b] at c
    have c' : α = β + (3 * Q) • S := matrix_linear_eq_lem_11028 CoreArithmeticNs3418 (by rw [c, smul_add, smul_smul]; congr 2; ring)
    obtain ⟨δ, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := artin_galois_le_lem_2804 (M := 3) (det_eq_lem_328 h.1 (det_eq_lem_346 b.1)) (mul_mem s (linear_recurrence_eq_lem_486 β b).2) (by
      rw [c', add_mul, mul_nonsing_inv _ (det_mem_lem_28 b.1), smul_mul_assoc, mul_smul_comm, smul_smul])
    refine ⟨δ * (γ β)⁻¹, mul_mem mvpoly_poly_eq_lem_1986 (inv_mem (g1 β b)), ?_⟩
    rw [← mul_assoc, show submoduleDef_162 _ * submoduleDef_162 _ = submoduleDef_162 δ from (matrix_eq_lem_940 _ _).symm.trans (by rw [inv_mul_cancel_right]; rfl), polynomial_rings_eq_lem_4406,
      nonsing_inv_mul_cancel_right _ _ (det_mem_lem_28 b.1)]
theorem matrix_linear_eq_lem_8706 : IsPolynomialRingsEqPred1014 := fun F matrixLinearDef_1292 matrix_linear_le_lem_2338 D R b s l q matrixDef_730 q0 => by
  replace l : F R ≤ b := (combinatorics_graph_le_lem_3060 (k := 1) matrixLinearDef_1292 (by omega)).trans l
  have r : 65536 ≤ R := s.1
  have c : ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℚ) = (matrix_linear_mem_lem_2370 D.L ℚ).det := Int.cast_det _
  have n : (matrix_linear_mem_lem_2370 D.L ℤ).det ≠ 0 := fun z => det_ne_zero_lem_14 D.mem (by rw [← c, z, Int.cast_zero])
  have u : R ≤ F R := polynomial_rings_eq_lem_4284 matrixLinearDef_1292 s.1 0
  obtain ⟨𝒜, h⟩ := matrix_log_supp_eq_lem (B₀ := (matrix_linear_mem_lem_2370 D.L ℤ).det.sign • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate) q0 (Int.natAbs_pos.2 n) (by
    rw [map_zsmul, RingHom.map_adjugate, inv_def, Ring.inverse_eq_inv', ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, ← Int.cast_natCast,
      ← Int.sign_mul_self_eq_natAbs, Int.cast_mul, c, mul_inv_cancel_right₀ (det_ne_zero_lem_14 D.mem), Int.cast_smul_eq_zsmul]; rfl) (MatrixLinearNs1734 b)
    (fun i j => polynomial_rings_le_lem_1476 (combinatorics_graph_eq_of_abs_lem (b := 1) (by rw [one_apply]; split_ifs <;> simp) (by rw [one_apply]; split_ifs <;> simp))
      (by omega)) (matrix_linear_le_lem_2338 D R b s l q matrixDef_730 q0)
  refine ⟨_, _, 𝒜, le_trans ?_ ((polynomial_rings_eq_lem_4284 matrixLinearDef_1292 s.1 9).trans l), h⟩
  have d : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ D.n.factorial * (R ^ 4) ^ D.n := by
    have := det_le (A := matrix_linear_mem_lem_2370 D.L ℤ) (abv := .abs) (x := R ^ 4) fun i j => by
      have := matrixLinearDef_962 s.2.1 i j
      simp only [matrix_linear_mem_lem_2370, of_apply, AbsoluteValue.abs_apply, Int.cast_id] at this ⊢
      exact_mod_cast this
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at this
    exact_mod_cast this
  have t : ∀ k, tensorPower (tensorPower^[k] R) = tensorPower^[k + 1] R := fun k => (Function.iterate_succ_apply' _ _ _).symm
  have m : ∀ k {a b}, a ≤ tensorPower^[k] R → b ≤ tensorPower^[k] R → a * b ≤ tensorPower^[k + 1] R := fun k _ _ a b => (tensor_liouville_le_lem_8 a b).trans_eq (t k)
  have p : ∀ k {a b}, a ≤ tensorPower^[k] R → b ≤ R → a ^ b ≤ tensorPower^[k + 1] R := fun k _ _ a b =>
    (artin_galois_le_of_nat_deg_lem (a.trans (Nat.le_add_right _ _)) ((b.trans (polynomial_rings_le_lem_384 k R)).trans (Nat.le_add_right _ _))).trans_eq (t k)
  have a := m 5 (a := 3) (le_trans (by omega) (polynomial_rings_le_lem_384 _ R)) (p 4 (b := 2) (m 3 (d.trans (m 2 ((Nat.factorial_le (s.2.1.1.trans (polynomial_rings_le_lem_384 1 R))).trans
    ((polynomial_rings_le_lem_838 _).trans_eq (t 1))) (p 1 (p 0 le_rfl (by omega)) s.2.1.1))) (matrixDef_730.trans (polynomial_rings_le_lem_384 _ R))) (by omega))
  have a' := p 7 (p 6 a s.2.1.1) s.2.1.1
  replace a := a.trans (polynomial_rings_le_lem_1484 (l := 8) (by omega) R)
  exact (add_le_add a a').trans (le_trans (by nlinarith) ((sqrt_norm_sum_le_lem (tensorPower^[8] R)).trans_eq (t 8)))

end PureShimuraBounds.Z.PolynomialRingsNs1818
