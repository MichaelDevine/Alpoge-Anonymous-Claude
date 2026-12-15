import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.CombinatoricsGraph.BAbsIff140
import Proofs.MatrixLinear.RMatrixSumEq
import Proofs.MatrixLinear.UDen
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura PureShimura.L
open MatrixLinearNs642 (CombinatoricsGraphNs30)
open MatrixLinearNs642.B (contDef_18 submoduleZmodSubmoduleDef matrix_linear_eq_lem_8188 lin_indep_inj_eq_lem_4 matrix_linear_eq_lem_8294 matrix_eq_lem_1214 matrix_eq_lem_2148 matrix_eq_lem_174 matrix_eq_lem_2822)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 artinGaloisDef_132 toR matrixMatrixDef_80 PolynomialRingsNs660 matrix_linear_eq_lem_7998 abs_mem_lem_390)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
open CoreArithmeticNs3740 (euclid_norm_eq_lem_8 matrixDef_582)
variable {D : PolynomialRingsNs280} {g m R : ℕ} (c : CombinatoricsGraphNs30 D.L D.y₀ g m) {y v : IsPolynomialRingsEqPred490 D.n ℝ} {σ : ArtinGaloisNs1088 g}
section
variable (K : Type) [Field K] [CharZero K]
def matrix_linear_eq_zero_of_norm_lem_2 : CoreArithmeticNs1920 D.n K := of fun i j => ((c.ρ i * c.ρ j).trace : ℚ)
def artinGaloisDef_26 : CoreArithmeticNs1920 D.n K := (matrix_linear_mem_lem_2370 D.L K)⁻¹ * matrix_linear_eq_zero_of_norm_lem_2 c K
variable {K}
theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_8 (x x' : IsPolynomialRingsEqPred490 D.n K) : x ⬝ᵥ matrix_linear_eq_zero_of_norm_lem_2 c K *ᵥ x' = (contDef_18 K c x * contDef_18 K c x').trace := by
  rw [MatrixLinearNs642.B.complex_analytic_eq_lem_734, MatrixLinearNs642.B.complex_analytic_eq_lem_734, Finset.sum_mul_sum]
  simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, Finset.mul_sum, matrix_linear_eq_zero_of_norm_lem_2,
    of_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (c.ρ i).map (Rat.cast : ℚ → K) * (c.ρ j).map Rat.cast = (c.ρ i * c.ρ j).map Rat.cast from
    (Matrix.map_mul (f := Rat.castHom K)).symm, show ((c.ρ i * c.ρ j).map (Rat.cast : ℚ → K)).trace = ((c.ρ i * c.ρ j).trace : ℚ) from
    (AddMonoidHom.map_trace (Rat.castHom K) _).symm]
  ring
theorem matrix_eq_lem_2204 : (matrix_linear_eq_zero_of_norm_lem_2 c K)ᵀ = matrix_linear_eq_zero_of_norm_lem_2 c K := Matrix.ext fun i j => congrArg Rat.cast (trace_mul_comm _ _)
theorem matrix_linear_eq_zero_lem_984 (x : IsPolynomialRingsEqPred490 D.n K) : (ad D.L K x)ᵀ * matrix_linear_eq_zero_of_norm_lem_2 c K = -(matrix_linear_eq_zero_of_norm_lem_2 c K * ad D.L K x) := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, coeff_tot_deg_eq_of_mvpoly_poly_lem_8, coeff_tot_deg_eq_of_mvpoly_poly_lem_8, matrix_linear_eq_lem_8188, matrix_linear_eq_lem_8188,
    sub_mul, mul_sub, trace_sub, trace_sub, neg_sub, ← mul_assoc, ← mul_assoc, trace_mul_cycle (contDef_18 K c u) (contDef_18 K c v)]
theorem matrix_linear_eq_lem_9886 : matrix_linear_mem_lem_2370 D.L K * artinGaloisDef_26 c K = matrix_linear_eq_zero_of_norm_lem_2 c K := mul_nonsing_inv_cancel_left _ _ (det_ne_zero_lem_14 D.mem).isUnit
theorem det_eq_lem_194 {A B : CoreArithmeticNs1920 D.n K} (h : matrix_linear_mem_lem_2370 D.L K * A = matrix_linear_mem_lem_2370 D.L K * B) : A = B :=
  ((isUnit_iff_isUnit_det _).2 (det_ne_zero_lem_14 D.mem).isUnit).mul_left_cancel h
theorem matrix_linear_eq_lem_9346 (x : IsPolynomialRingsEqPred490 D.n K) : artinGaloisDef_26 c K * ad D.L K x = ad D.L K x * artinGaloisDef_26 c K := det_eq_lem_194 (by
  linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_9886 (K := K) c * ad D.L K x + matrix_linear_eq_zero_lem_984 c x - matrix_linear_eq_lem_290 (L := D.L) x * artinGaloisDef_26 c K +
    (ad D.L K x)ᵀ * matrix_linear_eq_lem_9886 (K := K) c)
theorem matrix_linear_eq_lem_4350 {e : CoreArithmeticNs1920 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) (x : IsPolynomialRingsEqPred490 D.n K) : ad D.L K (e *ᵥ x) = e * ad D.L K x :=
  mulVec_injective (funext fun z => by
    change _ *ᵥ z = _ *ᵥ z
    rw [matrix_eq_lem_1910, mulVec_mulVec, ← h, ← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 z, mulVec_neg, neg_neg])
theorem matrix_linear_eq_lem_3698 {e : CoreArithmeticNs1920 D.n K} (h : ∀ x, e * ad D.L K x = ad D.L K x * e) : eᵀ * matrix_linear_mem_lem_2370 D.L K = matrix_linear_mem_lem_2370 D.L K * e := mvpoly_poly_coeff_eq_lem_76 fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, ← mulVec_mulVec, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4350 h, matrix_linear_eq_lem_4350 h, h, mul_assoc]
end
theorem matrix_eq_lem_152 : submoduleMatrixMatrixDef_2 (artinGaloisDef_26 c ℚ) = artinGaloisDef_26 c ℝ := det_eq_lem_194 (by
  rw [matrix_linear_eq_lem_9886, show matrix_linear_mem_lem_2370 D.L ℝ = submoduleMatrixMatrixDef_2 (matrix_linear_mem_lem_2370 D.L ℚ) from Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, ← matrix_eq_lem_2850, matrix_linear_eq_lem_9886]; rfl)
theorem matrix_linear_eq_lem_1064 (y : IsPolynomialRingsEqPred490 D.n ℝ) : (artinGaloisDef_26 c ℝ)ᵀ * matrixMatrixDef_250 D.L y = matrixMatrixDef_250 D.L y * artinGaloisDef_26 c ℝ := by
  rw [matrixMatrixDef_250, matrixDef_210]
  linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -matrix_linear_eq_lem_3698 (matrix_linear_eq_lem_9346 (K := ℝ) c) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) -
    (2 : ℝ) • (matrix_linear_mem_lem_2370 D.L ℝ * (matrix_linear_eq_lem_9346 c y * ad D.L ℝ y + ad D.L ℝ y * matrix_linear_eq_lem_9346 c y))
theorem matrix_le_lem_46 (h : y ∈ D.X) (v : IsPolynomialRingsEqPred490 D.n ℝ) : v ⬝ᵥ (matrixMatrixDef_250 D.L y * artinGaloisDef_26 c ℝ) *ᵥ v = -(contDef_18 ℝ c (matrixDef_210 D.L y *ᵥ v) * contDef_18 ℝ c v).trace := by
  rw [matrixMatrixDef_250, ← matrix_linear_eq_lem_3284 (matrix_linear_mem_lem_2604 h), neg_mul, mul_assoc, matrix_linear_eq_lem_9886, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dotProduct_mulVec v,
    vecMul_transpose, coeff_tot_deg_eq_of_mvpoly_poly_lem_8]
open scoped MatrixOrder in
theorem matrix_linear_exists_lem_1406 {ι : Type} [Fintype ι] [DecidableEq ι] {P N : Matrix ι ι ℝ} (p : P.PosSemidef) (n : N.PosSemidef) : 0 ≤ (N * P).trace := by
  obtain ⟨A, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 n.nonneg
  rw [mul_assoc, trace_mul_comm]
  exact (p.mul_mul_conjTranspose_same A).trace_nonneg
theorem matrix_eq_lem_1048 (v : IsPolynomialRingsEqPred490 D.n ℝ) : PolynomialRingsNs660 (contDef_18 ℝ c v) := by simpa using MatrixLinearNs642.U.coreArithmeticDef_62 (c := c) abs_mem_lem_390 v 0
theorem matrix_linear_eq_lem_6432 (h : y ∈ D.X) (o : c.ArtinGaloisNs2824 σ y) : (matrixMatrixDef_250 D.L y * artinGaloisDef_26 c ℝ).PosSemidef := by
  refine .of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, show (matrixMatrixDef_250 D.L y)ᵀ = _ from (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 h)).1, matrix_linear_eq_lem_1064]
  have p := ((matrix_linear_eq_lem_7998 g).1 σ o.1.1).2.2.1
  have := matrix_linear_exists_lem_1406 p.inv.transpose.posSemidef (p.posSemidef.conjTranspose_mul_mul_same (contDef_18 ℝ c v))
  rw [mul_assoc _ _ (contDef_18 ℝ c v), mul_assoc, conjTranspose_eq_transpose_of_trivial, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eventually_lem_2 matrix_linear_eq_lem_7998 o.1.1 (matrix_eq_lem_1048 c v),
    MatrixLinearNs642.U.mvpolyPolyDef_720 matrix_linear_eq_lem_7998 o, neg_mul, trace_neg] at this
  rwa [star_trivial, matrix_le_lem_46 c h]
theorem matrix_card_le_lem_4 (b : ContainsSpecialLinear R) (h : g ≤ R) : Fintype.card (artinGaloisDef_1040 g) ≤ E 1 R := CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (by
  simpa using (Le.add (.coreArithmeticDef_56 h) (.coreArithmeticDef_56 h) : Le 99 R _))
theorem MatrixLinearNs206.mvpoly_poly_eq_lem_4 {ι : Type} [Fintype ι] {j : ℕ} {A : Matrix ι ι ℚ} (b : ContainsSpecialLinear R) (l : Fintype.card ι ≤ R) (h : MatrixLinearNs206 j R A) :
    CombinatoricsGraphNs332 (j + 3) R A.trace := CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 b (.coreArithmeticDef_56 l) fun i => h i i
variable {c}
theorem matrix_linear_eq_lem_2156 (lin : SumStruct4) (n : MatrixLinearExpansionNs D R) (s : IsCoreArithmeticLePred402 c R) : MatrixLinearNs206 11 (E 2 R) (artinGaloisDef_26 c ℚ) := by
  obtain ⟨b, ⟨n1, polynomial_rings_not_lem_24⟩, -⟩ := n
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  have k : ∀ i, MatrixLinearNs206 0 R ((D.L.c i).map (Int.cast : ℤ → ℚ)) := fun i x y => .coreArithmeticDef_56 (finrank_le_of_norm_lem_4 (polynomial_rings_not_lem_24 i x y) (lt_of_lt_of_le (by norm_num) b)) le_rfl
  obtain ⟨G, g1, g2⟩ := lin _ _ (E 1 R) (matrix_linear_mem_lem_2370 D.L ℚ) (b.E 1) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 l) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 l) fun i j => by
    convert CombinatoricsGraphNs332.matrix_linear_eq_lem_192 (k := 0) b (((k i).mul b l (k j)).mvpoly_poly_eq_lem_4 b l) using 1
    simp [matrix_linear_mem_lem_2370, trace, mul_apply]
  have u := (det_ne_zero_lem_14 (R := ℚ) D.mem).isUnit
  rw [CoreArithmeticNs1418.abs_le_lem_1444] at g2
  rw [artinGaloisDef_26, inv_eq_left_inv (B := G) (det_eq_lem_194 (by rw [← mul_assoc, g1, mul_one]))]
  have r : ∀ i, MatrixLinearNs206 0 (E 2 R) (c.ρ i) := fun i x y => .coreArithmeticDef_56 (s.2.2.1 i x y) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)
  exact MatrixLinearNs206.mul (b.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 l) (fun i j => .coreArithmeticDef_56 (g2 i j) le_rfl) fun i j =>
    ((r i).mul (b.E 2) (CoreArithmeticNs1418.up (matrix_card_le_lem_4 b s.1)) (r j)).mvpoly_poly_eq_lem_4 (b.E 2) (CoreArithmeticNs1418.up (matrix_card_le_lem_4 b s.1))
theorem card_prod_eq_lem_8 (b : ContainsSpecialLinear R) (h : g ≤ R) {A : AbelianHeightsNs14 g ℚ} (a : ∀ i j, AbelianHeightsNs252 R (A i j)) : CoreArithmeticNs3740.AbelianHeightsNs490 (E 2 R) A :=
  ⟨∏ p : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, (Finset.prod_le_pow_card _ _ R fun p _ => (a _ _).2).trans
    (CoreArithmeticNs1418.matrix_linear_eq_lem_192 b (by
      rw [Finset.card_univ, Fintype.card_prod]
      exact Le.pow (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)) (.mul (.coreArithmeticDef_56 (matrix_card_le_lem_4 b h)) (.coreArithmeticDef_56 (matrix_card_le_lem_4 b h))))),
    fun i j => Finset.dvd_prod_of_mem (fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩

theorem convex_eq_lem_2 : IsMatrixLinearEqPred720 := fun lin D g m c R n s q τ q0 bal mvpoly_poly_le_of_submodule_lem => by
  have b := n.1
  have polynomial_rings_eq_lem_4406 := b.E 2
  have sqrtNormIntegralDef := CoreArithmeticNs1418.up (k := 2) (matrix_card_le_lem_4 b s.1)
  choose d d0 d1 d2 using fun k => card_prod_eq_lem_8 b s.1 (s.2.2.2 k)
  choose Z IsConvexMeasureExistsPred82 using fun k => CoreArithmeticNs3740.T.clear (d2 k)
  have card_iff_lem_18 : ∀ k, matrixMatrixDef_80 (Z k) = submoduleZmodSubmoduleDef ℝ c (Pi.single k (d k)) := fun k => by
    rw [← MatrixLinearNs2372.MatrixLinearNs1854.T.core_arithmetic_eq_lem_9436, show MatrixLinearNs2372.combinatoricsGraphDef_32 (Z k) = _ from IsConvexMeasureExistsPred82 k, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_zero_lem_526, submoduleZmodSubmoduleDef, Fintype.linearCombination_apply_single, Rat.cast_natCast]
    rfl
  refine ⟨_, le_rfl, ⟨⟨by simp, rfl, fun x => by simp, fun y hy => by rwa [show Matrix.map _ _ = _ from matrix_eq_lem_870, one_mulVec]⟩, mul_one _,
    ⟨1, one_pos, le_trans (by norm_num) (b.E 3), fun i j => by rw [one_apply]; split_ifs <;> simp⟩,
    fun k => (card_prod_eq_lem_8 b s.1 (s.2.2.1 k)).imp fun _ h => ⟨h.1, CoreArithmeticNs1418.up h.2.1, h.2.2⟩, by exact_mod_cast q0⟩,
    fun x x' _ _ => ⟨matrix_eq_lem_1048 c x, (matrix_linear_eq_lem_8188 c x x').symm⟩, ⟨submoduleZmodSubmoduleDef ℝ c c.t, Set.range Z, ?_, ?_, fun y hy => ⟨(mvpoly_poly_le_of_submodule_lem y hy.1).1.1, (mvpoly_poly_le_of_submodule_lem y hy.1).2⟩⟩,
    fun y hy v _ => ⟨fun p => by rw [CoreArithmeticNs3740.R.matrix_det_eq_lem_348 hy.1 p, Rat.cast_natCast]; exact bal y hy.1 v p, fun e => ?_⟩⟩
  · rw [← Finset.univ_sum_single c.t, map_sum]
    refine sum_mem fun k _ => Set.mem_of_eq_of_mem ?_ (Submodule.smul_mem _ (c.t k / d k) (Submodule.subset_span ⟨_, ⟨k, rfl⟩, card_iff_lem_18 k⟩))
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (d0 k).ne')]
  · rintro _ ⟨k, rfl⟩
    refine ⟨?_, CoreArithmeticNs3740.R.matrix_iff_lem_168.1 (by simpa [card_iff_lem_18] using MatrixLinearNs642.U.coreArithmeticDef_62 (c := c) abs_mem_lem_390 0 _), ?_, fun x _ => by rw [card_iff_lem_18]; exact matrix_eq_lem_1214 c _ x⟩
    · have a : MatrixLinearNs206 1 (E 2 R) (MatrixLinearNs2372.combinatoricsGraphDef_32 (Z k)) := (show MatrixLinearNs2372.combinatoricsGraphDef_32 (Z k) = _ from IsConvexMeasureExistsPred82 k) ▸ MatrixLinearNs206.smul (.coreArithmeticDef_56 (B := d k) ⟨by simp, d0 k⟩ (d1 k))
        fun i j => .coreArithmeticDef_56 (s.2.2.2 k i j) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)
      have j : MatrixLinearNs206 1 (E 2 R) (J (Fin g) ℚ) := by
        rintro (i | i) (j | j)
        exacts [CombinatoricsGraphNs332.computable_eq_lem_50 False .mvpoly_poly_eq_lem, (MatrixLinearNs206.mvpoly_poly_eq_lem i j).mvpoly_poly_eq_lem_14, MatrixLinearNs206.mvpoly_poly_eq_lem i j, CombinatoricsGraphNs332.computable_eq_lem_50 False .mvpoly_poly_eq_lem]
      have := (neg_le_abs _).trans (abs_exists_lem_40 (CombinatoricsGraphNs332.matrix_linear_eq_lem_192 b ((((j.mul polynomial_rings_eq_lem_4406 sqrtNormIntegralDef fun x y => a y x).mul polynomial_rings_eq_lem_4406 sqrtNormIntegralDef j.mono).mul polynomial_rings_eq_lem_4406 sqrtNormIntegralDef a.mono).mvpoly_poly_eq_lem_4 polynomial_rings_eq_lem_4406 sqrtNormIntegralDef)))
      rw [← Int.cast_le (R := ℚ), matrixDef_582, Int.cast_neg, ← MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_linear_eq_lem_4956, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_772,
        MatrixLinearNs2372.MatrixLinearNs1854.T.abs_lt_lem_476, Int.cast_natCast]
      exact this
    · rintro _ ⟨k', rfl⟩
      exact CoreArithmeticNs3740.R.matrix_eq_lem_2382 (by rw [MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440, MatrixLinearNs2372.MatrixLinearNs1854.T.matrix_eq_lem_2440, card_iff_lem_18, card_iff_lem_18]; exact matrix_eq_lem_2148 c _ _)
  · have p := matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy.1)
    have := CoreArithmeticNs3740.R.matrix_sum_eq_zero_lem p (matrix_linear_eq_lem_6432 c hy.1 (mvpoly_poly_le_of_submodule_lem y hy.1)) v
    rw [matrix_le_lem_46 c hy.1, matrixDef_210, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, e, mulVec_zero, smul_zero, add_zero, ← sq,
      nonsing_inv_mul_cancel_left _ _ p.det_pos.ne'.isUnit, ← matrix_eq_lem_152,
      show (submoduleMatrixMatrixDef_2 (artinGaloisDef_26 c ℚ)).trace = ((artinGaloisDef_26 c ℚ).trace : ℚ) from (AddMonoidHom.map_trace (Rat.castHom ℝ) _).symm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_abs_self _).trans (abs_exists_lem_40 (CombinatoricsGraphNs332.matrix_linear_eq_lem_192 b
      ((matrix_linear_eq_lem_2156 lin n s).mvpoly_poly_eq_lem_4 polynomial_rings_eq_lem_4406 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 (by simpa using n.2.1.1)))))) (CoreArithmeticNs3740.R.core_arithmetic_le_lem_3396 hy.1 v))

end PureShimuraBounds.B
