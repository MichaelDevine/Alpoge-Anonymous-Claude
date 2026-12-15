import Proofs.MatrixLinear.RMatrixEq2382
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.RAbsLeSubmodule
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.R
open Matrix Complex PureShimura.L
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 absDef_314 artinGaloisDef_132 matrixDef_792 matrixDef_106 toR combinatoricsGraphDef_32 matrixMatrixDef_80 PolynomialRingsNs660 IsPolynomialRingsExistsPred102 matrix_linear_eq_lem_7998 abelian_heights_eq_lem_1568)
open MatrixLinearNs2372.CoreArithmeticNs4000 (matrixMatrixDef_14)
open W (CombinatoricsGraphNs186 CoreArithmeticNs86 SchemesCurvesNs450 artin_galois_iff_lem_86 coreArithmeticDef_224 MatrixLinearReductionNs IsPolynomialRingsNeZeroPred IsMatrixMatrixExistsPred24)
open CombinatoricsGraphNs1064 (matrixMatrixDef_4 tensorKronecker IsAbsPropPred2)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 matrix_mem_lem_2 core_arithmetic_eq_lem_9436 up)
open W (IsMultiplicativeSpectrumPoint)
open PureShimura.CoreArithmeticNs3740.T (witt_subspace_eq_of_mvpoly_poly_lem clear)
variable {D : PolynomialRingsNs280} {g B : ℕ} {q : ℚ} {l : CoreArithmeticNs1920 D.n ℚ} {r : Fin D.n → AbelianHeightsNs14 g ℚ} {τ : IsPolynomialRingsEqPred490 D.n ℝ → ArtinGaloisNs1088 g} {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {T : ℝ}
  {m : ℕ} {V : CoreArithmeticNs1920 D.n ℤ} {R : Fin D.n → AbelianHeightsNs14 g ℤ}
theorem matrix_linear_le_lem_642 (nu : MatrixLinearNs1174) (mvpolyPolyDef_976 : MatrixLinearNs180) (n : ℕ) : PureShimuraBounds.CoreArithmeticNs3752.WittSubspaceNs304 (PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 n) (PureShimuraBounds.CoreArithmeticNs3752.convex_measure_le_lem_54 9) PureShimuraBounds.CoreArithmeticNs3752.CoreArithmeticNs3798 fun (c : ℕ) => ∀ (D : PolynomialRingsNs280) g l r τ B q m V R y (Z : ℕ) (T : ℝ) (P : matrixLinearDef_768 D.n), D.n ≤ n →
    ConvexMeasureNs1758 (g := g) D l r τ B q → MatrixLinearNs2588 l r m V R → y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) → IsMultiplicativeSpectrumPoint D Z y → 2 ≤ T → D.n ≤ T → m ≤ T → Z ≤ T →
    (∀ i, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (P.1ᵀ i)) ≤ T) → ∃ U, WittSubspaceNs24 D l y (T ^ c) U := by
  obtain ⟨c₀, mvpolyPolyDef_976⟩ := PureShimuraBounds.CoreArithmeticNs3752.val_le_lem_282 mvpolyPolyDef_976 n
  obtain ⟨c₁, -, nu⟩ := nu n
  refine ⟨1 + (6 * c₀ + (1 + (6 * c₀ + 3))), fun D g l r τ B q m V R y Z T P n1 h z hy ⟨_, s, N, WittSubspaceWeightNs10, U, u1, core_arithmetic_eq_lem_20322, MatrixLinearNs996, wittMvpolyPolyDef_84⟩ t t1 t2 matrix_linear_le_lem_2088 hP => ?_⟩
  obtain ⟨c, c1, mvpolyPolyDef_976⟩ := mvpolyPolyDef_976 D.n n1
  have cs := fun v w => ((nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2 v w).2
  have matrixLinearDef_184 := core_arithmetic_prop_lem_3956 u1 core_arithmetic_eq_lem_20322 s
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => wittMvpolyPolyDef_84 (P.1ᵀ i)
  replace mvpoly_poly_eq_lem_1986 : ∀ i, card_iff_lem_18 (b i) ∈ matrixLinearDef_666 U := fun i => submodule_iff_lem_144 (mvpoly_poly_eq_lem_1986 i)
  have polynomial_rings_eq_lem_3516 : ∀ i, ∀ x ∈ matrixLinearDef_666 U, ((N : ℝ) • card_iff_lem_18 (P.1ᵀ i) - card_iff_lem_18 (b i)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ x = 0 := fun i x m => LinearMap.mem_ker
    (f := dotProductBilin ℝ ℝ ((N : ℝ) • card_iff_lem_18 (P.1ᵀ i) - card_iff_lem_18 (b i)) ∘ₗ (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin).1 (submodule_iff_lem_198.2 (fun x m => by
      have := congrArg (Rat.cast : ℚ → ℝ) (polynomial_rings_eq_lem_4406 i x m)
      change ((N : ℝ) • card_iff_lem_18 (P.1ᵀ i) - card_iff_lem_18 (b i)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 x = 0
      simpa [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, dotProduct, mulVec, matrix_linear_mem_lem_2370] using this) m)
  have N2 : (N : ℝ) ≤ T := (Nat.cast_le.2 WittSubspaceWeightNs10).trans matrix_linear_le_lem_2088
  have polynomial_rings_exists_lem_690 : ∀ i, euclid_norm_eq_lem_8 D y (card_iff_lem_18 (b i)) ≤ T ^ 3 := fun i => by
    have e := polynomial_rings_eq_lem_3516 i _ (mvpoly_poly_eq_lem_1986 i)
    have := cs (card_iff_lem_18 (P.1ᵀ i)) (card_iff_lem_18 (b i))
    rw [sub_dotProduct, smul_dotProduct, ← neg_eq_iff_eq_neg.2 (matrix_linear_iff_lem_772 (matrixLinearDef_184 y u1.2.2 _ (mvpoly_poly_eq_lem_1986 i))), smul_eq_mul] at e
    refine (core_arithmetic_le_lem_3396 hy.1 (card_iff_lem_18 (b i))).eq_or_lt.elim (fun o => o ▸ by positivity) fun o => le_of_mul_le_mul_right ?_ o
    calc _ = N ^ 2 * (card_iff_lem_18 (P.1ᵀ i) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 (b i)) ^ 2 := by
          linear_combination (euclid_norm_eq_lem_8 D y (card_iff_lem_18 (b i)) - N * (card_iff_lem_18 (P.1ᵀ i) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ card_iff_lem_18 (b i))) * e
      _ ≤ T ^ 2 * (T * euclid_norm_eq_lem_8 D y (card_iff_lem_18 (b i))) := by
          gcongr
          exact this.trans (mul_le_mul_of_nonneg_right (hP i) o.le)
      _ = _ := by ring
  obtain ⟨ρ, e0⟩ : ∃ ρ : Fin D.n → IsPolynomialRingsEqPred490 D.n ℤ, ∀ j i, (ρ j i : ℝ) = m * card_iff_lem_18 (P.1ᵀ j) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (artin_galois_iff_lem_86 l *ᵥ card_iff_lem_18 (b i) - card_iff_lem_18 (b i)) :=
    ⟨fun j i => P.1ᵀ j ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ V *ᵥ b i - 2 * m * P.1ᵀ j ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ b i, fun j i => by
      rw [Int.cast_sub, Int.cast_mul, ← matrix_linear_eq_lem_9642, ← matrix_linear_eq_lem_9642, submodule_abs_exists_lem_46, show V.map _ = _ from z.hV]
      simp only [smul_mulVec, add_mulVec, one_mulVec, mulVec_smul, mulVec_add, mulVec_sub, dotProduct_smul, dotProduct_add,
        dotProduct_sub, smul_eq_mul]
      push_cast
      ring⟩
  have w : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, (∀ s ∈ Set.range ρ, card_iff_lem_18 s ⬝ᵥ x = 0) ↔ artin_galois_iff_lem_86 l *ᵥ ∑ i, x i • card_iff_lem_18 (b i) = ∑ i, x i • card_iff_lem_18 (b i) := fun x => by
    have : ∀ j, card_iff_lem_18 (ρ j) ⬝ᵥ x = m * card_iff_lem_18 (P.1ᵀ j) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ (artin_galois_iff_lem_86 l *ᵥ ∑ i, x i • card_iff_lem_18 (b i) - ∑ i, x i • card_iff_lem_18 (b i)) := fun j => by
      rw [mulVec_sum, ← Finset.sum_sub_distrib, mulVec_sum, dotProduct_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [mulVec_smul, ← smul_sub, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_left_comm, ← e0, mul_comm, card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast]
    simp only [Set.forall_mem_range, this, mul_eq_zero_iff_left (Nat.cast_ne_zero (R := ℝ).2 z.m0.ne')]
    refine ⟨fun k => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (det_ne_zero_lem_14 D.mem) (dotProduct_eq_zero _ fun v => ?_)),
      fun k j => by rw [k, sub_self, mulVec_zero, dotProduct_zero]⟩
    obtain ⟨c, rfl⟩ := sum_eq_lem_1468 P v
    rw [dotProduct_comm, sum_dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [smul_dotProduct, k, smul_zero]
  obtain ⟨v, v1, v2, -⟩ := mvpolyPolyDef_976 ⌊T ^ 4⌋₊ (Set.range ρ) (by
    rintro _ ⟨j, rfl⟩ i
    have k : ∀ u, euclid_norm_eq_lem_8 D y u ≤ T ^ 3 → |card_iff_lem_18 (P.1ᵀ j) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ u| ≤ T ^ 2 := fun u h =>
      abs_le_lem_1710 t ((cs _ _).trans (matrix_linear_le_lem_98 (i := 1) (j := 3) t ((hP j).trans_eq (pow_one T).symm) h (core_arithmetic_le_lem_3396 hy.1 u)))
    rw [Int.natCast_floor_eq_floor (by positivity), Int.le_floor, Int.cast_abs, e0, abs_mul, Nat.abs_cast, mulVec_sub, dotProduct_sub]
    exact matrix_linear_le_lem_98 t (t2.trans_eq (pow_one T).symm) ((abs_sub _ _).trans ((add_le_add (k _ ((matrix_linear_eq_lem_1056 h hy _).trans_le (polynomial_rings_exists_lem_690 i))) (k _ (polynomial_rings_exists_lem_690 i))).trans
      (core_arithmetic_eq_lem_192 t 2))) (abs_nonneg _))
  have v3 : ∀ j i, |(v j i : ℝ)| ≤ T ^ (6 * c₀) := fun j i => le_trans (by exact_mod_cast (v1 j).1 i)
    ((up t (Nat.cast_nonneg _) (Nat.floor_le (by positivity)) c).trans (computable_le_lem_16 t (by omega)))
  have matrix_linear_le_lem_1238 : ∀ j, card_iff_lem_18 (∑ i, v j i • b i) ∈ matrixLinearDef_666 U := fun j => Set.mem_of_eq_of_mem (sum_eq_zero_lem_282 (v j) b)
    (sum_mem fun i _ => Submodule.smul_mem _ _ (mvpoly_poly_eq_lem_1986 i))
  have primeSpectrumIdealPrimeDef_4 : ∀ j, card_iff_lem_18 (∑ i, v j i • b i) = ∑ i, card_iff_lem_18 (v j) i • card_iff_lem_18 (b i) := fun j => (sum_eq_zero_lem_282 _ _).trans (by simp only [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, Rat.cast_intCast])
  refine ⟨Set.range fun j => ∑ i, v j i • b i, ?_, ?_⟩
  · obtain ⟨c, hc⟩ := sum_eq_lem_1468 P y
    have m1 := sub_mem (Submodule.smul_mem _ (N : ℝ) u1.2.2) (sum_mem (t := Finset.univ) fun i _ => Submodule.smul_mem _ (c i) (mvpoly_poly_eq_lem_1986 i))
    have e : (N : ℝ) • y = ∑ i, c i • card_iff_lem_18 (b i) := sub_eq_zero.1 (matrix_linear_eq_zero_lem_1414 hy.1 (by
      rw [matrix_linear_iff_lem_772 (matrixLinearDef_184 y u1.2.2 _ m1), neg_eq_zero]
      nth_rw 1 [hc]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, sum_dotProduct]
      exact Finset.sum_eq_zero fun i _ => by rw [smul_comm, ← smul_sub, smul_dotProduct, polynomial_rings_eq_lem_3516 i _ m1, smul_zero]))
    refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℝ).2 MatrixLinearNs996.ne')).1 (Set.mem_of_eq_of_mem e (Submodule.mem_comap
      (f := Fintype.linearCombination ℝ fun i => card_iff_lem_18 (b i)).1 (Submodule.span_le.2 ?_ (v2 c ((w c).2 (by rw [← e, mulVec_smul, hy.2]))))))
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨j, rfl⟩, primeSpectrumIdealPrimeDef_4 j⟩
  rintro _ ⟨j, rfl⟩
  refine ⟨(primeSpectrumIdealPrimeDef_4 j).symm ▸ (w _).1 fun s hs => ?_, matrixLinearDef_184 y u1.2.2 _ (matrix_linear_le_lem_1238 j), ?_, Set.forall_mem_range.2 fun i => matrixLinearDef_184 _ (matrix_linear_le_lem_1238 j) _ (matrix_linear_le_lem_1238 i)⟩
  · simpa [card_iff_lem_18, matrix_linear_prop_of_prime_lem_26, submoduleDef_248, dotProduct] using congrArg (Int.cast : ℤ → ℝ) ((v1 j).2 s hs)
  have artin_galois_le_lem_2234 : ∀ (f : Fin D.n → ℝ) k, (∀ i, |f i| ≤ T ^ k) → |∑ i, v j i * f i| ≤ T ^ (1 + (6 * c₀ + k)) := fun f k h =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => (abs_mul _ _).trans_le
      (matrix_linear_le_lem_98 t (v3 j i) (h i) (abs_nonneg _))).trans (by
        rw [nsmul_eq_mul, Finset.card_fin]; exact matrix_linear_le_lem_98 t (t1.trans_eq (pow_one T).symm) le_rfl (by positivity)))
  rw [matrix_linear_iff_lem_772 (matrixLinearDef_184 y u1.2.2 _ (matrix_linear_le_lem_1238 j)), sum_eq_zero_lem_282]
  simp only [mulVec_sum, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  simp only [dotProduct_sum, mulVec_smul, dotProduct_smul, smul_eq_mul]
  exact (neg_le_abs _).trans (artin_galois_le_lem_2234 _ _ fun i => artin_galois_le_lem_2234 _ _ fun i' => abs_le_lem_1710 t ((cs _ _).trans (matrix_linear_le_lem_98 t (polynomial_rings_exists_lem_690 i) (polynomial_rings_exists_lem_690 i') (core_arithmetic_le_lem_3396 hy.1 _))))
theorem matrix_linear_eq_lem_6124 (k : ArtinGaloisStruct496) : IsMatrixLinearEqPred1356 := fun matrix_linear_exists_lem_470 nu core_arithmetic_eq_lem_10620 mvpolyPolyDef_976 n g q => by
  obtain ⟨c, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 matrix_linear_exists_lem_470 core_arithmetic_eq_lem_10620 n g q
  obtain ⟨c', tr⟩ := matrix_linear_le_lem_642 nu mvpolyPolyDef_976 n
  refine ⟨c * (1 + (2 + c')), fun D l r τ B n1 s1 linear_recurrence_eq_lem_486 h => ⟨artin_galois_prop_lem_1672 h k, inj h, fun y hy => ⟨fun x hx => ?_, fun Z IsConvexMeasureExistsPred82 => ?_⟩⟩⟩
  · have e := matrix_iff_lem_44 ((Matrix.mul_assoc _ _ _).trans (complex_analytic_eq_zero_lem_2 h hx hy))
    refine ⟨_, left_ne_zero_of_mul (b := (matrixDef_792 (τ y) * ((1 - IsMatrixDetNeZeroPred8 r (D.co y x)) * fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) :) :).det) ?_, e⟩
    rw [← det_mul, ← Matrix.mul_assoc, ← e, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _),
      mul_eq_one_comm.1 (low h hy (mvpoly_poly_exists_lem_2 h hx hy).1 (mvpoly_poly_exists_lem_2 h hx hy).2).2, Matrix.one_mul, matrixDef_792, fromCols_mul_fromRows]
    simp
  obtain ⟨m, V, R, z, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 D l r τ B n1 s1 linear_recurrence_eq_lem_486 h
  obtain ⟨⟨t, t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 Z
  obtain ⟨P, δ, matrix_linear_exists_lem_476⟩ := matrix_linear_exists_lem_476 y hy IsConvexMeasureExistsPred82
  refine ⟨⟨δ, fun i j => (matrix_linear_exists_lem_476.matrix_eq_zero_lem_168 i j).trans ((le_self_pow₀ (one_le_two.trans t) (by omega)).trans_eq (pow_mul _ _ _).symm)⟩, fun s => ?_⟩
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 matrix_linear_le_lem_2088 matrix_linear_exists_lem_476.hP
  obtain ⟨U', u1, core_arithmetic_eq_lem_20322⟩ := submodule_le_lem_72 h z hy u t t2 matrix_linear_lt_lem_352
  exact ⟨U', u1, fun A a => ⟨matrix_iff_lem_168.1 (core_arithmetic_eq_lem_20322 A a).1, by exact_mod_cast (core_arithmetic_eq_lem_20322 A a).2.2.1.trans_eq (pow_mul _ _ _).symm, (core_arithmetic_eq_lem_20322 A a).2.2.2⟩⟩
end PureShimura.CoreArithmeticNs3740.R
