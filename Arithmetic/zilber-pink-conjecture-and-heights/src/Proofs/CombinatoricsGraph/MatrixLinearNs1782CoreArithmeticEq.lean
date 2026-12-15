import Proofs.MatrixLinear.MatrixLinearNs1782ArtinGalois132

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
open Matrix Polynomial CoreArithmeticNs170 CoreArithmeticNs3740.A
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 CoreArithmeticNs4008 Pair)
theorem core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30 := fun _ m => ⟨0, fun D ρ ψ a z y t e X q _ R absMeasurableDef => by
  obtain ⟨p, a0, core_arithmetic_eq_lem_16174⟩ := R.pair
  have hy := R.cut.2.1
  let φ := (artinGaloisDef_132.restrictScalars ℚ).comp (matrixDef_730 (m := m))
  obtain ⟨s, P, sc, ⟨l₁, h₁⟩, s1, hs⟩ := norm_le_lem_1096 (α := artinGaloisDef_132 (artin_galois_iff_lem_86 a)) p.cm.2.2.2.1 (minpoly.monic (Algebra.IsIntegral.isIntegral a))
    ((aeval_algHom_apply φ a _).trans (by rw [minpoly.aeval, map_zero]))
  have α0 : artinGaloisDef_132 (artin_galois_iff_lem_86 a) ≠ 0 := fun h => a0 (matrix_inj_eq_lem_40 (matrix_inj_eq_lem_34 (h.trans (map_zero φ).symm)))
  have hs' : ∀ l ∈ s, MatrixLinearNs342 (artinGaloisDef_132 (artin_galois_iff_lem_86 a)) l (P l) ∧ starRingEnd ℂ l ∈ s ∧ l.im ≠ 0 := fun l h => ⟨(hs l h).1, (hs l h).2.1, fun i0 => α0 (by
    have c0 : l.re ≠ 0 := fun abelianHeightsDef_526 => α0 ((hs l h).2.2.1 (Complex.ext abelianHeightsDef_526 i0))
    have : P l = 0 := Matrix.ext fun i j => Complex.ext
      (congrFun (matrix_linear_eq_zero_lem_1262 p core_arithmetic_eq_lem_16174 c0 (v := fun i => (P l i j).re) (funext fun i => by
        simpa [artinGaloisDef_132, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.re (congrFun₂ (hs l h).1.1 i j))) i)
      (congrFun (matrix_linear_eq_zero_lem_1262 p core_arithmetic_eq_lem_16174 c0 (v := fun i => (P l i j).im) (funext fun i => by
        simpa [artinGaloisDef_132, Matrix.mul_apply, mulVec, dotProduct, i0] using congrArg Complex.im (congrFun₂ (hs l h).1.1 i j))) i)
    rw [← mul_one (artinGaloisDef_132 _), ← s1, Finset.sum_eq_zero fun l' h' => ?_, mul_zero]
    obtain ⟨σ, rfl⟩ := (hs l h).2.2.2 l' h'
    rw [← ((hs l h).1.map σ (matrix_eq_lem_1054 σ a)).eq (hs _ h').1, this, Matrix.map_zero _ (map_zero σ)])⟩
  by_cases d : ∀ l ∈ s, (artinGaloisDef_132 (matrixDef_326 ρ z y) * (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e 0)))).trace = (artinGaloisDef_132 (matrixDef_326 ρ z y) * (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e 1)))).trace
  · obtain ⟨u, hu, -⟩ := mk s1 hs' (ε := fun _ => Complex.I) fun _ _ => Complex.I_mul_I
    refine ⟨fun _ => u, fun _ => hu, fun h e' x H _ => .inl ⟨rfl, fun b k => ?_⟩⟩
    obtain ⟨Q, rfl⟩ := (Algebra.adjoin_singleton_eq_range_aeval ℚ a).le k
    have c : ∀ i, ((artin_galois_iff_lem_86 (aeval a Q) * artin_galois_iff_lem_86 (e' i) * matrixDef_326 ρ z x).trace : ℂ) =
        ∑ l ∈ s, (Q.map (algebraMap ℚ ℂ)).eval l * (artinGaloisDef_132 (matrixDef_326 ρ z y) * (P l * artinGaloisDef_132 (artin_galois_iff_lem_86 (e i)))).trace := fun i => by
      obtain ⟨-, rfl, A, l, w⟩ := H i
      have n : Commute A (artin_galois_iff_lem_86 (aeval a Q)) := by
        rw [sum_eq_lem_954, ← aeval_algHom_apply]
        exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℚ _) l.2.1
      have : artin_galois_iff_lem_86 (aeval a Q) * artin_galois_iff_lem_86 (e' i) * matrixDef_326 ρ z (h i *ᵥ y) = A * (artin_galois_iff_lem_86 (aeval a Q) * artin_galois_iff_lem_86 (e i) * matrixDef_326 ρ z y) * A⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, n.eq, mul_assoc _ A, ← w, ← mul_assoc, mul_assoc _ A, matrix_linear_eq_lem_866 p l, ← mul_assoc, mul_assoc _ A,
          (det_abs_eq_lem_8 p l).2.1, mul_one]
      rw [this, trace_mul_cycle, (det_abs_eq_lem_8 p l).1, one_mul, trace_mul_comm]
      rw [show ∀ M : CoreArithmeticNs1920 m ℝ, (M.trace : ℂ) = (artinGaloisDef_132 M).trace from AddMonoidHom.map_trace (algebraMap ℝ ℂ), map_mul, map_mul, show artinGaloisDef_132 (artin_galois_iff_lem_86 (aeval a Q)) = _ from (aeval_algHom_apply φ a Q).symm, ← aeval_map_algebraMap ℂ,
        ← mul_one (aeval _ _), ← s1, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, trace_sum]
      exact Finset.sum_congr rfl fun l k => by
        rw [show φ a = artinGaloisDef_132 (artin_galois_iff_lem_86 a) from rfl, ev (hs l k).1.1, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    change (matrixDef_730 (aeval a Q * _) * _).trace = 0
    rw [map_mul, map_sub, mul_sub, sub_mul, trace_sub, sub_eq_zero]
    exact Complex.ofReal_injective ((c 0).trans ((Finset.sum_congr rfl fun l k => by rw [d l k]).trans (c 1).symm))
  push Not at d
  obtain ⟨l₀, h₀, d⟩ := d
  choose! ε e1 e2 using fun i l => sum_eq_lem_20 p hy R.cut.2.2.2 absMeasurableDef s1 (fun l h => ⟨(hs l h).1, (hs l h).2.2.2⟩) (l := l) h₀
    (Fin.forall_fin_two.2 ⟨d, d.symm⟩) i
  choose u hu core_arithmetic_eq_lem_15176 using fun i => mk s1 hs' (e1 i)
  refine ⟨fun i => u (i + 1), fun i => hu _, fun h e' x H k => .inr ?_⟩
  choose g hx A l w using H
  have W : ∀ i, ∀ l ∈ s, 0 < l.im → ∃ w, w ≠ 0 ∧ artinGaloisDef_132 (artin_galois_iff_lem_86 a) *ᵥ w = l • w ∧ artinGaloisDef_132 (artin_galois_iff_lem_86 (e' i)) *ᵥ w = w ∧ artinGaloisDef_132 (artin_galois_iff_lem_86 (e' (i + 1))) *ᵥ w = 0 ∧
      artinGaloisDef_132 (matrixDef_326 ρ z x - u i) *ᵥ w = 0 := fun i c cs ci => by
    have n := (closed_abs_eq_lem_4 (g (i + 1))).1.1
    obtain ⟨B, b, b'⟩ := artin_galois_exists_of_submodule_lem p hy (matrix_linear_mem_lem_2124 (matrix_eventually_lem (g (i + 1))) (g i)) (by
      rw [← mulVec_mulVec, hx, ← hx (i + 1), mulVec_mulVec, nonsing_inv_mul _ n, one_mulVec])
    obtain ⟨v, v0, v1, v2, v3, matrix_linear_le_lem_1238⟩ := e2 i c cs _ b' (Commute.map b.2.1 artinGaloisDef_132)
    have l' := matrix_linear_eq_lem_102 (l (i + 1)) b
    rw [mul_nonsing_inv_cancel_left _ _ n] at l'
    have mv : ∀ X Y, X * (A (i + 1) * B) = A (i + 1) * B * Y → artinGaloisDef_132 X *ᵥ artinGaloisDef_132 (A (i + 1) * B) *ᵥ v = artinGaloisDef_132 (A (i + 1) * B) *ᵥ artinGaloisDef_132 Y *ᵥ v :=
      fun X Y h => by rw [mulVec_mulVec, mulVec_mulVec, ← map_mul, h, map_mul]
    obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := det_abs_eq_lem_8 p (l i)
    have core_arithmetic_iff_lem_206 : ∀ X Y, A i * X = Y * A i → A (i + 1) * B * X = Y * (A (i + 1) * B) →
        (A i)⁻¹ * (A (i + 1) * B) * X = X * ((A i)⁻¹ * (A (i + 1) * B)) := fun X Y f f' => (subsetEqualIndicator p (l i)).mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, core_arithmetic_le_lem_2850, one_mul, ← mul_assoc (A i), f, mul_assoc Y, ← mul_assoc (A i), core_arithmetic_le_lem_2850, one_mul, f'])
    have ce := linear_recurrence_eq_of_matrix_lem_16 (matrix_linear_eq_lem_13958 p i) (matrix_linear_mem_lem_1220 R.convex_measure_eq_lem_564 (core_arithmetic_iff_lem_206 _ _ (l i).2.1 l'.2.1) fun x => core_arithmetic_iff_lem_206 _ _ ((l i).2.2 x) (l'.2.2 x))
    have a1 : artinGaloisDef_132 (artin_galois_iff_lem_86 a) *ᵥ artinGaloisDef_132 (A (i + 1) * B) *ᵥ v = c • artinGaloisDef_132 (A (i + 1) * B) *ᵥ v := by rw [mv _ _ l'.2.1.symm, v1, mulVec_smul]
    refine ⟨_, fun z => v0 (mulVec_injective_iff_isUnit.2 ((subsetEqualIndicator p l').map artinGaloisDef_132) (z.trans (mulVec_zero _).symm)), a1, ?_, ?_, ?_⟩
    · rw [mv _ (artin_galois_iff_lem_86 (e i)), v2]
      rw [← one_mul (A (i + 1) * B), ← core_arithmetic_le_lem_2850, mul_assoc (A i), ← mul_assoc, w, mul_assoc, ce, mul_assoc (A i)]
    · rw [mulVec_mulVec, ← map_mul, ← mul_assoc, w, map_mul, map_mul, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_le_lem_1238, mulVec_zero]
    · rw [map_sub, sub_mulVec, core_arithmetic_eq_lem_15176 i c cs ci _ a1, mv _ _ (hx i ▸ (matrix_linear_eq_lem_866 p l' y).symm), v3, mulVec_smul, sub_self]
  have C := fun i => card_le_of_mvpoly_poly_lem_20 (s := s) fun c cs => (hs' c cs).2.2.lt_or_gt.elim (fun ci => by
    obtain ⟨w, polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128, complexAnalyticDef_66⟩ := W i _ (hs' c cs).2.1 (by simpa using ci)
    exact ⟨star w, star_ne_zero.2 polynomial_rings_lt_lem_158, by rw [matrix_linear_eq_lem_2196, abelianHeightsDef_260]; simp, by rw [matrix_linear_eq_lem_2196, complexAnalyticDef_38], by rw [matrix_linear_eq_lem_2196, complexAnalyticDef_128, star_zero],
      by rw [matrix_linear_eq_lem_2196, complexAnalyticDef_66, star_zero]⟩) (W i c cs)
  simp only [← map_mul, sum_eq_lem_954, sc] at C
  simp only [← sum_eq_lem_954, (matrix_linear_eq_lem_9600 _).1] at C
  have r1 : ∀ i, (e' i).rank = (e i).rank := fun i => by rw [← (matrix_linear_eq_lem_9600 _).2, artinGaloisDef_56 (subsetEqualIndicator p (l i)) (w i), (matrix_linear_eq_lem_9600 _).2]
  have r2 : (e' 0 * e' 1).rank = (e' 1 * e' 0).rank := by
    rw [← (matrix_linear_eq_lem_9600 _).2, ← (matrix_linear_eq_lem_9600 (e' 1 * _)).2, ← rank_transpose, sum_eq_lem_954, sum_eq_lem_954, map_mul, map_mul]
    exact artinGaloisDef_56 (det_abs_eq_lem_10 p) (by rw [transpose_mul, mul_assoc, ← sum_eq_lem_954, ← sum_eq_lem_954, matrix_linear_eventually_lem_2 p (l 0) (w 0), ← mul_assoc, matrix_linear_eventually_lem_2 p (l 1) (w 1), mul_assoc])
  refine ⟨lt_of_lt_of_le (Nat.lt_add_of_pos_right (sc ▸ Finset.card_pos.2 ⟨_, h₁⟩)) (C 0).1, fun i v v1 v2 => ?_⟩
  have k' : (e' 1).rank ≤ (e' 0 * e' 1).rank + (minpoly ℚ a).natDegree := by rwa [r1, ← p.cross.1, ← r1, r2]
  have := (C i).2 (by fin_cases i; exacts [k, k']) (fun i => v i) (by rw [matrix_linear_eq_lem_11190, v1]) (by rw [matrix_linear_eq_lem_11190, v2]; rfl)
  rw [matrix_linear_eq_lem_11190, sub_mulVec] at this
  show _ = u (i + 1 + 1) *ᵥ v
  rw [show i + 1 + 1 = i by fin_cases i <;> rfl]
  exact sub_eq_zero.1 (funext fun j => Complex.ofReal_injective (congrFun this j))⟩
end PureShimura.MatrixLinearNs1676.MatrixLinearNs1782
