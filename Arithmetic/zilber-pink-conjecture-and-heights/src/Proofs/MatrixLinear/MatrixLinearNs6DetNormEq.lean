import Proofs.MatrixLinear.MatrixLinearNs6CoreArithmeticEq
import Proofs.MatrixLinear.PolynomialRingsNs58CoreArithmeticLe

set_option autoImplicit false
noncomputable section
namespace MixedShimura.MatrixLinearNs6
open Matrix Complex PureShimura
open MatrixLinearNs2372 (AbelianHeightsNs14 ArtinGaloisNs1088 IsMultiplicativeSpectrumPoint combinatoricsGraphDef_32 matrixDef_792 matrixDef_106 PolynomialRingsNs660 arithmeticAction den)
open OptimalSubvarieties (absDef_574 matrixLinearDef_1370 tau_2 low linearRecurrenceDef IsMatrixCoeffMatrixEqZeroPred IsMatrixLinearIffPred6)
open OptimalSubvarieties.PolynomialRingsNs58
variable {g r M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs2372.MatrixLinearNs1568 g M))}

theorem det_norm_eq_lem_12 (H : MatrixLinearNs44) {γ : IsMultiplicativeSpectrumPoint (g + r)} (a : OptimalSubvarieties.MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (t : T ∈ absDef_574 g r) :
    primeDef T = ‖(den γ.1 T).det‖ ^ 2 * primeDef (arithmeticAction γ.1 T) := by
  refine det_norm_eq_lem_16 t.1 (H.mvpoly_poly_val_exists_lem_10 a t).1 (by ext; simp) ?_ (fun j => funext fun k => ?_) (det_eq_lem_232 (H.lin_indep_det_exists_of_matrix_lem a t))
  · have := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 γ.2)
    rw [map_mul, map_mul] at this
    simp only [RingHom.mapMatrix_apply, Matrix.map_J] at this
    exact this
  · have := congrArg (Int.cast : ℤ → ℂ) (congrFun (a j) k)
    simpa [low, Pi.single_apply, apply_ite (Int.cast : ℤ → ℂ)] using this
theorem norm_le_lem_500 (H : MatrixLinearNs44) (G : OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) {f : ArtinGaloisNs1088 (g + r) → ℂ} {m : OptimalSubvarieties.MatrixLinearNs1734 r ℚ} {e : ℕ} {K : ℝ} (K0 : 0 ≤ K)
    (h : ∀ T ∈ absDef_574 g r, ‖f T‖ ^ 2 * primeDef T ^ e ≤ K * ‖matrix_linear_eventually_lem_106 m (matrixLinearDef_1370 T)‖ ^ 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ∈ absDef_574 g r, ‖f T‖ ≤ C * ‖MatrixLinearNs2372.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 T)‖ ^ (2 * e) * ‖matrix_linear_eventually_lem_106 m (matrixLinearDef_1370 T)‖ := by
  have c0 := G.red.1
  refine matrix_abs_exists_lem_22 H G (C := √(K / ((c ^ 2) ^ g) ^ e)) (Real.sqrt_nonneg _) fun γ a T t => ?_
  have x := h _ (H.mvpoly_poly_val_exists_lem_10 a t.1)
  rw [matrix_exp_norm_le_lem, H.matrix_linear_eq_lem_7178 a t.1, ← matrix_exp_norm_le_lem] at x
  have y : ((c ^ 2) ^ g) ^ e ≤ primeDef T ^ e := pow_le_pow_left₀ (by positivity) (det_le_lem_20 c0 t.2.1) e
  rw [det_norm_eq_lem_12 H a t.1, mul_pow, ← pow_mul ‖_‖] at y
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  calc _ ≤ ‖f (arithmeticAction γ.1 T)‖ ^ 2 * (‖(den γ.1 T).det‖ ^ (2 * e) * primeDef (arithmeticAction γ.1 T) ^ e) := mul_le_mul_of_nonneg_left y (by positivity)
    _ = ‖(den γ.1 T).det‖ ^ (2 * e) * (‖f (arithmeticAction γ.1 T)‖ ^ 2 * primeDef (arithmeticAction γ.1 T) ^ e) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left x (by positivity)

theorem coreArithmeticDef_42 (H : MatrixLinearNs44) (val_fld_5106 : IsMatrixLinearIffPred6) (st : MatrixLinearNs2372.IsMvpolyPolyExistsPred148) (mvpoly_poly_eq_lem_1986 : OptimalSubvarieties.WittSubspaceNs1172) (hb : OptimalSubvarieties.ConvexMeasureNs1604) (matrixDef_896 : OptimalSubvarieties.IsDiffOnDiffMatrixLePred) (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (tr : IsConvexMeasureEventuallyPred32) (fr : MvpolyPolyCoeffStruct60) : SchemesCurvesNs34 := by
  rintro n g r 𝔲 D ρ T₀ μ₀ P h₀ M c 𝒯 Γ G im F ⟨k, s, f, hf, hF⟩
  have coreArithmeticDef_2492 := hb g r M c 𝒯 G
  obtain ⟨-, B, t, h_le_hyp_2858, -, hB⟩ := fr n g r 𝔲 D ρ T₀ μ₀ P h₀
  obtain ⟨t1, t2, -⟩ := tr n g r 𝔲 D ρ T₀ μ₀ P h₀
  have law : ∀ T μ p (a : CoreArithmeticNs1920 n ℂ) T', ArtinGaloisNs1958 ρ T μ → MatrixLinearNs2008 ρ ℂ p a → ArtinGaloisNs1958 ρ T' (a *ᵥ μ) → ∃ (d : ArtinGaloisNs1088 (g + r)) (z : ℂ),
      p * matrixDef_106 T = matrixDef_106 T' * d ∧ (d = 1 → z = 1) ∧ z ^ 2 = d.det ^ (2 * (g + r + 1)) ∧
        ∀ χ ∈ s, f χ (aᵀ * Matrix.of (B T')) = z ^ k * f χ (B T) := fun T μ p a T' h A h' => by
    obtain ⟨d, y, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ := (hB T μ h).2.2 p a T' A h'
    have sumDef_200 : y.det ≠ 0 := fun o => pow_ne_zero _ d2 (by rw [← core_arithmetic_le_lem_3474, o, zero_pow two_ne_zero])
    refine ⟨d, y.det, d1, fun o => by rw [d3 o, det_one], core_arithmetic_le_lem_3474, fun χ m => ?_⟩
    have := (hf χ m).1.wt μ _ (hB T μ h).1 y⁻¹ (by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero sumDef_200)
    rw [← combinatorics_graph_eq_lem_3330, mul_nonsing_inv_cancel_right _ _ (Ne.isUnit sumDef_200), det_nonsing_inv, Ring.inverse_eq_inv'] at this
    rw [← this, mul_left_comm, ← mul_pow, mul_inv_cancel₀ sumDef_200, one_pow, mul_one]
  have core_arithmetic_eq_lem_20546 : ∀ χ ∈ s, ∃ m, SchemesCurvesNs410 M (2 * ((g + r + 1) * k)) m fun T => f χ (B T) := fun χ x => by
    obtain ⟨m, e⟩ := P.IsArtinGaloisLtPred2 complexAnalyticDef_134 H.m1 χ
    have primeDef_258 : ∀ T ∈ absDef_574 g r, ∀ S : ArtinGaloisNs1088 r, S.IsSymm → f χ (B (T + IsMatrixCoeffMatrixEqZeroPred g S)) = matrix_linear_eventually_lem_106 m S * f χ (B T) := fun T u S y => by
      obtain ⟨μ, h⟩ := P.artin_galois_exists_lem_962 val_fld_5106 u
      obtain ⟨v, v2, q⟩ := P.matrixDef_140 complexAnalyticDef_134 y
      obtain ⟨A, w⟩ := P.artin_galois_exists_lem_268 complexAnalyticDef_134 H.m1 H.abelian_heights_eq_lem_2914 H.val_fld_1812 y q
      obtain ⟨d, z, d1, d2, -, d3⟩ := law T μ _ _ _ h A (w T μ h)
      have := ((hf χ x).1.index v v2 _ _ (hB _ _ (w T μ h)).1).symm.trans (d3 χ x)
      rw [d2 (by rw [matrix_linear_eq_lem_13770 d1, matrix_linear_eq_lem_10436, ← fromBlocks_one, fromBlocks_add]; simp), one_pow, one_mul] at this
      rw [← this, ← mul_assoc, matrix_linear_eventually_lem_106, e S v y q, one_mul]
    obtain ⟨C, hC⟩ := (hf χ x).1.bdd μ₀ _ (hB _ _ h₀).1
    have q0 : 0 ≤ primeDef T₀ := h₀.1.2.2.det_pos.le
    refine ⟨m, (hf χ x).1.holo.differentiableOn.comp h_le_hyp_2858.differentiableOn fun T u => (P.artin_galois_exists_lem_962 val_fld_5106 u).imp fun μ h => (hB _ μ h).1,
      primeDef_258, norm_le_lem_500 H G (K := C ^ 2 * primeDef T₀ ^ ((g + r + 1) * k) * ‖matrix_linear_eventually_lem_106 m (-matrixLinearDef_1370 T₀)‖ ^ 2) (by positivity) fun T u => ?_⟩
    have y : (matrixLinearDef_1370 T₀ - matrixLinearDef_1370 T).IsSymm := ((H.abelian_heights_eq_lem_2914 g r).1 _ h₀.1).2.1.sub ((H.abelian_heights_eq_lem_2914 g r).1 _ u).2.1
    obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := H.artin_galois_exists_lem_268 u y
    obtain ⟨μ, h⟩ := P.artin_galois_exists_lem_962 val_fld_5106 u1
    obtain ⟨p, a, A, w⟩ := t2 _ μ h (by rw [wittMvpolyPolyDef_84, add_sub_cancel])
    have A' := A.map ofRealHom
    obtain ⟨d, z, d1, -, d2, d3⟩ := law _ μ _ _ T₀ h A' (w.symm ▸ h₀)
    have witt_subspace_eq_lem_336 := det_norm_eq_lem_16 u1.1 h₀.1.1 (by ext; simp) (SymplecticGroup.mem_iff'.1 A'.1) A'.2.1 d1
    rw [primeDef, core_arithmetic_eq_lem_20322, ← primeDef] at witt_subspace_eq_lem_336
    have b := pow_le_pow_left₀ (norm_nonneg _) ((congrArg norm (d3 χ x)).symm.trans_le (hC a (t1 p a A))) 2
    have i : f χ (B T) = matrix_linear_eventually_lem_106 m (-matrixLinearDef_1370 T₀) * matrix_linear_eventually_lem_106 m (matrixLinearDef_1370 T) * f χ (B (T + IsMatrixCoeffMatrixEqZeroPred g (matrixLinearDef_1370 T₀ - matrixLinearDef_1370 T))) := by
      rw [primeDef_258 T u _ y, ← mul_assoc, ← matrix_eq_lem_1172, ← matrix_eq_lem_1172, show -matrixLinearDef_1370 T₀ + matrixLinearDef_1370 T + (matrixLinearDef_1370 T₀ - matrixLinearDef_1370 T) = 0 by abel, exp_norm_eq_lem_58, one_mul]
    rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k, pow_mul, ← norm_pow, d2, norm_pow, ← pow_mul, mul_assoc 2] at b
    rw [i, witt_subspace_eq_lem_336, norm_mul, norm_mul, mul_pow, mul_pow, mul_pow, ← pow_mul ‖d.det‖]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right b (show 0 ≤ primeDef T₀ ^ ((g + r + 1) * k) * ‖matrix_linear_eventually_lem_106 m (-matrixLinearDef_1370 T₀)‖ ^ 2 *
      ‖matrix_linear_eventually_lem_106 m (matrixLinearDef_1370 T)‖ ^ 2 by positivity)).trans_eq ?_) <;> ring
  obtain ⟨e, e0, core_arithmetic_eq_lem_15206⟩ := wt H st G.polynomial_rings_prop_lem_952 (θ := OptimalSubvarieties.co (g := g) (r := r) M) fun T u x => matrix_linear_eq_lem_7618 mvpoly_poly_eq_lem_1986 u x
  have w := matrix_linear_mem_lem_1442 matrix_linear_mem_lem_1470 (d := 0) (Submodule.sum_mem (CoreArithmeticNs3754 g M _ Set.univ) fun χ x =>
    (core_arithmetic_eq_lem_20546 χ x).elim fun m h => h.submoduleAbsDef trivial) (2 * e)
  have := abs_eq_zero_lem_416 mvpoly_poly_eq_lem_1986 matrixDef_896 G coreArithmeticDef_2492 w fun T u T' u' z hz => by
    obtain ⟨δ, x, rfl⟩ := coreArithmeticDef_2492.sep T u T' u' ⟨z, fun o => ((coreArithmeticDef_2492.off T' u').2 none).elim fun c q => q (by simp [hz, o]), hz⟩
    obtain ⟨a, b⟩ := (coreArithmeticDef_2492.mem δ).1 x
    obtain ⟨γ, m, A⟩ := im.2 δ x
    obtain ⟨μ, h⟩ := P.artin_galois_exists_lem_962 val_fld_5106 u
    obtain ⟨A', h'⟩ := h.arithmeticAction H.sqrtNormIntegralDef H.val_fld_1812 A
    obtain ⟨d, y, d1, -, d2, d3⟩ := law T μ _ _ _ h A' h'
    obtain rfl : d = den δ.1 T := matrix_linear_eq_lem_13770 d1
    simp only [Pi.pow_apply, Finset.sum_apply]
    rw [Finset.sum_congr rfl fun χ q => ((hf χ q).1.inv γ m _ _ (hB _ _ h').1).symm.trans (d3 χ q), ← Finset.mul_sum, mul_pow,
      pow_mul z, core_arithmetic_eq_lem_15206 δ a b T u z hz, ← pow_mul y, show k * (2 * e) = 2 * (k * e) by ring, pow_mul y, d2, ← pow_mul, ← pow_mul]
    congr 2; ring
  refine (congrArg (OptimalSubvarieties.Closed2 _ _) (Set.ext fun T => ?_)).mpr this
  simp only [Set.mem_setOf_eq, Pi.pow_apply, Finset.sum_apply, pow_eq_zero_iff (mul_ne_zero two_ne_zero e0.ne')]
  exact ⟨fun ⟨μ, h, z⟩ => ⟨h.1, (hF μ _ (hB T μ h).1).1 z⟩, fun ⟨u, z⟩ =>
    (P.artin_galois_exists_lem_962 val_fld_5106 u).imp fun μ h => ⟨h, (hF μ _ (hB T μ h).1).2 z⟩⟩

end MixedShimura.MatrixLinearNs6
