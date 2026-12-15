import Proofs.LinearRecurrence.MatrixLinearNs1756Spec
import Proofs.ArtinGalois.MatrixLinearNs1282MatrixEq2654
import Proofs.MatrixLinear.MatrixLinearNs1606ArtinGaloisNs42
import Proofs.LinearRecurrence.MatrixLinearNs1606PolynomialRings392
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1756
open Matrix Polynomial PureShimura.L PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open CoreArithmeticNs2568 (MatrixLinearNs932)
open CoreArithmeticNs2568.MatrixLinearNs1282 (matrix_linear_eq_lem_120 val_eq_lem_8 artin_galois_mem_lem_416 artin_galois_eq_zero_lem submodule_iff_lem_192 submodule_le_lem_38 convex_measure_le_lem_1734 matrix_linear_eq_lem_12932)
open PolynomialRingsNs1684 (matrixMatrixDef_106 CoreArithmeticNs3878)
variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ}

abbrev IsNormLePred22 {n : ℕ} (a : IsPolynomialRingsEqPred490 n ℚ) : IsPolynomialRingsEqPred490 n ℂ := Rat.castHom ℂ ∘ a
theorem abs_exists_lem_342 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (D : PolynomialRingsNs280) : ∃ c : ℕ, ∀ x ∈ D.X, ∀ (a : IsPolynomialRingsEqPred490 D.n ℤ) (B : ℕ), MatrixLinearNs806.CoreArithmeticNs3214 D x (submoduleDef_248 a) → |a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a| ≤ B →
    ∃ (P : ℚ[X]) (N : ℕ), N ≤ (B + 2) ^ c ∧ D.Hom D (aeval (ad D.L ℚ (submoduleDef_248 a)) P) ∧ CoreArithmeticNs3878 N (aeval (ad D.L ℚ (submoduleDef_248 a)) P) ∧
      aeval (0 : ℂ) P = 1 ∧ Set.InjOn (aeval · P) (IsMultiplicativeSpectrumPoint ((ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ))) := by
  obtain ⟨c, E⟩ := polynomial_rings_eq_lem_6994 a2 (1 + D.n + D.n)
  obtain ⟨c', b⟩ := MatrixLinearNs806.MatrixLinearNs1450.polynomialRingsDef_2 ((C (c + 1) * ((C D.n * (X + 1) + 2) ^ c * C ((c + 1) ^ c))) ^ 2)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one] at b
  refine ⟨c', fun x hx a B H k => ?_⟩
  have witt_subspace_eq_lem_336 : ad D.L ℚ (submoduleDef_248 a) = matrixMatrixDef_106 (ad D.L ℤ a) := (MatrixLinearNs826.ArtinGaloisNs2478.matrix_sum_eq_lem_132 (Int.castRingHom ℚ) a).symm
  have hA : (ad D.L ℚ (submoduleDef_248 a)).map (Rat.cast : ℚ → ℂ) = (ad D.L ℤ a).map (Int.castRingHom ℂ) :=
    witt_subspace_eq_lem_336 ▸ Matrix.ext fun _ _ => Rat.cast_intCast _
  obtain ⟨s1, s2, witt_subspace_eq_lem_2272⟩ := MatrixLinearNs1606.coreArithmeticDef_62 (ad D.L ℤ a)
  replace E := fun (t : ℕ) (k : ∀ (μ : ℂ) v, (ad D.L ℤ a).map (Int.castRingHom ℂ) *ᵥ v = μ • v → v ≠ 0 → ‖μ‖ ≤ t) =>
    E _ t s1 s2 fun μ m => ⟨(witt_subspace_eq_lem_2272 μ m).1, by
      obtain rfl | ⟨v, z, e | e⟩ := m
      exacts [by simp, k μ v e z, norm_neg μ ▸ k _ v (by rw [neg_smul, ← e, neg_mulVec, neg_neg]) z], (witt_subspace_eq_lem_2272 μ m).2⟩
  obtain ⟨P, q, m, z₀, u⟩ := E (D.n * (B + 1)) fun μ v e z => (norm_le_of_abs_lem_18 (t := B) (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hx)) (sum_eq_lem_62 hx H) (by
    rw [← matrix_linear_eq_lem_12614, show matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) = (a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ a : ℤ) by
      simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, matrix_linear_mem_lem_2370, mulVec, dotProduct]]
    exact_mod_cast k) (by
      rw [matrix_eq_lem_2154, ← e, ← hA]
      exact congrArg (· *ᵥ v) (Matrix.ext fun _ _ => Complex.ofReal_ratCast _)) z).trans_eq (by push_cast; rfl)
  obtain ⟨-, -, wittMvpolyPolyDef_84, -, u4, -, h_lt_hyp_1872⟩ := u.sz
  have e : ∀ p : ℤ[X], aeval (z₀ : ℚ) p = (p.eval (z₀ : ℤ) : ℤ) := fun p => aeval_algebraMap_apply_eq_algebraMap_eval (z₀ : ℤ) p
  have n : aeval (z₀ : ℚ) q ≠ 0 := e q ▸ Int.cast_ne_zero.2 h_lt_hyp_1872
  have n' := (Rat.cast_ne_zero (α := ℂ)).2 n
  have i0 : aeval (0 : ℂ) (core_arithmetic_eq_lem_4396 P q z₀) = 1 := by rw [(polynomial_rings_eq_lem_6110 P q z₀ 0).1, u.zero (.inl rfl), ← (polynomial_rings_eq_lem_6110 P q z₀ 0).2, inv_mul_cancel₀ n']
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850, -⟩ := prime_spectrum_ideal_norm_ideal_le_lem_2 hx H hA i0 fun μ m ν m' l => by
    have := congrArg (eval ((z₀ : ℚ) : ℂ)) (u.mul μ m ν m' l)
    rw [eval_mul, eval_mul, ← (polynomial_rings_eq_lem_6110 P q z₀ 0).2] at this
    rw [(polynomial_rings_eq_lem_6110 P q z₀ _).1, (polynomial_rings_eq_lem_6110 P q z₀ _).1, (polynomial_rings_eq_lem_6110 P q z₀ _).1, mul_mul_mul_comm, ← this]
    field_simp
  have d : ∀ M : CoreArithmeticNs1920 D.n ℤ, matrixMatrixDef_106 (q.eval (z₀ : ℤ) • (aeval (M.map C) P).map (eval (z₀ : ℤ))) =
      (((q.eval (z₀ : ℤ)).natAbs ^ 2 : ℕ) : ℚ) • aeval (matrixMatrixDef_106 M) (core_arithmetic_eq_lem_4396 P q z₀) := fun M => by
    rw [linearRecurrenceDef_156, smul_smul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, ← e, sq, mul_inv_cancel_right₀ n]
    exact Matrix.ext fun i j => by simp only [matrixMatrixDef_106, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, e]
  refine ⟨_, (q.eval (z₀ : ℤ)).natAbs ^ 2, (Nat.pow_le_pow_left (Int.ofNat_le.1 ?_) 2).trans (b B), core_arithmetic_le_lem_4728.2.2,
    ⟨pow_pos (Int.natAbs_pos.2 h_lt_hyp_1872) 2, (isUnit_det_of_right_inverse core_arithmetic_le_lem_2850).ne_zero, _, _, witt_subspace_eq_lem_336 ▸ d _, (d (-ad D.L ℤ a)).trans (by
      rw [inv_eq_right_inv core_arithmetic_le_lem_2850, witt_subspace_eq_lem_336, matrixMatrixDef_106, Matrix.map_neg _ Int.cast_neg]; rfl)⟩, i0, hA ▸ fun μ m ν m' t => u.inj m m' (by
    simp only [(polynomial_rings_eq_lem_6110 P q z₀ _).1] at t
    exact mul_left_cancel₀ (inv_ne_zero n') t)⟩
  rw [Int.natCast_natAbs, eval_eq_sum_range' (Nat.lt_succ_of_le wittMvpolyPolyDef_84.1), Finset.sum_range]
  exact MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun i => wittMvpolyPolyDef_84.2 i) fun i => by
    exact_mod_cast (Nat.pow_le_pow_left (u4.trans c.le_succ) _).trans (Nat.pow_le_pow_right c.succ_pos i.is_le)

theorem mvpoly_poly_tot_deg_ne_zero_lem_20 (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (D : PolynomialRingsNs280) : ∃ κ, ∀ a, ∃ Q : MvPolynomial (Fin D.n) ℚ, Q.totalDegree ≤ κ ∧ MvPolynomial.eval a Q ≠ 0 ∧
    ∀ t, MvPolynomial.eval t Q ≠ 0 → poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a)) ≤ poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 t)) := by
  choose 𝒬 h using matrixDef_726 D.n
  choose s s1 s2 using fun m => abelian_heights_eq_zero_of_submodule_lem (𝒬 m)
  obtain ⟨φ, e⟩ : ∃ φ : MvPolynomial (Fin D.n × Fin D.n) ℤ → MvPolynomial (Fin D.n) ℚ, ∀ a Q, MvPolynomial.eval a (φ Q) = 0 ↔
      MvPolynomial.aeval (fun i => ad D.L ℂ (IsNormLePred22 a) i.1 i.2) Q = 0 := ⟨MvPolynomial.aeval fun i => ad D.L _ MvPolynomial.X i.1 i.2, fun a Q => by
    rw [← Rat.cast_eq_zero (α := ℂ), show IsNormLePred22 a = (Rat.castHom ℂ).comp (MvPolynomial.eval a) ∘ MvPolynomial.X from
      funext fun i => by simp, ← val_eq_lem_8]
    exact Eq.congr_left (MvPolynomial.comp_aeval_apply _ ((Rat.castHom ℂ).comp (MvPolynomial.eval a)).toIntAlgHom Q)⟩
  refine ⟨(Finset.range D.n).sup fun m => (s m).sup fun Q => (φ Q).totalDegree, fun a => ?_⟩
  rcases k : poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a)) with _ | m
  · exact ⟨1, by simp, by simp, fun _ _ => Nat.zero_le _⟩
  · obtain ⟨Q, p⟩ := not_forall.1 fun p => (k.ge.trans ((h m ℂ _).2 (s2 m _ p))).not_gt m.lt_succ_self
    rw [Classical.not_imp] at p
    exact ⟨φ Q, (Finset.le_sup (f := fun Q => (φ Q).totalDegree) p.1).trans (Finset.le_sup (f := fun m => (s m).sup fun Q =>
      (φ Q).totalDegree) (Finset.mem_range.2 (k.ge.trans (ncard_le_of_matrix_lem_4 _)))), mt (e a Q).1 p.2,
      fun t n => not_le.1 fun l => n ((e t Q).2 ((h m ℂ _).1 l Q (s1 m p.1)))⟩

def ArtinGaloisNs636 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) (B : ℕ) : Prop := ∃ t, ∃ x ∈ D.submoduleAbsDef U y, MatrixLinearNs806.MatrixLinearNs946 D U t x ∧ |t ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℤ *ᵥ t| ≤ B ∧
  (∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → b ∈ U) ∧ ∀ a ∈ U, poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a)) ≤ poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 (submoduleDef_248 t)))
theorem abs_le_of_sum_lem (lv : F.CanonicalHeights) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {γ : matrixLinearDef_768 D.n} (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) (o : D.ArtinGaloisNs1668 U y) {B : ℕ}
    (h : ArtinGaloisNs636 D (U.map (submoduleDef_162 γ).mulVecLin) (arithmeticAction γ y) B) : ArtinGaloisNs636 D U y B := by
  obtain ⟨t, x, m, p, b, k, l⟩ := h
  rw [← (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).2.1] at m
  obtain ⟨x, m, rfl⟩ := m
  obtain ⟨t, rfl⟩ : ∃ s, artinGaloisDef_1108 ℤ γ *ᵥ s = t := ⟨artinGaloisDef_1108 ℤ γ⁻¹ *ᵥ t, by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]⟩
  have e : submoduleDef_248 (artinGaloisDef_1108 ℤ γ *ᵥ t) = artinGaloisDef_1108 ℚ γ *ᵥ submoduleDef_248 t := matrix_linear_eq_lem_120 (Int.castRingHom ℚ) _ _
  have i {R : Type} [CommRing R] {a b : IsPolynomialRingsEqPred490 D.n R} (h : artinGaloisDef_1108 R γ *ᵥ a = artinGaloisDef_1108 R γ *ᵥ b) : a = b := by
    rw [← one_mulVec a, ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, h, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).2, one_mulVec]
  have u {a} (h : artinGaloisDef_1108 ℚ γ *ᵥ a ∈ U.map (submoduleDef_162 γ).mulVecLin) : a ∈ U := h.elim fun b q => i (R := ℚ) q.2 ▸ q.1
  have v (a) : poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 (artinGaloisDef_1108 ℚ γ *ᵥ a))) = poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a)) := by
    rw [show IsNormLePred22 (artinGaloisDef_1108 ℚ γ *ᵥ a) = artinGaloisDef_1108 ℂ γ *ᵥ IsNormLePred22 a from (matrix_linear_eq_lem_120 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => Rat.cast_intCast _)),
      MatrixLinearNs2814.matrix_linear_eq_lem_11628 (matrix_linear_eq_lem_11240 g) (matrix_linear_eq_lem_8980 γ).1]
    exact congrArg Set.ncard (spectrum.units_conjugate (u := ⟨_, _, (matrix_linear_eq_lem_8980 γ).1, (matrix_linear_eq_lem_8980 γ).2⟩))
  rw [MatrixLinearNs806.MatrixLinearNs946, e] at p
  rw [e] at k l
  refine ⟨t, x, m, ⟨u p.1, fun a q z => i ?_⟩, ?_, fun b z => u (k _ (by rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), z, mulVec_zero])),
    fun a q => by simpa only [v] using l (artinGaloisDef_1108 ℚ γ *ᵥ a) ⟨a, q, rfl⟩⟩
  · have := p.2 (artinGaloisDef_1108 ℚ γ *ᵥ a) ⟨a, q, rfl⟩ (by rw [← MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), z, mulVec_zero])
    rw [MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), mulVec_zero, ← this, ← matrix_eq_lem_1592]
    exact congrArg _ (congrFun (WittSubspaceNs26.matrix_linear_eq_lem_8040 γ) _).symm
  · rwa [← det_ne_zero_lem_166 g, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem core_arithmetic_prop_lem_934 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (suppCoeffSumDef_2 : IsCoreArithmeticEqPred358) (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (D : PolynomialRingsNs280) :
    ∃ c : ℕ, ∀ y U (B : ℕ), D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U B → CombinatoricsGraphNs978 D U → ArtinGaloisNs636 D U y ((B + 2) ^ c) := by
  obtain ⟨c, PP, c0, re⟩ := re D
  choose K artin_galois_le_lem_820 using fun P => MatrixLinearNs806.MatrixLinearNs160.abs_exists_lem_68 (D := D) artin_galois_le_lem_820 P c0
  obtain ⟨c1, suppCoeffSumDef_2⟩ := suppCoeffSumDef_2 D
  obtain ⟨κ, matrixDef_726⟩ := mvpoly_poly_tot_deg_ne_zero_lem_20 matrixDef_726 D
  obtain ⟨s, hs⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n => (matrix_linear_mem_lem_2370 D.L ℤ p.1 p.2).natAbs
  obtain ⟨e, he⟩ := MatrixLinearNs806.MatrixLinearNs1450.polynomialRingsDef_2 (C D.n * ((C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1 * (C D.n * (C s *
    (C (PP.sup K) * X ^ 2 + C (D.n + κ) + 2) ^ c1))))
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at he
  refine ⟨e, fun y U B o de IsMatrixLinearLePred76 => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  refine abs_le_of_sum_lem lv complex_analytic_eq_lem_634 g o ?_
  replace o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  replace de := WittSubspaceNs26.matrix_linear_eq_lem_7278 g de
  replace IsMatrixLinearLePred76 : CombinatoricsGraphNs978 D (U.map (submoduleDef_162 γ).mulVecLin) := IsMatrixLinearLePred76.elim fun a h => ⟨_, ⟨a, h.1, rfl⟩, fun b k => by
    have e : artinGaloisDef_1108 ℚ γ *ᵥ artinGaloisDef_1108 ℚ γ⁻¹ *ᵥ b = b := by rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
    refine ⟨_, h.2 _ ?_, e⟩
    rw [← one_mulVec (ad D.L ℚ a *ᵥ _), ← (matrix_linear_eq_lem_8980 γ).2, ← mulVec_mulVec, MatrixLinearNs2814.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_11240 g), e]
    exact (congrArg _ k).trans (mulVec_zero _)⟩
  generalize U.map (submoduleDef_162 γ).mulVecLin = U at o de IsMatrixLinearLePred76
  generalize arithmeticAction γ y = y at o hr
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := gen core_arithmetic_le_lem_6338 o (IsMatrixLinearLePred76.imp fun a h => ⟨h.1, fun b k => Submodule.mem_sup_left (h.2 b k)⟩)
  rw [sup_of_le_left (IsMatrixLinearLePred76.elim fun a h b k => h.2 b (matrix_linear_iff_lem_1120.1 k a h.1))] at coreArithmeticDef_2204
  obtain ⟨_, ⟨a, m, rfl⟩, h_step_hyp_57066⟩ := BddAbove.exists_isGreatest_of_nonempty (S := (fun a => poly_exists_lem_4 (ad D.L ℂ (IsNormLePred22 a))) '' (U : Set _))
    ⟨D.n, by rintro _ ⟨a, -, rfl⟩; exact ncard_le_of_matrix_lem_4 _⟩ ⟨_, 0, U.zero_mem, rfl⟩
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := matrixDef_726 a
  obtain ⟨t, x, m, p, n, b⟩ := suppCoeffSumDef_2 U y _ _ _ o (MatrixLinearNs806.MatrixLinearNs1450.mono (artin_galois_le_lem_820 P U y B hr o de).1 (Nat.mul_le_mul_right _ (Finset.le_sup hP)))
    ((MvPolynomial.totalDegree_mul G Q).trans (Nat.add_le_add g1 witt_subspace_eq_lem_336)) (IsCoreArithmeticEqPred2 g2 ⟨a, m, core_arithmetic_exists_lem_182⟩)
  rw [map_mul, mul_ne_zero_iff] at n
  replace b : ∀ i, |t i| ≤ ((PP.sup K * B ^ 2 + (D.n + κ) + 2) ^ c1 : ℕ) := fun i => by exact_mod_cast b i
  exact ⟨t, x, m, p, (MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 b fun i => MatrixLinearNs806.MatrixLinearNs1450.IsMvpolyPolyCardExistsPred10 (fun j => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hs (i, j)))) b).trans
    (Int.ofNat_le.2 (he B)), coreArithmeticDef_2204 _ p.1 n.1, fun a' m' => (h_step_hyp_57066 ⟨a', m', rfl⟩).trans (matrix_linear_ne_zero_lem_334 _ n.2)⟩

theorem artinGaloisDef_56 {n : ℕ} {L : MatrixMatrixSumStruct n} {𝔱 : MatrixLinearNs1520 n} (R : MatrixLinearNs932 L (core_arithmetic_le_lem 𝔱)) : n ≤ R.m + Module.finrank ℚ 𝔱 := by
  have b := Module.finBasis ℚ 𝔱
  simpa using finrank_le_of_span_eq_top (R := ℂ) (v := Sum.elim R.z fun k => IsNormLePred22 (b k).1) (top_unique fun y _ => convex_measure_le_lem_1734 R (submodule_le_lem_38 fun a m => by
    rw [show Rat.castHom ℂ ∘ a = ∑ k, (b.repr ⟨a, m⟩ k : ℂ) • IsNormLePred22 (b k).1 from funext fun i => by
      simpa [-Module.Basis.sum_repr] using congrArg (fun z : 𝔱 => (z.1 i : ℂ)) (b.sum_repr ⟨a, m⟩).symm]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr k, rfl⟩)) fun j => .inr (Submodule.subset_span ⟨.inl j, rfl⟩))

theorem core_arithmetic_eq_of_matrix_lem_106 (a2 : MatrixLinearNs2372.F.IsAbsExistsPred170) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (re : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (suppCoeffSumDef_2 : IsCoreArithmeticEqPred358) (matrixDef_726 : IsMvpolyPolyMatrixIffPred2) (polynomial_rings_eq_lem_3886 : ArtinGaloisNs896.IsArtinGaloisEqZeroPred) : IsMatrixLinearExistsPred306 := by
  intro D
  obtain ⟨c, h⟩ := core_arithmetic_prop_lem_934 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 re artin_galois_le_lem_820 suppCoeffSumDef_2 matrixDef_726 D
  obtain ⟨c', el⟩ := abs_exists_lem_342 a2 D
  refine ⟨(c + 2) * c', fun y U B am de IsMatrixLinearLePred76 => ?_⟩
  obtain ⟨t, x, m, p, b, k, l⟩ := h y U B (abelian_heights_eq_lem_404 am) de IsMatrixLinearLePred76
  obtain ⟨P, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := el x m.1 t _ (MatrixLinearNs806.MatrixLinearNs160.mvpoly_poly_coeff_ne_zero_lem_2 p) b
  rw [MatrixLinearNs806.MatrixLinearNs946] at p
  generalize submoduleDef_248 t = t at *
  obtain ⟨𝔱, e, h_step_hyp_8114⟩ : ∃ 𝔱 : MatrixLinearNs1520 D.n, 𝔱 = LinearMap.ker (ad D.L ℚ t).mulVecLin ∧ ∀ a, a ∈ 𝔱 ↔ ad D.L ℚ t *ᵥ a = 0 := ⟨_, rfl, fun _ => Iff.rfl⟩
  have A (a) : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (IsNormLePred22 a) := val_eq_lem_8 (Rat.castHom ℂ) a
  have tt : t ∈ 𝔱 := (h_step_hyp_8114 t).2 (matrix_linear_eq_zero_lem_986 t)
  have hd (a) (q : a ∈ 𝔱) : MatrixLinearNs806.CoreArithmeticNs3214 D x a := p.2 a (k a ((h_step_hyp_8114 a).1 q)) (by rw [matrix_eq_lem_1910, (h_step_hyp_8114 a).1 q, neg_zero])
  have matrix_linear_ne_zero_lem_350 (s) : s ∈ core_arithmetic_le_lem 𝔱 ↔ ad D.L ℂ (IsNormLePred22 t) *ᵥ s = 0 := ⟨fun q => submodule_le_lem_38 (V := LinearMap.ker (ad D.L ℂ (IsNormLePred22 t)).mulVecLin) (fun a q =>
    show ad D.L ℂ (IsNormLePred22 t) *ᵥ IsNormLePred22 a = 0 by rw [← val_eq_lem_8, ← matrix_linear_eq_lem_120, (h_step_hyp_8114 a).1 q, artin_galois_eq_zero_lem]) q, fun q => convex_measure_iff_lem_52.2 fun φ => (h_step_hyp_8114 _).2 (funext fun i => by
      simpa [← A, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun q i))⟩
  have dg (a) (q : a ∈ 𝔱) := matrix_linear_eq_zero_of_det_lem (B := ad D.L ℂ (IsNormLePred22 a)) fun M z => ex m.1 (hd a q) (A a) fun μ _ _ v w => (z μ v w).trans (zero_mulVec v).symm
  have cm (a) (q : a ∈ 𝔱) : ad D.L ℂ (IsNormLePred22 t) * ad D.L ℂ (IsNormLePred22 a) = ad D.L ℂ (IsNormLePred22 a) * ad D.L ℂ (IsNormLePred22 t) :=
    sub_eq_zero.1 (by rw [← matrix_linear_eq_lem_4996, (matrix_linear_ne_zero_lem_350 _).1 (submodule_iff_lem_192.2 q), sum_eq_zero_lem_176])
  have on (a) (q : a ∈ 𝔱) := mvpoly_poly_eq_lem (cm a q) fun s => by
    rw [← matrix_linear_eq_zero_lem_1314, ← matrix_linear_eq_lem_7480, show IsNormLePred22 t + (s : ℂ) • IsNormLePred22 a = IsNormLePred22 (t + s • a) from funext fun i => by simp]
    exact l _ (add_mem p.1 (U.smul_mem s (k a ((h_step_hyp_8114 a).1 q))))
  have matrixLinearDef_184 (a) (q : a ∈ 𝔱) : ∀ s ∈ core_arithmetic_le_lem 𝔱, ad D.L ℂ (IsNormLePred22 a) *ᵥ s = 0 := dg a q _ (fun s w => (matrix_linear_ne_zero_lem_350 _).2 (by
      rw [mulVec_mulVec, cm a q, ← mulVec_mulVec, (matrix_linear_ne_zero_lem_350 s).1 w, mulVec_zero])) fun ν v w z r => by
    by_cases a0 : IsNormLePred22 a = 0
    · rw [a0, sum_eq_zero_lem_176, zero_mulVec] at r; exact (smul_eq_zero_iff_left z).1 r.symm
    · exact congrArg Prod.snd (on a q (x₁ := (0, ν)) (x₂ := (0, 0)) ⟨v, z, ((matrix_linear_ne_zero_lem_350 v).1 w).trans (zero_smul ℂ v).symm, r⟩
        ⟨_, a0, ((matrix_linear_ne_zero_lem_350 _).1 (submodule_iff_lem_192.2 q)).trans (zero_smul ℂ _).symm, (matrix_linear_eq_zero_lem_986 _).trans (zero_smul ℂ _).symm⟩ rfl)
  obtain ⟨R⟩ := polynomial_rings_eq_lem_3886 _ D.L ℂ (core_arithmetic_le_lem 𝔱) ⟨_, D.mem⟩ (fun s w => submodule_le_lem_38 (V := LinearMap.ker (ad D.L ℂ s).mulVecLin) fun a q =>
    show ad D.L ℂ s *ᵥ IsNormLePred22 a = 0 by rw [matrix_eq_lem_1910, matrixLinearDef_184 a q s w, neg_zero]) fun s w => (matrix_linear_ne_zero_lem_350 s).2 (dg t tt ((core_arithmetic_le_lem 𝔱).comap (ad D.L ℂ (IsNormLePred22 t)).mulVecLin)
      (fun u r => show ad D.L ℂ (IsNormLePred22 t) *ᵥ ad D.L ℂ (IsNormLePred22 t) *ᵥ u ∈ core_arithmetic_le_lem 𝔱 by rw [(matrix_linear_ne_zero_lem_350 (ad D.L ℂ (IsNormLePred22 t) *ᵥ u)).1 r]; exact zero_mem _) (fun ν v r z q => by
        have := (matrix_linear_ne_zero_lem_350 (ad D.L ℂ (IsNormLePred22 t) *ᵥ v)).1 r
        rw [q, mulVec_smul, q, smul_smul] at this
        exact mul_self_eq_zero.1 ((smul_eq_zero_iff_left z).1 this)) s
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w _) (submodule_iff_lem_192.2 tt)))
  have complexAnalyticDef_58 (a) (q : a ∈ 𝔱) (j) := ((R.norm_le_of_matrix_abs_lem_2 _ (submodule_iff_lem_192.2 q)).2 j).1
  have bi : Function.Injective fun o : Option (Fin R.m) => aeval (o.elim 0 (R.α · (IsNormLePred22 t))) P := by
    have z (j) : R.α j (IsNormLePred22 t) ≠ 0 := fun z => (R.matrix_linear_iff_of_submodule_lem_24 j).1 ((R.matrix_linear_iff_of_submodule_lem_24 j).2.1.symm.trans ((R.matrix_linear_iff_of_submodule_lem_24 j).2.2.2 _ ((matrix_linear_ne_zero_lem_350 _).2 (by
      rw [complexAnalyticDef_58 t tt, z, zero_smul]))))
    have s (o : Option (Fin R.m)) : o.elim 0 (R.α · (IsNormLePred22 t)) ∈ IsMultiplicativeSpectrumPoint ((ad D.L ℚ t).map (Rat.cast : ℚ → ℂ)) := by
      cases o with
      | none => exact .inl rfl
      | some j => exact .inr ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 j).1, .inl (A t ▸ complexAnalyticDef_58 t tt j)⟩
    rintro (_ | i) (_ | j) q <;> replace q := polynomial_rings_le_lem_1756 (s _) (s _) q
    exacts [rfl, absurd q.symm (z j), absurd q (z i), congrArg some (R.inj i j (submodule_le_lem_38 (V := LinearMap.eqLocus (R.α i) (R.α j)) fun a w =>
      congrArg Prod.snd (on a w (x₁ := (_, _)) (x₂ := (_, _)) ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 i).1, complexAnalyticDef_58 t tt i, complexAnalyticDef_58 a w i⟩ ⟨_, (R.matrix_linear_iff_of_submodule_lem_24 j).1, complexAnalyticDef_58 t tt j, complexAnalyticDef_58 a w j⟩ q)))]
  have d0 (s) (w : s ∈ core_arithmetic_le_lem 𝔱) := MatrixLinearNs806.LinearRecurrenceNs98.ev (A := ad D.L ℚ t) (μ := 0) (A t ▸ ((matrix_linear_ne_zero_lem_350 s).1 w).trans (zero_smul ℂ s).symm) P
  have d1 (j) := MatrixLinearNs806.LinearRecurrenceNs98.ev (A := ad D.L ℚ t) (A t ▸ complexAnalyticDef_58 t tt j) P
  generalize aeval (ad D.L ℚ t) P = δ at *
  have IsMvpolyPolyCoeffNeZeroPred {μ : ℂ} {v} (z : v ≠ 0) (q : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : aeval μ (minpoly ℚ δ) = 0 := by
    have := MatrixLinearNs806.LinearRecurrenceNs98.ev q (minpoly ℚ δ)
    rw [minpoly.aeval, Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at this
    exact (smul_eq_zero_iff_left z).1 this.symm
  have us : U ≤ coreArithmeticDef_62 D U := fun a q => Submodule.subset_span ⟨1, fun z => Commute.one_left _, a, q, (one_mulVec a).symm⟩
  have h_mem_hyp_1832 : 𝔱 ≤ U := fun a q => k a ((h_step_hyp_8114 a).1 q)
  refine ⟨x, 𝔱, δ, ⟨⟨⟨m.1, e ▸ MatrixLinearNs826.ArtinGaloisNs2478.card_eq_lem_12.1, e ▸ MatrixLinearNs826.ArtinGaloisNs2478.card_eq_lem_12.2 x (hd t tt)⟩, le_antisymm (fun a q => (h_step_hyp_8114 a).2 (matrix_linear_iff_lem_1120.1 q t tt))
    fun a q => matrix_linear_iff_lem_1120.2 fun s w => artin_galois_mem_lem_416 (Rat.castHom ℂ) (by rw [matrix_linear_eq_lem_120, val_eq_lem_8, matrixLinearDef_184 s w _ (submodule_iff_lem_192.2 q), artin_galois_eq_zero_lem]), fun a => ⟨fun q =>
      artin_galois_mem_lem_416 (Rat.castHom ℂ) ((matrix_linear_eq_lem_120 _ _ _).trans ((d0 _ (submodule_iff_lem_192.2 q)).trans (by rw [polynomial_rings_le_lem_1608, one_smul]))), fun q => submodule_iff_lem_192.1 (convex_measure_le_lem_1734 R le_rfl fun j =>
        .inl ?_)⟩⟩, ⟨polynomial_rings_not_lem_24, ⟨N, CoreArithmeticNs2568.MatrixLinearNs1282.tensorPower le_rfl n1, convexMeasureDef_106⟩, sum_exists_lem_6 fun r q => CoreArithmeticNs2568.MatrixLinearNs1282.matrix_iff_lem_90 (Rat.castHom ℂ) ?_, (artinGaloisDef_56 R).trans (Nat.add_le_add_right ?_ _)⟩,
    ⟨m.1, matrix_linear_iff_lem_238.2 us m.2⟩, h_mem_hyp_1832.trans (us.trans le_sup_left)⟩, h_mem_hyp_1832⟩
  · have s : R.π j * δ.map (Rat.cast : ℚ → ℂ) = aeval (R.α j (IsNormLePred22 t)) P • R.π j := matrix_linear_eq_lem_12932 R (fun s w => by
      rw [← mulVec_mulVec, d0 s w, mulVec_smul, smul_mulVec, (R.matrix_linear_iff_of_submodule_lem_24 j).2.2.2 s w, smul_zero, smul_zero]) fun i => by
        rw [← mulVec_mulVec, d1, mulVec_smul, smul_mulVec]
        by_cases w : j = i
        · rw [w]
        · rw [(R.matrix_linear_iff_of_submodule_lem_24 i).2.2.1 j w, smul_zero, smul_zero]
    have := congrArg (R.π j *ᵥ Rat.castHom ℂ ∘ ·) q
    simp only [matrix_linear_eq_lem_120, mulVec_mulVec] at this
    rw [Rat.coe_castHom, s, smul_mulVec] at this
    exact by_contra fun z => Option.some_ne_none j (bi ((smul_left_injective ℂ z (this.trans (one_smul _ _).symm)).trans polynomial_rings_le_lem_1608.symm))
  · have w {μ : ℂ} {v} (s : δ.map (Rat.cast : ℚ → ℂ) *ᵥ v = μ • v) : (aeval δ r).map (Rat.cast : ℚ → ℂ) *ᵥ v = (0 : CoreArithmeticNs1920 D.n ℂ) *ᵥ v := by
      rw [MatrixLinearNs806.LinearRecurrenceNs98.ev s, zero_mulVec]; exact smul_eq_zero.2 (or_iff_not_imp_right.2 fun z => q _ (IsMvpolyPolyCoeffNeZeroPred z s))
    rw [CoreArithmeticNs2568.MatrixLinearNs1282.matrix_abs_lt_lem_2]
    exact matrix_linear_eq_lem_12932 R (fun s u => w (d0 s u)) fun j => w (d1 j)
  · refine (Nat.eq_zero_or_pos _).elim (fun z => z.trans_le (Nat.zero_le _)) fun z => Nat.le_sub_one_of_lt ?_
    simpa using deg_ne_lem (minpoly.ne_zero_of_finite ℚ δ) bi fun o => by
      cases o with
      | none => exact IsMvpolyPolyCoeffNeZeroPred (fun q => by simpa [q, (R.co _).2.1] using ((R.co ⟨0, z⟩).2.2 ⟨0, z⟩).1) (d0 _ (R.co ⟨0, z⟩).1)
      | some j => exact IsMvpolyPolyCoeffNeZeroPred (R.matrix_linear_iff_of_submodule_lem_24 j).1 (d1 j)
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1756
