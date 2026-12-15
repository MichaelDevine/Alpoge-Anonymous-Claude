import Proofs.PolynomialRings.PolynomialRingsNs2200ConvexMeasureMem
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CoreArithmetic.CoreArithmeticNs3620MatrixLinearNs62
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticNe
import Proofs.ComplexAnalytic.KAbsNeZero

namespace CoreArithmeticNs3620

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n n' ι : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] [Fintype ι] {M : AlgClosureLoc10}
  [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n)}
  {θ' : PolynomialRingsStruct384 n' → AlgebraicNumbers} {Φ' : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n' ⧸ PolynomialRingsNs410.MatrixLinearNs2444 n')} {e : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {c c' : ℂ} {φ : ι → PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n'} {N : ℕ}

omit [Fintype n] [DecidableEq n] in
theorem combinatorics_graph_exists_lem_78 (k : ℕ) (a : PolynomialRingsStruct384 n) : linear_recurrence_eq_of_computable_lem (k • a) = (k : ℝ) • linear_recurrence_eq_of_computable_lem a := by ext <;> simp [linear_recurrence_eq_of_computable_lem]

omit [DecidableEq n'] [Fintype n'] in
theorem combinatorics_graph_eq_lem_60 (φ : PolynomialRingsStruct384 n →ₗ[ℚ] PolynomialRingsStruct384 n') : ∃ T : V n →L[ℝ] V n', ∀ a, T (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ a) := by
  let b := (Pi.basisFun ℝ n).prod (Pi.basisFun ℝ n)
  let b' := (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)
  let T := LinearMap.toContinuousLinearMap (b.constr ℝ fun i => linear_recurrence_eq_of_computable_lem (φ (b' i)))
  exact ⟨T, LinearMap.congr_fun (b'.ext (f₁ := (T.toLinearMap.restrictScalars ℚ).comp
    (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658).toRatLinearMap)
    (f₂ := (AddMonoidHom.mk' linear_recurrence_eq_of_computable_lem core_arithmetic_lt_lem_658).toRatLinearMap.comp φ) fun i => by
      have : linear_recurrence_eq_of_computable_lem (b' i) = b i := by
        rcases i with i | i <;> ext j <;> simp [linear_recurrence_eq_of_computable_lem, b, b', Pi.single_apply, apply_ite]
      change b.constr ℝ _ (linear_recurrence_eq_of_computable_lem (b' i)) = _
      rw [this, b.constr_basis]
      rfl)⟩

theorem combinatorics_graph_eq_lem_898 (h : MatrixLinearNs1282 Ω) (l : (n → ℤ) × (n → ℤ)) : mvpoly_poly_eq_lem_4 1 ((2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) (CoreArithmeticNs1748 Ω) = CoreArithmeticNs1748 Ω := by
  have := h.complex_analytic_eq_lem_544 ((2 : ℤ) • l)
  rw [PolynomialRingsNs1402.matrix_linear_eq_zero_lem_1018, Int.cast_ofNat] at this
  rw [this, Prod.smul_fst, smul_dotProduct, smul_eq_mul, _root_.zpow_mul]
  simp

theorem combinatorics_graph_eq_lem_1412 (h : MatrixLinearNs1282 Ω) {u l : PolynomialRingsStruct384 n} (hu : 2 • u ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) (hl : l ∈ PolynomialRingsNs410.MatrixLinearNs2444 n) :
    mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (2 • l)) (mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem u) (CoreArithmeticNs1748 Ω)) = mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem u) (CoreArithmeticNs1748 Ω) := by
  obtain ⟨z, hz⟩ := PolynomialRingsNs2200.polynomial_rings_eq_lem_4696 hu hl
  obtain ⟨x, hx⟩ := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.1 hl
  have := core_arithmetic_eq_of_matrix_lem_796 1 (linear_recurrence_eq_of_computable_lem u) (linear_recurrence_eq_of_computable_lem (2 • l)) (CoreArithmeticNs1748 Ω)
  rw [combinatorics_graph_exists_lem_78 2 l, hx, Nat.cast_ofNat, combinatorics_graph_eq_lem_898 h] at this
  rw [core_arithmetic_eq_of_matrix_lem_796, combinatorics_graph_exists_lem_78 2 l, hx, Nat.cast_ofNat, this, add_comm, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214 (linear_recurrence_eq_of_computable_lem u)]
  congr 1
  refine PolynomialRingsNs1402.complex_analytic_exists_lem_2 z ?_
  rw [← hx, PolynomialRingsNs1402.matrix_linear_eq_lem_5380, PolynomialRingsNs1402.matrix_linear_eq_zero_lem_214, ← Rat.cast_intCast (α := ℂ), ← hz, ← Complex.ofReal_ratCast,
    ← core_arithmetic_eq_lem_3842, combinatorics_graph_exists_lem_78, PolynomialRingsNs1402.matrix_linear_eq_lem_5380]
  push_cast
  ring

theorem prod_mem_lem_192 (h : MatrixLinearNs62 Ω Ω' φ N) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (h_step_hyp_31450 : MatrixLinearNs1282 Ω') : ∃ T : ι → V n → V n',
    (∀ i a, T i (linear_recurrence_eq_of_computable_lem a) = linear_recurrence_eq_of_computable_lem (φ i a)) ∧ ∀ u : ι → PolynomialRingsStruct384 n', (∀ i, 2 • u i ∈ PolynomialRingsNs410.MatrixLinearNs2444 n') →
      ComplexAnalyticNs154 Ω 1 (fun a => ∏ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (u i)) (CoreArithmeticNs1748 Ω') (T i a)) ∧ ∀ l, mvpoly_poly_eq_lem_4 1 (((2 * N : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l)
        (fun a => ∏ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (u i)) (CoreArithmeticNs1748 Ω') (T i a)) = fun a => ∏ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (u i)) (CoreArithmeticNs1748 Ω') (T i a) := by
  choose T hT using fun i => combinatorics_graph_eq_lem_60 (φ i)
  choose A hA using h.lin
  have s : ∀ x y, ∑ i, sym (T i x) (T i y) = sym x y := fun x y => core_arithmetic_exists_lem_1374.induction_on₂
    (p := fun x y => ∑ i, sym (T i x) (T i y) = sym x y)
    (isClosed_eq (by unfold sym; fun_prop) (by unfold sym; fun_prop)) (fun a b => by
      simp only [hT, core_arithmetic_eq_lem_3842]
      exact_mod_cast h.sum a b) x y
  refine ⟨fun i => T i, hT, fun u hu => ⟨ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem h_step_hyp_61992 (l := fun _ => 1) (fun _ => h_step_hyp_31450)
    (fun _ => h_step_hyp_31450.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h_step_hyp_31450 _) (fun i => (T i).toLinearMap) A (fun i x => core_arithmetic_exists_lem_1374.induction_on
      (p := fun x => convex_measure_exists_lem_240 Ω' (T i x) = A i *ᵥ convex_measure_exists_lem_240 Ω x) x
      (isClosed_eq (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop) (by unfold convex_measure_exists_lem_240 artinGaloisDef_132; fun_prop)) fun a => by
        rw [hT, hA]) (by simpa using s), fun l => funext fun x => ?_⟩⟩
  obtain ⟨w, hw⟩ := CoreArithmeticNs2794.core_arithmetic_exists_lem_1158 (PolynomialRingsNs1402.matrix_linear_eq_lem_1662 l)
  have abelianHeightsDef_260 := CoreArithmeticNs2794.core_arithmetic_iff_lem_564.2 ⟨l, hw⟩
  rw [mvpoly_poly_eq_lem_4, ← s, ← hw, ← combinatorics_graph_exists_lem_78, Complex.ofReal_sum, Finset.mul_sum,
    show ∀ f : ι → ℂ, ex (∑ i, f i) = ∏ i, ex (f i) from fun f => by
      rw [ex, Finset.mul_sum, Complex.exp_sum]; rfl, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  beta_reduce
  rw [map_add, hT, map_nsmul, mul_smul]
  exact congrFun (combinatorics_graph_eq_lem_1412 h_step_hyp_31450 (hu i) (h.den i w abelianHeightsDef_260)) _

noncomputable def combinatoricsGraphDef_528 (E : ℚ → AlgebraicNumbers) (θ : PolynomialRingsStruct384 n → AlgebraicNumbers) (b a : PolynomialRingsStruct384 n) : AlgebraicNumbers := E (IsMatrixSumEqPred2 b a) * θ (a + b)

omit [DecidableEq n] in
theorem combinatorics_graph_eq_lem_4778 (k : MatrixLinearNs1644 e Ω c E θ) (b a : PolynomialRingsStruct384 n) :
    mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem b) (CoreArithmeticNs1748 Ω) (linear_recurrence_eq_of_computable_lem a) = c * e (combinatoricsGraphDef_528 E θ b a) := by
  rw [mvpoly_poly_eq_lem_4, ← core_arithmetic_lt_lem_658, k.mvpolyPolyDef_720, combinatoricsGraphDef_528, map_mul, k.ex, core_arithmetic_eq_lem_3842, Complex.ofReal_one, one_mul,
    Complex.ofReal_ratCast, mul_left_comm]

omit [Fintype n] [DecidableEq n] in
theorem combinatorics_graph_lt_lem_598 {m : ℕ} (b : MatrixLinearNs1568 n m) : linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b) = IsConvexMeasureExistsPred2 b := by ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomialRingsDef_1072, IsConvexMeasureExistsPred2]

theorem combinatorics_graph_eq_lem_3456 (k : MatrixLinearNs1644 e Ω c E θ) (a : PolynomialRingsStruct384 n) (b : MatrixLinearNs1568 n 2) :
    CoreArithmeticNs1168.K.suppCoeffDef 2 Ω (linear_recurrence_eq_of_computable_lem ((2 : ℚ)⁻¹ • a)) b = c * e (combinatoricsGraphDef_528 E θ (polynomialRingsDef_1072 b) a) := by
  rw [CoreArithmeticNs1168.K.suppCoeffDef, ← combinatorics_graph_exists_lem_78, ← combinatorics_graph_lt_lem_598, combinatorics_graph_eq_lem_4778 k, two_nsmul, ← add_smul]
  norm_num

theorem sum_exists_lem_110 (k : MatrixLinearNs1644 e Ω c E θ) (a : PolynomialRingsStruct384 n) : ∃ b : MatrixLinearNs1568 n 2, c * e (combinatoricsGraphDef_528 E θ (polynomialRingsDef_1072 b) a) ≠ 0 :=
  (Function.ne_iff.1 (k.sg.abelian_heights_ne_zero_lem_360 even_two two_ne_zero _)).imp fun b h => combinatorics_graph_eq_lem_3456 k a b ▸ h

theorem MatrixLinearNs62.card_le_lem_14 (h : MatrixLinearNs62 Ω Ω' φ N) (h_step_hyp_61992 : MatrixLinearNs1282 Ω) (k' : MatrixLinearNs1644 e Ω' c' E θ') :
    ∃ (y : PolynomialRingsStruct384 n) (u : PolynomialRingsStruct384 n') (d : ℂ), (2 * N) • y ∈ PolynomialRingsNs410.MatrixLinearNs2444 n ∧ 2 • u ∈ PolynomialRingsNs410.MatrixLinearNs2444 n' ∧
      ∀ a, CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) = d * e (∑ b : MatrixLinearNs1568 n (2 * N),
        let x := (2 * N) • polynomialRingsDef_1072 b
        E (x.1 ⬝ᵥ x.2 + IsMatrixSumEqPred2 x a + IsMatrixSumEqPred2 y (a + x)) *
          ∏ i, E (IsMatrixSumEqPred2 u (φ i (a + x + y))) * θ' (φ i (a + x + y) + u)) := by
  have N2 : 2 * N ≠ 0 := mul_ne_zero two_ne_zero h.ne
  have := NeZero.mk N2
  obtain ⟨T, t1, t2⟩ := prod_mem_lem_192 h h_step_hyp_61992 k'.sg
  obtain ⟨β, hβ⟩ := sum_exists_lem_110 k' 0
  obtain ⟨s1, s2⟩ := t2 (fun _ => polynomialRingsDef_1072 β) fun i => PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 two_ne_zero _
  have v : ∀ a, ∏ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 β)) (CoreArithmeticNs1748 Ω') (T i (linear_recurrence_eq_of_computable_lem a)) =
      c' ^ Fintype.card ι * e (∏ i, combinatoricsGraphDef_528 E θ' (polynomialRingsDef_1072 β) (φ i a)) := fun a => by
    simp only [t1, combinatorics_graph_eq_lem_4778 k', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, map_prod]
  generalize hF : (fun a => ∏ i, mvpoly_poly_eq_lem_4 1 (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 β)) (CoreArithmeticNs1748 Ω') (T i a)) = F at s1 s2
  replace v : ∀ a, F (linear_recurrence_eq_of_computable_lem a) = _ := fun a => (congrFun hF _).symm.trans (v a)
  choose κ hκ using PolynomialRingsNs1402.matrix_linear_eq_lem_6592 h_step_hyp_61992 (even_two_mul N) s1 s2
  obtain ⟨b, hb⟩ : ∃ b, κ b ≠ 0 := by
    by_contra! z
    have := congrFun (PolynomialRingsNs1402.card_eq_zero_of_sum_lem (m := 2 * N) (F := F)) (linear_recurrence_eq_of_computable_lem 0)
    simp only [hκ, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, v, map_zero,
      Finset.prod_const, Finset.card_univ, map_pow, ← mul_pow] at this
    exact smul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (pow_ne_zero _ hβ) this.symm
  refine ⟨-polynomialRingsDef_1072 b, polynomialRingsDef_1072 β, c' ^ Fintype.card ι / κ b, by
    rw [smul_neg]; exact neg_mem (PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 N2 b), PolynomialRingsNs2200.polynomial_rings_ne_zero_lem_242 two_ne_zero _, fun a => ?_⟩
  have p := congrFun (hκ b) (linear_recurrence_eq_of_computable_lem (a - polynomialRingsDef_1072 b))
  rw [Pi.smul_apply, mvpoly_poly_eq_lem_4, ← combinatorics_graph_lt_lem_598, ← core_arithmetic_lt_lem_658, sub_add_cancel, core_arithmetic_eq_lem_3842, smul_eq_mul, PolynomialRingsNs1402.P,
    Finset.sum_apply] at p
  rw [div_mul_eq_mul_div, eq_div_iff hb, mul_comm, map_sum, Finset.mul_sum]
  refine mul_left_cancel₀ (PolynomialRingsNs1402.torus_fourier_ne_zero_lem_4 _) ((mul_left_comm _ _ _).trans (p.symm.trans ?_))
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e₁ : polynomial_rings_ne_zero_of_matrix_abs_lem (PolynomialRingsNs1402.up x) = linear_recurrence_eq_of_computable_lem ((2 * N) • polynomialRingsDef_1072 x) := by
    rw [combinatorics_graph_exists_lem_78, combinatorics_graph_lt_lem_598, PolynomialRingsNs1402.witt_eq_of_prime_lem_20, smul_inv_smul₀ (Nat.cast_ne_zero.2 N2)]
  have e₂ : (((PolynomialRingsNs1402.up x).1 ⬝ᵥ (PolynomialRingsNs1402.up x).2 : ℤ) : ℂ) =
      (((2 * N) • polynomialRingsDef_1072 x).1 ⬝ᵥ ((2 * N) • polynomialRingsDef_1072 x).2 : ℚ) := by
    have : ((2 * N : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 N2
    rw [show (2 * N) • polynomialRingsDef_1072 x = (fun i => (x.1 i : ℚ), fun i => (x.2 i : ℚ)) from Prod.ext
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))
      (funext fun i => (nsmul_eq_mul _ _).trans (mul_div_cancel₀ _ this))]
    simp [PolynomialRingsNs1402.up, dotProduct]
  simp only [Pi.smul_apply, PolynomialRingsNs1402.S, mvpoly_poly_eq_lem_4, smul_eq_mul, e₁, e₂, ← combinatorics_graph_lt_lem_598, ← core_arithmetic_lt_lem_658, core_arithmetic_eq_lem_3842, v]
  generalize (2 * N) • polynomialRingsDef_1072 x = w, polynomialRingsDef_1072 b = y
  rw [map_mul e (E _), k'.ex, show a - y + w = a + w + -y by abel, ← mul_assoc, ← mul_assoc,
    ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, ← PolynomialRingsNs1402.artin_galois_eq_lem_10166, mul_left_comm (c' ^ _), ← mul_assoc (ex _) (ex _), ← PolynomialRingsNs1402.artin_galois_eq_lem_10166]
  congr 2
  simp only [IsMatrixSumEqPred2, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
    dotProduct_add, dotProduct_sub, sub_dotProduct, add_dotProduct, neg_dotProduct, dotProduct_comm y.2, dotProduct_comm w.2,
    dotProduct_neg]
  push_cast
  ring

end CoreArithmeticNs3620
