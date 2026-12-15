import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.SchemesCurves.TSchemesCurvesEq
import Proofs.ComplexAnalytic.MatrixLinearNs718ComplexAnalyticIff

set_option linter.unusedSectionVars false
open Module Matrix CoreArithmeticNs1168.K PolynomialRingsNs410 ArtinGaloisNs790
noncomputable section
namespace CoreArithmeticNs1650.K.MatrixLinearNs718

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem complex_analytic_eq_lem_914 (s : MatrixLinearNs1282 Ω) (c : ℂ) : CombinatoricsGraphNs470 (fun t : ℚ => ex t) fun a => c * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) := by
  have t := polynomial_rings_eq_lem_4538 s (r := 2) two_ne_zero
  have k : ∀ a : Fin 4 → PolynomialRingsStruct384 (Fin g),
      2 ^ Fintype.card (Fin g) * ∏ i, c * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i - (2 : ℚ)⁻¹ • ∑ j, a j)) =
      ∑ b : MatrixLinearNs1568 (Fin g) 2, ex (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j) : ℚ) * ∏ i, c * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem (a i + polynomialRingsDef_1072 b)) := fun a => by
    have e : 2 • (2 : ℚ)⁻¹ • ∑ j, a j = ∑ j, a j := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
    have := SchemesCurvesNs286.T.prod_prop_of_matrix_card_lem_2 s (r := 2) (m := 4) two_ne_zero (fun _ => 1)
      (by simp) (fun _ => by simp) a ((2 : ℚ)⁻¹ • ∑ j, a j)
      (by simp only [SchemesCurvesNs286.T.schemes_curves_eq_lem_2546, e])
    simp only [SchemesCurvesNs286.T.schemes_curves_eq_lem_2546, e, Nat.cast_ofNat] at this
    simp only [Finset.prod_mul_distrib, Finset.prod_const, mul_left_comm _ (c ^ _),
      ← Finset.mul_sum, this]
  refine ⟨⟨t.add, t.one, fun a => congrArg _ (t.even a), fun a l h => ?_, 0, fun a => ?_⟩, k⟩
  · exact (congrArg _ (t.convex_measure_exists_lem_240 a l h)).trans (mul_left_comm _ _ _)
  · simpa only [Pi.zero_apply, zero_add, Nat.cast_ofNat] using k a

theorem complex_analytic_eq_lem_750 (s : MatrixLinearNs1282 Ω) {c : ℂ} (h : c ≠ 0) : CombinatoricsGraphNs422 2 fun a => c * CoreArithmeticNs1748 Ω (linear_recurrence_eq_of_computable_lem a) := fun a => by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (s.abelian_heights_ne_zero_lem_360 even_two two_ne_zero ((2 : ℝ)⁻¹ • linear_recurrence_eq_of_computable_lem a))
  refine ⟨polynomialRingsDef_1072 b, complex_analytic_iff_lem_32.2 ⟨(fun i => (b.1 i : ℕ), fun i => (b.2 i : ℕ)), ?_⟩, mul_ne_zero h ?_⟩
  · ext i <;> simp [polynomialRingsDef_1072, IsComplexAnalyticIffPred8] <;> ring
  · rw [CoreArithmeticNs1168.K.suppCoeffDef, mvpoly_poly_eq_lem_4, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    rw [complex_analytic_lt_lem_44, complex_analytic_lt_lem_6]
    exact right_ne_zero_of_mul hb

theorem cont_has_deriv_eq_of_diff_matrix_lem_2 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix (Fin g) (Fin g) ℂ}
    (hW : ∀ i j, Differentiable ℂ fun u => W u i j) (h : ∀ u ∈ U, MatrixLinearNs1282 (W u)) {τ : ℂ} (hτ : τ ∈ U) :
    ∃ D : V (Fin g) → ℂ, Continuous D ∧ ∀ a, HasDerivAt (fun u => CoreArithmeticNs1748 (W u) a) (D a) τ := by
  let Φ : ℂ × (Fin g → ℂ) × (Fin g → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixLinearDef_20 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((Fin g → ℂ) × (Fin g → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 i j)
      (U ×ˢ Set.univ) := ((hW i j).comp differentiable_fst).differentiableOn
  have matrix_linear_mem_lem_1776 : DifferentiableOn ℂ (fun z : ℂ × (Fin g → ℂ) × (Fin g → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_prop_of_diff_on_diff_lem_2 o (diff_eq_lem_84.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 matrix_linear_mem_lem_1776 j)))).mul (analytic_eq_of_diff_on_diff_lem_6 o w matrix_linear_mem_lem_1776 fun z hz => h _ hz.1)
  exact ⟨fun a => fderiv ℂ Φ (τ, artinGaloisDef_132 a.1, artinGaloisDef_132 a.2) (1, 0), (TorusFourierNs4.cont_deriv_eq_of_analytic_lem_2 matrix_linear_eq_lem_6810).comp_continuous
    (f := fun a : V (Fin g) => (τ, artinGaloisDef_132 a.1, artinGaloisDef_132 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩,
    fun a => TorusFourierNs4.has_deriv_deriv_eq_of_analytic_lem_2 matrix_linear_eq_lem_6810 hτ (artinGaloisDef_132 a.1, artinGaloisDef_132 a.2)⟩

theorem deriv_inj_prop_lem_2 (d : 4 ∣ r) (z : r ≠ 0) {u : PolynomialRingsNs8 g} (s : MatrixLinearNs1282 (matrix_linear_le_lem_2338 u)) :
    Function.Injective (fderiv ℂ (combinatoricsGraphDef_36 r) u) := by
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  let W : ℂ → Matrix (Fin g) (Fin g) ℂ := fun x => matrix_linear_le_lem_2338 (u + x • t)
  have CoreArithmeticNs2152 : W 0 = matrix_linear_le_lem_2338 u := by simp [W]
  have matrixLinearDef_622 (i j) (x : ℂ) : HasDerivAt (fun x => W x i j) (t.2 s(i, j)) x := by
    simpa [W, matrix_linear_le_lem_2338] using ((hasDerivAt_id x).mul_const (t.2 s(i, j))).const_add (u.2 s(i, j))
  have hW (i j) : Differentiable ℂ fun x => W x i j := fun x => (matrixLinearDef_622 i j x).differentiableAt
  have o : IsOpen {x : ℂ | MatrixLinearNs1282 (W x)} :=
    abs_nonempty_lem_2.1.preimage (f := fun x : ℂ => u + x • t) (by fun_prop)
  have m : (0 : ℂ) ∈ {x : ℂ | MatrixLinearNs1282 (W x)} := show MatrixLinearNs1282 (W 0) from CoreArithmeticNs2152 ▸ s
  obtain ⟨D, c, hD⟩ := cont_has_deriv_eq_of_diff_matrix_lem_2 o hW (fun _ => id) m
  have prop_fld_2294 (a) : HasDerivAt (fun x : ℂ => Complex.exp (u.1 + x * t.1) * CoreArithmeticNs1748 (W x) a)
      (Complex.exp u.1 * (t.1 * CoreArithmeticNs1748 (matrix_linear_le_lem_2338 u) a + D a)) 0 := by
    refine ((((hasDerivAt_id (0 : ℂ)).mul_const t.1).const_add u.1).cexp.fun_mul (hD a)).congr_deriv ?_
    simp only [id, zero_mul, add_zero, CoreArithmeticNs2152]
    ring
  have l : HasDerivAt (fun x : ℂ => combinatoricsGraphDef_36 r (u + x • t)) 0 0 :=
    ht ▸ (diff_analytic_abs_eq_lem u s).differentiableAt.hasFDerivAt.hasLineDerivAt t
  have k := deriv_eq_zero_of_diff_lem (θ := fun x a => Complex.exp (u.1 + x * t.1) * CoreArithmeticNs1748 (W x) (linear_recurrence_eq_of_computable_lem a))
    (Filter.mem_of_superset (o.mem_nhds m) fun x hx => complex_analytic_eq_lem_914 hx _)
    (complex_analytic_eq_lem_750 m (Complex.exp_ne_zero _)) (fun a => (prop_fld_2294 _).differentiableAt) fun a ha => by
      obtain ⟨q, rfl⟩ := d
      obtain ⟨b, y, rfl⟩ := complex_analytic_exists_lem_42 z (b := a) (by rw [mul_comm, mul_smul]; exact nsmul_mem ha _)
      have := (hasDerivAt_pi.1 l b).const_mul (ex ((y.1 ⬝ᵥ y.2 : ℤ) - sym (polynomial_rings_ne_zero_of_matrix_abs_lem y) (linear_recurrence_eq_of_computable_lem (polynomialRingsDef_1072 b))))
      rw [Pi.zero_apply, mul_zero] at this
      refine (this.congr_of_eventuallyEq (Filter.mem_of_superset (o.mem_nhds m) fun x hx => ?_)).deriv
      simp only [Set.mem_ofPred_eq]
      rw [complex_analytic_lt_lem_44, complex_analytic_lt_lem_48, complex_analytic_eq_lem_16 hx, mul_left_comm]
      rfl
  have e : (fun a => t.1 * CoreArithmeticNs1748 (matrix_linear_le_lem_2338 u) a + D a) = fun _ => 0 :=
    Continuous.ext_on (abs_exists_lem_124 le_rfl) ((s.artin_galois_prop_lem_1672.cont_eq_lem_16.const_mul _).add c) continuous_const (by
      rintro _ ⟨a, ha, rfl⟩
      exact (mul_eq_zero.1 ((prop_fld_2294 _).deriv.symm.trans (k a ha))).resolve_left (Complex.exp_ne_zero _))
  have t2 : t.2 = 0 := funext fun i => Sym2.inductionOn i fun i j => (matrixLinearDef_622 i j 0).deriv.symm.trans
    (deriv_eq_zero_of_diff_on_diff_lem (c := -t.1) o (fun i j => (hW i j).differentiableOn) (fun _ => id) m
      (fun a _ => by rw [(hD a).deriv, CoreArithmeticNs2152]; linear_combination congrFun e a) i j)
  obtain ⟨a, ha⟩ := Function.ne_iff.1 s.complex_analytic_ne_zero_lem_26
  have IsMatrixLinearExistsPred280 : W = fun _ => matrix_linear_le_lem_2338 u := by
    funext x
    ext i j
    simp [W, matrix_linear_le_lem_2338, t2]
  have CoreArithmeticNs646 : D a = 0 := by
    have := hD a
    rw [IsMatrixLinearExistsPred280] at this
    exact this.unique (hasDerivAt_const _ _)
  have := congrFun e a
  rw [CoreArithmeticNs646, add_zero] at this
  exact Prod.ext ((mul_eq_zero.1 this).resolve_right ha) t2

end CoreArithmeticNs1650.K.MatrixLinearNs718

end
