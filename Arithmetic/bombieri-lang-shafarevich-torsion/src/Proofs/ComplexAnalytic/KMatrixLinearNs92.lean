import Proofs.ComplexAnalytic.KAnalyticEqDiff
import Proofs.TorusFourier.TorusFourierNs4ConvexMeasure696

namespace CoreArithmeticNs1168.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

namespace TorusFourierNs4

open MeasureTheory Filter Topology

variable {k : ℝ} {F : V n → ℂ}

noncomputable def co (k : ℝ) (F : V n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in convexMeasureDef_696 0, ex (-(k * (artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 x) + 2 * (torusFourierDef l ⬝ᵥ artinGaloisDef_132 x))) * F (a, x)

structure MatrixLinearNs92 (k : ℝ) (F : V n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + matrix_linear_iff_lem_120 m) = ex (k * (artinGaloisDef_132 a ⬝ᵥ torusFourierDef m)) * F (a, x)
  p₂ : ∀ x m, F (matrix_linear_iff_lem_120 m, x) = ex (-(k * (torusFourierDef m ⬝ᵥ artinGaloisDef_132 x))) * F (0, x)

omit [DecidableEq n] in
theorem sum_eq_lem_42 (a b : n → ℝ) : ((a ⬝ᵥ b : ℝ) : ℂ) = artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 b := by simp [dotProduct, artinGaloisDef_132]

omit [DecidableEq n] in
theorem complex_analytic_prop_lem_94 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 → e l = 0)
    (h : ∀ l, mvpoly_poly_eq_lem_4 k (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = (-1 : ℂ) ^ e l • F) : MatrixLinearNs92 k F := by
  have l1 (m : n → ℤ) : polynomial_rings_ne_zero_of_matrix_abs_lem (0, m) = (0, matrix_linear_iff_lem_120 m) := by ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, matrix_linear_iff_lem_120]
  have sqrtNormIntegralDef (m : n → ℤ) : polynomial_rings_ne_zero_of_matrix_abs_lem (m, 0) = (matrix_linear_iff_lem_120 m, 0) := by ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem, matrix_linear_iff_lem_120]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, mvpoly_poly_eq_lem_4, l1, sym] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, sum_eq_lem_42, cont_eq_lem_362, Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← artin_galois_eq_lem_10166, dotProduct_comm]
    simp [torus_fourier_ne_zero_lem]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, mvpoly_poly_eq_lem_4, sqrtNormIntegralDef, sym] at this
    simp only [zero_dotProduct, sub_zero, sum_eq_lem_42, cont_eq_lem_362, Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← artin_galois_eq_lem_10166]
    simp [torus_fourier_ne_zero_lem]

theorem complex_analytic_eq_lem_226 (h : MatrixLinearNs1282 Ω) (hF : ComplexAnalyticNs154 Ω k F) (hi : MatrixLinearNs92 k F) (a : n → ℝ) (l : n → ℤ) :
    co k F a l = ex (k * (artinGaloisDef_132 a ⬝ᵥ Ω *ᵥ artinGaloisDef_132 a) + 2 * (torusFourierDef l ⬝ᵥ Ω *ᵥ artinGaloisDef_132 a)) * co k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have p (z : n → ℂ) (m : n → ℤ) : f (z + torusFourierDef m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, convex_measure_exists_lem_240, torus_fourier_eq_zero_lem_8, cont_eq_lem_362, ← add_assoc] at this
    rw [dotProduct_add _ _ (torusFourierDef m), mul_add, artin_galois_eq_lem_10166, mul_comm (ex _), mul_assoc] at this
    simpa only [hP, convex_measure_exists_lem_240] using mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) (mul_left_cancel₀ (torus_fourier_ne_zero_lem_4 _) this)
  have c := const (h := fun z => ex (-(2 * (torusFourierDef l ⬝ᵥ z))) * f z)
    (analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (Differentiable.differentiableOn (by
      refine (diff_cont_eq_lem_8.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, artin_galois_eq_lem_10166, ← mul_neg _ (_ ⬝ᵥ torusFourierDef m),
        ← dotProduct_neg, show -torusFourierDef m = torusFourierDef (-m) from funext fun i => by simp [torusFourierDef], torus_cont_exists_lem, mul_one])
    (Ω *ᵥ artinGaloisDef_132 a)
  simp only [co, e, convex_measure_exists_lem_240, torus_fourier_eq_zero_lem_2, mulVec_zero, zero_dotProduct, mul_zero, zero_add, torus_fourier_ne_zero_lem, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  simp only [dotProduct_add]
  ring_nf

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem {k : ℕ} (hk : k ≠ 0) (h : MatrixLinearNs1282 Ω) (hF : ComplexAnalyticNs154 Ω k F) (hi : MatrixLinearNs92 k F)
    (h0 : ∀ r : n → Fin k, co k F 0 (fun i => r i) = 0) : F = 0 := by
  have linear_recurrence_eq_lem_476 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : co k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) linear_recurrence_eq_lem_476
      have := Int.emod_nonneg (l i) linear_recurrence_eq_lem_476.ne'
      omega⟩
    have e : torusFourierDef l = torusFourierDef (fun i => r i) + (k : ℂ) • torusFourierDef fun i => l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) linear_recurrence_eq_lem_476.ne'), Int.emod_add_mul_ediv]
      simp only [torusFourierDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := complex_analytic_eq_lem_226 h hF hi (matrix_linear_iff_lem_120 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, co, co]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← artin_galois_eq_lem_10166, e, cont_eq_lem_362, torus_fourier_eq_zero_lem_2]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.cont_eq_lem_16
  have := polynomial_rings_eq_zero_lem_8 (g := fun x => ex (-(k * (artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, torus_fourier_eq_zero_lem_8, cont_eq_lem_362, dotProduct_add, ← mul_assoc, ← artin_galois_eq_lem_10166, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := complex_analytic_eq_lem_226 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [co, ← mul_assoc, ← artin_galois_eq_lem_10166, neg_add, add_comm, ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (torus_fourier_ne_zero_lem_4 _)

omit [DecidableEq n] in
theorem sum_eq_lem_472 {α : Type} [Fintype α] {F : α → V n → ℂ} (c : ∀ i, Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) : co k (∑ i, g i • F i) a l = ∑ i, g i * co k (F i) a l := by
  simp only [co, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => int (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem MatrixLinearNs92.core_arithmetic_prop_lem_8 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, MatrixLinearNs92 k (F i)) (g : α → ℂ) :
    MatrixLinearNs92 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem sum_eq_of_matrix_lem_268 {α : Type} [Fintype α] {F : α → V n → ℂ} (h : ∀ i, ComplexAnalyticNs154 Ω k (F i)) (g : α → ℂ) :
    ComplexAnalyticNs154 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (ComplexAnalyticNs154 Ω k) (fun _ _ => ComplexAnalyticNs154.add) ⟨0, differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem complex_analytic_eq_lem_584 (h : MatrixLinearNs1282 Ω) : MatrixLinearNs92 1 (CoreArithmeticNs1748 Ω) := complex_analytic_prop_lem_94 (fun _ => id) h.complex_analytic_eq_lem_544

theorem complex_analytic_eq_zero_lem_72 (h : MatrixLinearNs1282 Ω) (a : n → ℝ) : co 1 (CoreArithmeticNs1748 Ω) a 0 = ex (artinGaloisDef_132 a ⬝ᵥ Ω *ᵥ artinGaloisDef_132 a) := by
  have z : torusFourierDef (0 : n → ℤ) = 0 := funext fun i => by simp [torusFourierDef]
  have e (l : n → ℤ) (x : n → ℝ) : ex (torusFourierDef l ⬝ᵥ (Ω *ᵥ torusFourierDef l + 2 • artinGaloisDef_132 x)) =
      ex (torusFourierDef l ⬝ᵥ Ω *ᵥ torusFourierDef l) * ex (2 * (torusFourierDef l ⬝ᵥ artinGaloisDef_132 x)) := by
    rw [dotProduct_add, artin_galois_eq_lem_10166, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖ex (2 * (torusFourierDef l ⬝ᵥ artinGaloisDef_132 x))‖ = 1 := by
    rw [← cont_eq_lem_362, ← sum_eq_lem_42, ex, norm_exp]
    simp
  have polynomial_rings_not_lem_24 (l : n → ℤ) : ‖ex (torusFourierDef l ⬝ᵥ Ω *ᵥ torusFourierDef l)‖ =
      Real.exp (-(Real.pi * (matrix_linear_iff_lem_120 l ⬝ᵥ Ω.map im *ᵥ matrix_linear_iff_lem_120 l))) := by
    rw [ex, norm_exp]
    simp [torusFourierDef, matrix_linear_iff_lem_120, dotProduct, mulVec]
  have h1 : co 1 (CoreArithmeticNs1748 Ω) 0 0 = 1 := by
    simp only [co, CoreArithmeticNs1748, matrixLinearDef_20, convex_measure_exists_lem_240, torus_fourier_eq_zero_lem_2, z, zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, torus_fourier_ne_zero_lem, one_mul]
    change ∫ x in convexMeasureDef_696 0, ∑' l : n → ℤ, ex (torusFourierDef l ⬝ᵥ (Ω *ᵥ torusFourierDef l + 2 • artinGaloisDef_132 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => int (by fun_prop)) (by
      simpa [n1, polynomial_rings_not_lem_24, measureReal_def, convex_measure_eq_lem_7024] using exp_eq_of_matrix_lem_2 h.2)]
    simp only [integral_const_mul, matrix_linear_eq_zero_lem_1342]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, torus_fourier_ne_zero_lem]
  rw [complex_analytic_eq_lem_226 h h.artin_galois_prop_lem_1672 (complex_analytic_eq_lem_584 h), h1]
  simp [z]

theorem has_deriv_eq_lem_40 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => ex (q u)) (Real.pi * I * q' * ex (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end TorusFourierNs4

open TorusFourierNs4

theorem MatrixLinearNs1282.complex_analytic_ne_zero_lem_26 (h : MatrixLinearNs1282 Ω) : CoreArithmeticNs1748 Ω ≠ 0 := by
  intro e
  have := complex_analytic_eq_zero_lem_72 h 0
  rw [e] at this
  exact torus_fourier_ne_zero_lem_4 _ (this.symm.trans (by simp [co]))

theorem MatrixLinearNs1282.abs_le_lem_20 (h : MatrixLinearNs1282 Ω) {k : ℕ} (hk : k ≠ 0) {α : Type} [Fintype α] {F : α → V n → ℂ}
    (hF : ∀ i, ComplexAnalyticNs154 Ω k (F i))
    (hl : ∀ i l, mvpoly_poly_eq_lem_4 k (polynomial_rings_ne_zero_of_matrix_abs_lem l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have core_arithmetic_le_lem_4728 := fun i => complex_analytic_prop_lem_94 (k := k) (e := fun l => k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => co k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (polynomial_rings_eq_zero_of_mvpoly_poly_lem hk h (sum_eq_of_matrix_lem_268 hF g) (MatrixLinearNs92.core_arithmetic_prop_lem_8 core_arithmetic_le_lem_4728 g) fun r => by
        rw [sum_eq_lem_472 fun i => (hF i).cont_eq_lem_16]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem MatrixLinearNs1282.convex_measure_mem_lem_14 (h : MatrixLinearNs1282 Ω) {F : V n → ℂ} (hF : ComplexAnalyticNs154 Ω 1 F)
    (hl : ∀ l, mvpoly_poly_eq_lem_4 1 (polynomial_rings_ne_zero_of_matrix_abs_lem l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) : ∃ c : ℂ, F = c • CoreArithmeticNs1748 Ω := by
  have h1 : ∀ i : Fin 2, ComplexAnalyticNs154 Ω 1 (![F, CoreArithmeticNs1748 Ω] i) := Fin.forall_fin_two.2 ⟨hF, h.artin_galois_prop_lem_1672⟩
  have h2 : ∀ i : Fin 2, MatrixLinearNs92 1 (![F, CoreArithmeticNs1748 Ω] i) :=
    Fin.forall_fin_two.2 ⟨complex_analytic_prop_lem_94 (fun _ => id) hl, complex_analytic_eq_lem_584 h⟩
  have := polynomial_rings_eq_zero_of_mvpoly_poly_lem (k := 1) one_ne_zero h (F := ∑ i, ![1, -co 1 F 0 0] i • ![F, CoreArithmeticNs1748 Ω] i)
    (by rw [Nat.cast_one]; exact sum_eq_of_matrix_lem_268 h1 _) (by rw [Nat.cast_one]; exact MatrixLinearNs92.core_arithmetic_prop_lem_8 h2 _) fun r => by
      rw [Nat.cast_one, sum_eq_lem_472 fun i => (h1 i).cont_eq_lem_16,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [complex_analytic_eq_zero_lem_72 h, torus_fourier_eq_zero_lem_2, torus_fourier_ne_zero_lem]
  exact ⟨co 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem MatrixLinearNs1282.complex_analytic_eq_lem_840 (h : MatrixLinearNs1282 Ω) (h' : MatrixLinearNs1282 Ω') {c : ℂ} (k : CoreArithmeticNs1748 Ω = c • CoreArithmeticNs1748 Ω') : Ω = Ω' := by
  have e (a : n → ℝ) : ex (artinGaloisDef_132 a ⬝ᵥ Ω *ᵥ artinGaloisDef_132 a) = c * ex (artinGaloisDef_132 a ⬝ᵥ Ω' *ᵥ artinGaloisDef_132 a) := by
    rw [← complex_analytic_eq_zero_lem_72 h, ← complex_analytic_eq_zero_lem_72 h', k, co, co, ← MeasureTheory.integral_const_mul]
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
  have c1 : c = 1 := by simpa [torus_fourier_eq_zero_lem_2, torus_fourier_ne_zero_lem] using (e 0).symm
  refine sub_eq_zero.1 (convexMeasureDef_116 (h.1.sub h'.1) fun a => ?_)
  obtain ⟨q, hq⟩ : ∃ q, q = artinGaloisDef_132 a ⬝ᵥ (Ω - Ω') *ᵥ artinGaloisDef_132 a := ⟨_, rfl⟩
  have e1 (t : ℝ) : ex (t ^ 2 * q) = 1 := by
    have := e (t • a)
    rw [c1, one_mul, show artinGaloisDef_132 (t • a) = (t : ℂ) • artinGaloisDef_132 a from funext fun i => by simp [artinGaloisDef_132]] at this
    refine mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 (((t : ℂ) • artinGaloisDef_132 a) ⬝ᵥ Ω' *ᵥ ((t : ℂ) • artinGaloisDef_132 a))) ?_
    rw [one_mul, ← artin_galois_eq_lem_10166, ← this, hq]
    simp only [sub_mulVec, dotProduct_sub, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul]
    ring_nf
  have d := (has_deriv_eq_lem_40 (((hasDerivAt_id ((1 : ℝ) : ℂ)).fun_pow 2).mul_const q)).comp_ofReal
  simp only [id, e1] at d
  rw [← hq]
  simpa using d.unique (hasDerivAt_const _ _)

theorem deriv_eq_zero_of_diff_on_diff_lem {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U, MatrixLinearNs1282 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsRat a → deriv (fun u => CoreArithmeticNs1748 (W u) a) τ = c * CoreArithmeticNs1748 (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    ex (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixLinearDef_20 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have matrix_linear_mem_lem_1776 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_prop_of_diff_on_diff_lem_2 o (diff_cont_eq_lem_8.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 matrix_linear_mem_lem_1776 j)))).mul (analytic_eq_of_diff_on_diff_lem_6 o w matrix_linear_mem_lem_1776 fun z hz => h _ hz.1)
  have e1 : (fun a : V n => fderiv ℂ Φ (τ, artinGaloisDef_132 a.1, artinGaloisDef_132 a.2) (1, 0)) = fun a => c * CoreArithmeticNs1748 (W τ) a :=
    Continuous.ext_on abs_eq_lem_938 ((cont_deriv_eq_of_analytic_lem_2 matrix_linear_eq_lem_6810).comp_continuous
      (f := fun a : V n => (τ, artinGaloisDef_132 a.1, artinGaloisDef_132 a.2)) (by fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).artin_galois_prop_lem_1672.cont_eq_lem_16)
      fun a ha => (has_deriv_deriv_eq_of_analytic_lem_2 matrix_linear_eq_lem_6810 hτ (artinGaloisDef_132 a.1, artinGaloisDef_132 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (artinGaloisDef_132 a ⬝ᵥ D *ᵥ artinGaloisDef_132 a) = c := by
    have d1 := has_deriv_deriv_eq_of_analytic_cont_lem_2 hU matrix_linear_eq_lem_6810 (p := fun x => (artinGaloisDef_132 a, artinGaloisDef_132 x)) (by fun_prop)
      (w := fun x => ex (-((1 : ℝ) * (artinGaloisDef_132 a ⬝ᵥ artinGaloisDef_132 x) + 2 * (torusFourierDef 0 ⬝ᵥ artinGaloisDef_132 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => artinGaloisDef_132 a ⬝ᵥ W u *ᵥ artinGaloisDef_132 a) (artinGaloisDef_132 a ⬝ᵥ D *ᵥ artinGaloisDef_132 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_eq_lem_40 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => complex_analytic_eq_zero_lem_72 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * co 1 (CoreArithmeticNs1748 (W τ)) a 0 = _ at d3
    rw [complex_analytic_eq_zero_lem_72 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 _) d3).symm
  have c0 : c = 0 := by simpa [torus_fourier_eq_zero_lem_2] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (convexMeasureDef_116 s fun a => by simpa [c0] using e2 a) i) j

end CoreArithmeticNs1168.K
