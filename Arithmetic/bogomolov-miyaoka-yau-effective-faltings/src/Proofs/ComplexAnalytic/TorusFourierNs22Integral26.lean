import Proofs.TorusFourier.TorusFourierNs22AbsMemPred46
import Proofs.ComplexAnalytic.TorusFourierNs22ComplexAnalyticEq

open ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ}

section
open MeasureTheory Filter Topology

variable {k : ℝ} {F : MatrixStruct42 n → ℂ}

noncomputable def integralDef_26 (k : ℝ) (F : MatrixStruct42 n → ℂ) (a : n → ℝ) (l : n → ℤ) : ℂ :=
  ∫ x in IsAbsMemPred46 0,
    wittSubspaceDef_304 (-(k * (matrixDef_856 a ⬝ᵥ matrixDef_856 x) + 2 * (torusFourierDef_2 l ⬝ᵥ matrixDef_856 x))) *
    F (a, x)

structure ComplexAnalyticNs200 (k : ℝ) (F : MatrixStruct42 n → ℂ) : Prop where
  p₁ : ∀ a x m, F (a, x + torusFourierDef_6 m) = wittSubspaceDef_304 (k * (matrixDef_856 a ⬝ᵥ torusFourierDef_2 m)) * F (a, x)
  p₂ : ∀ x m, F (torusFourierDef_6 m, x) = wittSubspaceDef_304 (-(k * (torusFourierDef_2 m ⬝ᵥ matrixDef_856 x))) * F (0, x)

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_164 (a b : n → ℝ) :
    ((a ⬝ᵥ b : ℝ) : ℂ) = matrixDef_856 a ⬝ᵥ matrixDef_856 b := by simp [dotProduct, matrixDef_856]

omit [DecidableEq n] in
theorem complex_analytic_prop_lem_98 {e : (n → ℤ) × (n → ℤ) → ℤ} (he : ∀ l, l.1 ⬝ᵥ l.2 = 0 →
    e l = 0)
    (h : ∀ l, complex_analytic_prop_lem_48 k (wittSubspaceDef_170 l) F = (-1 : ℂ) ^ e l • F) : ComplexAnalyticNs200 k F := by
  have l1 (m : n → ℤ) : wittSubspaceDef_170 (0, m) = (0, torusFourierDef_6 m) := by
    ext i <;> simp [wittSubspaceDef_170, torusFourierDef_6]
  have sqrtNormIntegralDef (m : n → ℤ) : wittSubspaceDef_170 (m, 0) = (torusFourierDef_6 m, 0) := by
    ext i <;> simp [wittSubspaceDef_170, torusFourierDef_6]
  refine ⟨fun a x m => ?_, fun x m => ?_⟩
  · have := congrFun (h (0, m)) (a, x)
    rw [he _ (by simp), zpow_zero, one_smul, complex_analytic_prop_lem_48, l1, wittSubspaceDef_82] at this
    simp only [zero_dotProduct, zero_sub, ofReal_neg, complex_analytic_eq_lem_164, cont_eq_lem_336,
      Prod.mk_add_mk, add_zero] at this
    rw [← this, ← mul_assoc, ← matrix_linear_eq_lem_13108, dotProduct_comm]
    simp [matrix_linear_ne_zero_lem_794]
  · have := congrFun (h (m, 0)) (0, x)
    rw [he _ (by simp), zpow_zero, one_smul, complex_analytic_prop_lem_48, sqrtNormIntegralDef, wittSubspaceDef_82] at this
    simp only [zero_dotProduct, sub_zero, complex_analytic_eq_lem_164, cont_eq_lem_336,
      Prod.mk_add_mk, add_zero, zero_add] at this
    rw [← this, ← mul_assoc, ← matrix_linear_eq_lem_13108]
    simp [matrix_linear_ne_zero_lem_794]

theorem complex_analytic_eq_lem_62 (h : ComplexAnalyticNs12 Ω) (hF : ComplexAnalyticNs112 Ω k F)
    (hi : ComplexAnalyticNs200 k F) (a : n → ℝ) (l : n → ℤ) :
    integralDef_26 k F a l = wittSubspaceDef_304 (k * (matrixDef_856 a ⬝ᵥ Ω *ᵥ matrixDef_856 a) + 2 *
      (torusFourierDef_2 l ⬝ᵥ Ω *ᵥ matrixDef_856 a)) * integralDef_26 k F 0 l := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have p (z : n → ℂ) (m : n → ℤ) : f (z + torusFourierDef_2 m) = f z := by
    obtain ⟨⟨a, x⟩, rfl⟩ := P.surjective z
    have := hi.p₁ a x m
    simp only [e, matrixDef_640, torus_fourier_eq_lem, cont_eq_lem_336, ← add_assoc] at this
    rw [dotProduct_add _ _ (torusFourierDef_2 m), mul_add, matrix_linear_eq_lem_13108, mul_comm (wittSubspaceDef_304 _),
      mul_assoc] at this
    simpa only [hP, matrixDef_640] using mul_left_cancel₀ (torus_fourier_ne_zero_lem_2 _)
      (mul_left_cancel₀ (torus_fourier_ne_zero_lem_2 _) this)
  have c := integral_eq_of_analytic_lem (h := fun z =>
    wittSubspaceDef_304 (-(2 * (torusFourierDef_2 l ⬝ᵥ z))) * f z)
    (analytic_prop_of_diff_on_diff_lem isOpen_univ (Differentiable.differentiableOn (by
      refine (diff_eq_lem_22.comp ?_).mul hf
      unfold dotProduct
      fun_prop))) (fun z m => by
      rw [p, dotProduct_add, mul_add, neg_add, matrix_linear_eq_lem_13108, ← mul_neg _ (_ ⬝ᵥ torusFourierDef_2 m),
        ← dotProduct_neg, show -torusFourierDef_2 m = torusFourierDef_2 (-m) from funext fun i => by
          simp [torusFourierDef_2], torus_fourier_eq_lem_30, mul_one])
    (Ω *ᵥ matrixDef_856 a)
  simp only [integralDef_26, e, matrixDef_640, torus_fourier_eq_zero_lem_6, mulVec_zero, zero_dotProduct,
    mul_zero, zero_add, matrix_linear_ne_zero_lem_794, one_mul]
  rw [← c, ← integral_const_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
  simp only [dotProduct_add]
  ring_nf

theorem complex_analytic_eq_zero_lem_42 {k : ℕ} (hk : k ≠ 0) (h : ComplexAnalyticNs12 Ω)
    (hF : ComplexAnalyticNs112 Ω k F) (hi : ComplexAnalyticNs200 k F)
    (h0 : ∀ r : n → Fin k, integralDef_26 k F 0 (fun i => r i) = 0) : F = 0 := by
  have linear_recurrence_eq_lem_476 : (0 : ℤ) < k := by omega
  have h1 (l : n → ℤ) : integralDef_26 k F 0 l = 0 := by
    let r : n → Fin k := fun i => ⟨(l i % k).toNat, by
      have := Int.emod_lt_of_pos (l i) linear_recurrence_eq_lem_476
      have := Int.emod_nonneg (l i) linear_recurrence_eq_lem_476.ne'
      omega⟩
    have e : torusFourierDef_2 l = torusFourierDef_2 (fun i => r i) + (k : ℂ) • torusFourierDef_2 fun i =>
      l i / k := funext fun i => by
      have h2 : l i = (r i : ℕ) + k * (l i / k) := by
        simp only [r, Int.toNat_of_nonneg (Int.emod_nonneg (l i) linear_recurrence_eq_lem_476.ne'), Int.emod_add_mul_ediv]
      simp only [torusFourierDef_2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact_mod_cast h2
    have := complex_analytic_eq_lem_62 h hF hi (torusFourierDef_6 fun i => l i / k) fun i => r i
    rw [h0, mul_zero] at this
    rw [← this, integralDef_26, integralDef_26]
    congr 1
    funext x
    rw [hi.p₂, ← mul_assoc, ← matrix_linear_eq_lem_13108, e, cont_eq_lem_336, torus_fourier_eq_zero_lem_6]
    simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, zero_dotProduct, ofReal_natCast]
    ring_nf
  funext ⟨a, x⟩
  have c := hF.cont_eq_lem_16
  have := torus_fourier_eq_zero_of_cont_integral_lem (g := fun x =>
    wittSubspaceDef_304 (-(k * (matrixDef_856 a ⬝ᵥ matrixDef_856 x))) * F (a, x)) (fun x m => by
    simp only [hi.p₁, torus_fourier_eq_lem, cont_eq_lem_336, dotProduct_add, ← mul_assoc,
      ← matrix_linear_eq_lem_13108, ofReal_natCast]
    ring_nf) (by fun_prop) fun l => by
      have := complex_analytic_eq_lem_62 h hF hi a l
      rw [h1, mul_zero] at this
      simpa only [integralDef_26, ← mul_assoc, ← matrix_linear_eq_lem_13108, neg_add, add_comm,
        ofReal_natCast] using this
  exact (mul_eq_zero.1 (congrFun this x)).resolve_left (torus_fourier_ne_zero_lem_2 _)

omit [DecidableEq n] in
theorem sum_eq_of_cont_lem_2 {α : Type} [Fintype α] {F : α → MatrixStruct42 n → ℂ} (c : ∀ i,
    Continuous (F i)) (g : α → ℂ)
    (a : n → ℝ) (l : n → ℤ) :
      integralDef_26 k (∑ i, g i • F i) a l = ∑ i, g i * integralDef_26 k (F i) a l := by
  simp only [integralDef_26, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← integral_const_mul, mul_left_comm _ (g _)]
  exact integral_finsetSum _ fun i _ => integrable_eq_of_cont_lem_10 (by have := c i; fun_prop)

omit [DecidableEq n] in
theorem ComplexAnalyticNs200.core_arithmetic_prop_lem_8 {α : Type} [Fintype α] {F : α → MatrixStruct42 n → ℂ} (h : ∀ i,
    ComplexAnalyticNs200 k (F i)) (g : α → ℂ) :
    ComplexAnalyticNs200 k (∑ i, g i • F i) :=
  ⟨fun a x m => by simp [(h _).p₁, Finset.mul_sum, mul_left_comm],
    fun x m => by simp [(h _).p₂, Finset.mul_sum, mul_left_comm]⟩

theorem sum_prop_lem_76 {α : Type} [Fintype α] {F : α → MatrixStruct42 n → ℂ} (h : ∀ i,
    ComplexAnalyticNs112 Ω k (F i)) (g : α → ℂ) :
    ComplexAnalyticNs112 Ω k (∑ i, g i • F i) :=
  Finset.sum_induction _ (ComplexAnalyticNs112 Ω k) (fun _ _ => ComplexAnalyticNs112.add) ⟨0,
    differentiable_const _, by simp⟩
    fun i _ => (h i).smul _

theorem complex_analytic_eq_lem_806 (h : ComplexAnalyticNs12 Ω) : ComplexAnalyticNs200 1 (matrixDef_518 Ω) :=
  complex_analytic_prop_lem_98 (fun _ => id) h.complex_analytic_eq_lem_76

theorem complex_analytic_eq_lem_238 (h : ComplexAnalyticNs12 Ω) (a : n → ℝ) :
    integralDef_26 1 (matrixDef_518 Ω) a 0 = wittSubspaceDef_304 (matrixDef_856 a ⬝ᵥ Ω *ᵥ matrixDef_856 a) := by
  have z : torusFourierDef_2 (0 : n → ℤ) = 0 := funext fun i => by simp [torusFourierDef_2]
  have e (l : n → ℤ) (x : n → ℝ) :
    wittSubspaceDef_304 (torusFourierDef_2 l ⬝ᵥ (Ω *ᵥ torusFourierDef_2 l + 2 • matrixDef_856 x)) =
      wittSubspaceDef_304 (torusFourierDef_2 l ⬝ᵥ Ω *ᵥ torusFourierDef_2 l) * wittSubspaceDef_304
        (2 * (torusFourierDef_2 l ⬝ᵥ matrixDef_856 x)) := by
    rw [dotProduct_add, matrix_linear_eq_lem_13108, dotProduct_smul, nsmul_eq_mul, Nat.cast_ofNat]
  have n1 (l : n → ℤ) (x : n → ℝ) : ‖wittSubspaceDef_304 (2 * (torusFourierDef_2 l ⬝ᵥ matrixDef_856 x))‖ = 1 := by
    rw [← cont_eq_lem_336, ← complex_analytic_eq_lem_164, wittSubspaceDef_304, norm_exp]
    simp
  have polynomial_rings_not_lem_24 (l : n → ℤ) : ‖wittSubspaceDef_304 (torusFourierDef_2 l ⬝ᵥ Ω *ᵥ torusFourierDef_2 l)‖ =
      Real.exp (-(Real.pi * (torusFourierDef_6 l ⬝ᵥ Ω.map im *ᵥ torusFourierDef_6 l))) := by
    rw [wittSubspaceDef_304, norm_exp]
    simp [torusFourierDef_2, torusFourierDef_6, dotProduct, mulVec]
  have h1 : integralDef_26 1 (matrixDef_518 Ω) 0 0 = 1 := by
    simp only [integralDef_26, matrixDef_518, matrixSumMatrixDef_28, matrixDef_640, torus_fourier_eq_zero_lem_6, z,
      zero_dotProduct, mulVec_zero, mul_zero, zero_add,
      neg_zero, matrix_linear_ne_zero_lem_794, one_mul]
    change ∫ x in IsAbsMemPred46 0, ∑' l :
      n → ℤ, wittSubspaceDef_304 (torusFourierDef_2 l ⬝ᵥ (Ω *ᵥ torusFourierDef_2 l + 2 • matrixDef_856 x)) = 1
    simp only [e]
    rw [← integral_tsum_of_summable_integral_norm (fun l => integrable_eq_of_cont_lem_10 (by fun_prop)) (by
      simpa [n1, polynomial_rings_not_lem_24, measureReal_def, integral_eq_zero_lem_6] using exp_eq_of_matrix_lem_10 h.2)]
    simp only [integral_const_mul, integral_eq_zero_lem]
    rw [tsum_eq_single 0 fun l hl => by simp [hl]]
    simp [z, matrix_linear_ne_zero_lem_794]
  rw [complex_analytic_eq_lem_62 h h.complex_analytic_prop_lem_72 (complex_analytic_eq_lem_806 h),
    h1]
  simp [z]

theorem has_deriv_eq_lem_74 {q : ℂ → ℂ} {q' τ : ℂ} (h : HasDerivAt q q' τ) :
    HasDerivAt (fun u => wittSubspaceDef_304 (q u)) (Real.pi * I * q' * wittSubspaceDef_304 (q τ)) τ := by
  rw [mul_comm]
  exact (h.const_mul _).cexp

end

theorem ComplexAnalyticNs12.complex_analytic_ne_zero_lem_10 (h : ComplexAnalyticNs12 Ω) : matrixDef_518 Ω ≠ 0 := by
  intro e
  have := complex_analytic_eq_lem_238 h 0
  rw [e] at this
  exact torus_fourier_ne_zero_lem_2 _ (this.symm.trans (by simp [integralDef_26]))

theorem ComplexAnalyticNs12.card_le_of_lin_indep_lem_10 (h : ComplexAnalyticNs12 Ω) {k : ℕ} (hk : k ≠ 0)
    {α : Type} [Fintype α] {F : α → MatrixStruct42 n → ℂ}
    (hF : ∀ i, ComplexAnalyticNs112 Ω k (F i))
    (hl : ∀ i l, complex_analytic_prop_lem_48 k (wittSubspaceDef_170 l) (F i) = (-1 : ℂ) ^ (k * (l.1 ⬝ᵥ l.2)) • F i)
    (hi : LinearIndependent ℂ F) : Fintype.card α ≤ k ^ Fintype.card n := by
  have core_arithmetic_le_lem_4728 := fun i => complex_analytic_prop_lem_98 (k := k) (e := fun l =>
    k * (l.1 ⬝ᵥ l.2)) (fun l e => by simp [e]) (hl i)
  have : LinearIndependent ℂ fun i (r : n → Fin k) => integralDef_26 k (F i) 0 fun j => r j :=
    Fintype.linearIndependent_iff.2 fun g hg => Fintype.linearIndependent_iff.1 hi g
      (complex_analytic_eq_zero_lem_42 hk h (sum_prop_lem_76 hF g)
        (ComplexAnalyticNs200.core_arithmetic_prop_lem_8 core_arithmetic_le_lem_4728 g) fun r => by
        rw [sum_eq_of_cont_lem_2 fun i => (hF i).cont_eq_lem_16]
        simpa using congrFun hg r)
  simpa using this.fintype_card_le_finrank

theorem ComplexAnalyticNs12.complex_analytic_eq_lem_884 (h : ComplexAnalyticNs12 Ω) {F : MatrixStruct42 n →
    ℂ} (hF : ComplexAnalyticNs112 Ω 1 F)
    (hl : ∀ l, complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) F = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • F) :
      ∃ c : ℂ, F = c • matrixDef_518 Ω := by
  have h1 : ∀ i : Fin 2, ComplexAnalyticNs112 Ω 1 (![F, matrixDef_518 Ω] i) :=
    Fin.forall_fin_two.2 ⟨hF, h.complex_analytic_prop_lem_72⟩
  have h2 : ∀ i : Fin 2, ComplexAnalyticNs200 1 (![F, matrixDef_518 Ω] i) :=
    Fin.forall_fin_two.2 ⟨complex_analytic_prop_lem_98 (fun _ => id) hl,
      complex_analytic_eq_lem_806 h⟩
  have := complex_analytic_eq_zero_lem_42 (k := 1) one_ne_zero h (F := ∑ i,
    ![1, -integralDef_26 1 F 0 0] i • ![F, matrixDef_518 Ω] i)
    (by rw [Nat.cast_one]; exact sum_prop_lem_76 h1 _) (by
      rw [Nat.cast_one]; exact ComplexAnalyticNs200.core_arithmetic_prop_lem_8 h2 _) fun r => by
      rw [Nat.cast_one, sum_eq_of_cont_lem_2 fun i => (h1 i).cont_eq_lem_16,
        show (fun i => ((r i : ℕ) : ℤ)) = 0 from funext fun i => by simp]
      simp [complex_analytic_eq_lem_238 h, torus_fourier_eq_zero_lem_6, matrix_linear_ne_zero_lem_794]
  exact ⟨integralDef_26 1 F 0 0, by simpa [add_neg_eq_zero] using this⟩

theorem deriv_eq_zero_of_diff_on_diff_lem_2 {U : Set ℂ} (hU : IsOpen U) {W : ℂ → Matrix n n ℂ}
    (hW : ∀ i j, DifferentiableOn ℂ (fun u => W u i j) U) (h : ∀ u ∈ U,
      ComplexAnalyticNs12 (W u)) {τ c : ℂ}
    (hτ : τ ∈ U) (k : ∀ a, IsMatrixExistsPred50 a → deriv (fun u => matrixDef_518 (W u) a) τ = c * matrixDef_518
      (W τ) a) (i j : n) :
    deriv (fun u => W u i j) τ = 0 := by
  let Φ : ℂ × (n → ℂ) × (n → ℂ) → ℂ := fun z =>
    wittSubspaceDef_304 (z.2.1 ⬝ᵥ (W z.1 *ᵥ z.2.1 + z.2.2)) * matrixSumMatrixDef_28 (W z.1) (W z.1 *ᵥ z.2.1 + z.2.2)
  have o : IsOpen (U ×ˢ (Set.univ : Set ((n → ℂ) × (n → ℂ)))) := hU.prod isOpen_univ
  have w (i j) : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 i j) (U ×ˢ Set.univ) :=
    (hW i j).comp differentiableOn_fst fun _ hz => hz.1
  have matrix_linear_mem_lem_1776 : DifferentiableOn ℂ (fun z : ℂ × (n → ℂ) × (n → ℂ) => W z.1 *ᵥ z.2.1 + z.2.2)
      (U ×ˢ Set.univ) := differentiableOn_pi.2 fun i => by
    simp only [Pi.add_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (w i j).fun_mul (by fun_prop)).fun_add (by fun_prop)
  have matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Φ (U ×ˢ Set.univ) :=
    (analytic_prop_of_diff_on_diff_lem o (diff_eq_lem_22.comp_differentiableOn
      (DifferentiableOn.fun_sum fun j _ => DifferentiableOn.fun_mul (by fun_prop)
        (differentiableOn_pi.1 matrix_linear_mem_lem_1776 j)))).mul (analytic_eq_of_diff_on_diff_lem o w matrix_linear_mem_lem_1776 fun z hz => h _ hz.1)
  have e1 : (fun a : MatrixStruct42 n => fderiv ℂ Φ (τ, matrixDef_856 a.1, matrixDef_856 a.2) (1,
    0)) = fun a => c * matrixDef_518 (W τ) a :=
    Continuous.ext_on abs_eq_lem_900 ((cont_deriv_eq_of_analytic_lem_6 matrix_linear_eq_lem_6810).comp_continuous
      (f := fun a : MatrixStruct42 n => (τ, matrixDef_856 a.1, matrixDef_856 a.2)) (by
        fun_prop) fun _ => ⟨hτ, trivial⟩)
      (continuous_const.mul (h τ hτ).complex_analytic_prop_lem_72.cont_eq_lem_16)
      fun a ha => (has_deriv_deriv_eq_of_analytic_lem matrix_linear_eq_lem_6810 hτ (matrixDef_856 a.1,
        matrixDef_856 a.2)).deriv.symm.trans (k a ha)
  let D : Matrix n n ℂ := of fun i j => deriv (fun u => W u i j) τ
  have e2 (a : n → ℝ) : Real.pi * I * (matrixDef_856 a ⬝ᵥ D *ᵥ matrixDef_856 a) = c := by
    have d1 := has_deriv_deriv_eq_of_analytic_cont_lem hU matrix_linear_eq_lem_6810 (p := fun x => (matrixDef_856 a, matrixDef_856 x))
      (by fun_prop)
      (w := fun x =>
        wittSubspaceDef_304 (-((1 : ℝ) * (matrixDef_856 a ⬝ᵥ matrixDef_856 x) + 2 *
          (torusFourierDef_2 0 ⬝ᵥ matrixDef_856 x)))) (by fun_prop) hτ
    have d2 : HasDerivAt (fun u => matrixDef_856 a ⬝ᵥ W u *ᵥ matrixDef_856 a)
      (matrixDef_856 a ⬝ᵥ D *ᵥ matrixDef_856 a) τ :=
      HasDerivAt.fun_sum fun i _ => (HasDerivAt.fun_sum fun j _ =>
        ((hW i j).hasDerivAt (hU.mem_nhds hτ)).mul_const _).const_mul _
    have d3 := d1.unique ((has_deriv_eq_lem_74 d2).congr_of_eventuallyEq
      (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => complex_analytic_eq_lem_238 (h u hu) a))
    simp only [fun x => congrFun e1 (a, x), mul_left_comm _ c,
      MeasureTheory.integral_const_mul] at d3
    change c * integralDef_26 1 (matrixDef_518 (W τ)) a 0 = _ at d3
    rw [complex_analytic_eq_lem_238 (h τ hτ)] at d3
    exact (mul_right_cancel₀ (torus_fourier_ne_zero_lem_2 _) d3).symm
  have c0 : c = 0 := by simpa [torus_fourier_eq_zero_lem_6] using (e2 0).symm
  have s : D.IsSymm := IsSymm.ext fun i j => Filter.EventuallyEq.deriv_eq
    (Filter.mem_of_superset (hU.mem_nhds hτ) fun u hu => (h u hu).1.apply i j)
  exact congrFun (congrFun (torus_fourier_eq_zero_of_matrix_lem s fun a => by simpa [c0] using e2 a) i) j

end ExplicitBounds.TorusFourierNs22
