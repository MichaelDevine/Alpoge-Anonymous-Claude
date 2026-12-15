import Mathlib
import Proofs.MatrixLinear.IMatrixLinear730
import Proofs.PolynomialRings.ConvexMeasureNs502PolynomialRingsEq
import Proofs.MatrixLinear.ConvexMeasureNs502MatrixLinearEq
import Proofs.MatrixLinear.IMatrixLinearEq
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.I.ConvexMeasureNs502

open Filter Topology Metric
open scoped MatrixGroups

noncomputable section

theorem matrix_eq_lem_1962 : Countable SL(2, ℤ) := by
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  exact Function.Injective.countable (f := fun g : SL(2, ℤ) => (g : Matrix (Fin 2) (Fin 2) ℤ))
    Subtype.val_injective

theorem abs_lt_lem_74 : IsOpen PolynomialRingsNs360.MatrixLinearNs4 := by
  show IsOpen {u : ℂ | 0 < u.im}
  exact isOpen_lt continuous_const Complex.continuous_im

theorem convex_measure_mem_lem_362 {O : Set ℂ} (h : IsOpen O) (coeff_ne_zero_of_val_lem : O.Nonempty) : ¬ O.Countable :=
  fun hc => (h.measure_pos MeasureTheory.volume coeff_ne_zero_of_val_lem).ne' (hc.measure_zero MeasureTheory.volume)

theorem convex_measure_mem_lem_40 (g : SL(2, ℤ)) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) : PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g z ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (τ : ℂ) ∈ PolynomialRingsNs360.MatrixLinearNs4
  rw [PolynomialRingsNs360.I.core_arithmetic_mem_lem_692]
  exact (g • τ).2

theorem convex_measure_eq_lem_2648 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ PolynomialRingsNs360.MatrixLinearNs4) :
    PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g * h) z = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  show PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (g * h) (τ : ℂ) = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h (τ : ℂ))
  rw [PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, PolynomialRingsNs360.I.core_arithmetic_mem_lem_692, mul_smul]

theorem core_arithmetic_eq_lem_5072 (z : ℂ) : PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 1 z = z := by
  simp [PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20]

theorem cont_eq_lem_270 (h : SL(2, ℤ)) {w : ℂ} (hw : w ∈ PolynomialRingsNs360.MatrixLinearNs4) : PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h⁻¹ w) = w := by
  rw [← convex_measure_eq_lem_2648 _ _ hw, mul_inv_cancel, core_arithmetic_eq_lem_5072]

theorem cont_eq_lem_322 (g : SL(2, ℤ)) : ContinuousOn (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 g) PolynomialRingsNs360.MatrixLinearNs4 := by
  unfold PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20
  apply ContinuousOn.div (by fun_prop) (by fun_prop)
  intro z hz
  exact matrix_linear_ne_zero_lem_562 g hz

theorem cont_eq_lem_386 {n : ℕ} (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (k : Fin n) :
    ContinuousOn (fun u => P.β u k) PolynomialRingsNs360.MatrixLinearNs4 := by
  have hee : Continuous PolynomialRingsNs360.complexAnalyticDef_42 := by
    unfold PolynomialRingsNs360.complexAnalyticDef_42
    fun_prop
  have h2 : ContinuousOn (fun u => P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)) PolynomialRingsNs360.MatrixLinearNs4 :=
    (P.diff k).continuousOn.comp hee.continuousOn (fun u hu => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_lt_lem_606 hu)
  show ContinuousOn (fun u => (P.e k : ℂ) * u + P.φ k (PolynomialRingsNs360.complexAnalyticDef_42 u)) PolynomialRingsNs360.MatrixLinearNs4
  exact (by fun_prop : Continuous fun u : ℂ => (P.e k : ℂ) * u).continuousOn.add h2

theorem cont_eq_lem_368 {n : ℕ} (γ : Fin n → SL(2, ℤ)) (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (i : Fin n) :
    ContinuousOn (fun u => PolynomialRingsNs360.I.matrixLinearDef_112 γ P u i) PolynomialRingsNs360.MatrixLinearNs4 := by
  show ContinuousOn (fun u => PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ i) (P.β u i)) PolynomialRingsNs360.MatrixLinearNs4
  exact (cont_eq_lem_322 (γ i)).comp (cont_eq_lem_386 P i)
    (fun u hu => PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 P hu i)

theorem convex_measure_exists_lem_398 (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (h_step_hyp_50772 : PolynomialRingsNs360.P.WittSubspaceStruct214) (h_step_hyp_59336 : PolynomialRingsNs360.I.IsAbsExistsPred374) (h2 : PolynomialRingsNs360.I.polynomialRingsDef_1182)
    {n : ℕ} (X : PolynomialRingsNs360.I.ConvexMeasureNs30 n) (i : Fin n) (hi : i ∈ X.S0) (h : SL(2, ℤ)) :
    ∃ (γ : Fin n → SL(2, ℤ)) (P : PolynomialRingsNs360.ArtinGaloisNs1844 n) (m : ℤ), PolynomialRingsNs360.Over P X.C ∧
      PolynomialRingsNs360.I.CoreArithmeticNs3170 X.α0 (PolynomialRingsNs360.I.matrixLinearDef_112 γ P) ∧ 0 < P.e i ∧ γ i = h * ModularGroup.T ^ m := by
  classical
  have hiS : i ∈ X.C.S := X.val_fld_6340 hi
  obtain ⟨Y, B, h_supp_finite_hyp_4, h_step_hyp_1756, h_step_hyp_38108, -⟩ := h_step_hyp_50772 n X.C i hiS
  let U : Set ℂ := PolynomialRingsNs360.MatrixLinearNs4 ∩ PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h⁻¹ ⁻¹' {w | Y < w.im}
  have hUo : IsOpen U := (cont_eq_lem_322 h⁻¹).isOpen_inter_preimage abs_lt_lem_74
    (isOpen_lt continuous_const Complex.continuous_im)
  let t : ℂ := ((|Y| + 1 : ℝ) : ℂ) * Complex.I
  have ht : t ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
    show 0 < t.im
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    positivity
  have hw0 : PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h t ∈ U := by
    refine ⟨convex_measure_mem_lem_40 h ht, ?_⟩
    show Y < (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h⁻¹ (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h t)).im
    rw [← convex_measure_eq_lem_2648 _ _ ht, inv_mul_cancel, core_arithmetic_eq_lem_5072]
    simp only [t, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, mul_one, zero_mul, add_zero]
    linarith [le_abs_self Y]
  have polynomial_rings_eq_lem_148 := h2 n X i hiS (convex_measure_mem_lem_40 h ht)
  obtain ⟨z, h_mem_hyp_1992, hz⟩ := mem_closure_iff.1 polynomial_rings_eq_lem_148 U hUo hw0
  simp only [Set.mem_iUnion, Set.mem_image] at hz
  obtain ⟨α, ⟨h_step_hyp_116, h_step_hyp_58930⟩, u0, hu0, rfl⟩ := hz
  obtain ⟨h_step_hyp_12730, h_step_hyp_10606, h_step_hyp_61328, rfl⟩ := h_step_hyp_116
  let O : Set ℂ := PolynomialRingsNs360.MatrixLinearNs4 ∩ (fun v => PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v i) ⁻¹' U
  have hOo : IsOpen O := (cont_eq_lem_368 h_step_hyp_12730 h_step_hyp_10606 i).isOpen_inter_preimage abs_lt_lem_74 hUo
  have h_not_hyp_84 : ¬ O.Countable := convex_measure_mem_lem_362 hOo ⟨u0, hu0, h_mem_hyp_1992⟩
  have h_exists_hyp_268 : ∀ v ∈ O, ∃ x : (Fin n → SL(2, ℤ)) × B,
      x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ PolynomialRingsNs360.MatrixLinearNs4,
        PolynomialRingsNs360.I.matrixLinearDef_112 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v := by
    intro v core_arithmetic_eq_lem_15176
    have h_mem_hyp_70 : v ∈ PolynomialRingsNs360.MatrixLinearNs4 := core_arithmetic_eq_lem_15176.1
    have ha : ∀ k, PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v k ∈ PolynomialRingsNs360.MatrixLinearNs4 :=
      fun k => convex_measure_mem_lem_40 _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 h_step_hyp_10606 h_mem_hyp_70 k)
    let z' : Fin n → ℂ :=
      Function.update (PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v) i (PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 h⁻¹ (PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v i))
    have hz' : ∀ k, z' k ∈ PolynomialRingsNs360.MatrixLinearNs4 := by
      intro k
      by_cases hk : k = i
      · rw [hk]
        simp only [z', Function.update_self]
        exact convex_measure_mem_lem_40 _ (ha i)
      · simp only [z', Function.update_of_ne hk]
        exact ha k
    have h_step_hyp_16642 : PolynomialRingsNs360.artinGaloisDef_534 z' = PolynomialRingsNs360.artinGaloisDef_534 (h_step_hyp_10606.β v) := by
      funext k
      by_cases hk : k = i
      · rw [hk]
        simp only [PolynomialRingsNs360.artinGaloisDef_534, z', Function.update_self]
        rw [PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 _ (ha i)]
        exact PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 h_step_hyp_10606 h_mem_hyp_70 i)
      · simp only [PolynomialRingsNs360.artinGaloisDef_534, z', Function.update_of_ne hk]
        exact PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_eq_lem_21688 hJ1 _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 h_step_hyp_10606 h_mem_hyp_70 k)
    have hzV : PolynomialRingsNs360.artinGaloisDef_534 z' ∈ X.C.V := by
      rw [h_step_hyp_16642]
      exact h_step_hyp_61328.1 v h_mem_hyp_70
    have h_lt_hyp_340 : Y < (z' i).im := by
      simp only [z', Function.update_self]
      exact core_arithmetic_eq_lem_15176.2.2
    obtain ⟨β, hβ, u', hu', γ', hγ', hzeq⟩ := h_step_hyp_38108 z' hz' hzV h_lt_hyp_340
    have h_mem_hyp_3056 : u' ∈ PolynomialRingsNs360.MatrixLinearNs4 := PolynomialRingsNs360.artin_galois_le_lem_3008 hu'
    refine ⟨(γ', ⟨β, hβ⟩), hγ', u', h_mem_hyp_3056, ?_⟩
    funext k
    have e1 : z' k = PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (γ' k) (β.β u' k) := congrFun hzeq k
    by_cases hk : k = i
    · rw [hk] at e1 ⊢
      simp only [z', Function.update_self] at e1
      show PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (Function.update γ' i (h * γ' i) i) (β.β u' i) = PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v i
      rw [Function.update_self, convex_measure_eq_lem_2648 _ _ (PolynomialRingsNs360.P.CoreArithmeticNs888.core_arithmetic_mem_lem_1152 β h_mem_hyp_3056 i), ← e1,
        cont_eq_lem_270 h (ha i)]
    · simp only [z', Function.update_of_ne hk] at e1
      show PolynomialRingsNs360.artin_galois_eq_zero_of_mvpoly_poly_lem_20 (Function.update γ' i (h * γ' i) k) (β.β u' k) = PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v k
      rw [Function.update_of_ne hk, ← e1]
  have : Countable SL(2, ℤ) := matrix_eq_lem_1962
  have : Countable B := h_supp_finite_hyp_4.countable.to_subtype
  obtain ⟨x0, -⟩ := h_exists_hyp_268 u0 ⟨hu0, h_mem_hyp_1992⟩
  have : Nonempty ((Fin n → SL(2, ℤ)) × B) := ⟨x0⟩
  let spec : ℂ → (Fin n → SL(2, ℤ)) × B → Prop := fun v x =>
    x.1 i ∈ Subgroup.zpowers ModularGroup.T ∧ ∃ v' ∈ PolynomialRingsNs360.MatrixLinearNs4,
      PolynomialRingsNs360.I.matrixLinearDef_112 (Function.update x.1 i (h * x.1 i)) x.2.1 v' = PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606 v
  let pick : ℂ → (Fin n → SL(2, ℤ)) × B := fun v =>
    if core_arithmetic_eq_lem_15176 : ∃ x, spec v x then Classical.choose core_arithmetic_eq_lem_15176 else Classical.arbitrary _
  have h_mem_hyp_3572 : ∀ v ∈ O, spec v (pick v) := by
    intro v core_arithmetic_eq_lem_15176
    have hex : ∃ x, spec v x := h_exists_hyp_268 v core_arithmetic_eq_lem_15176
    simp only [pick, dif_pos hex]
    exact Classical.choose_spec hex
  let A : (Fin n → SL(2, ℤ)) × B → ℂ → Fin n → ℂ := fun x =>
    PolynomialRingsNs360.I.matrixLinearDef_112 (Function.update x.1 i (h * x.1 i)) x.2.1
  have hA : ∀ x, PolynomialRingsNs360.I.IsMvpolyPolyCoeffEqZeroPred2 X.C (A x) := fun x => ⟨_, x.2.1, (h_step_hyp_1756 x.2.1 x.2.2).1, rfl⟩
  have h_card_hyp_132 := h_step_hyp_59336 n X.C X.α0 (PolynomialRingsNs360.I.matrixLinearDef_112 h_step_hyp_12730 h_step_hyp_10606) ⟨i, hiS⟩ ⟨h_step_hyp_12730, h_step_hyp_10606, h_step_hyp_61328, rfl⟩ h_step_hyp_58930
    ((Fin n → SL(2, ℤ)) × B) A hA ∅ O pick Set.countable_empty (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176.1)
    (fun v core_arithmetic_eq_lem_15176 _ => (h_mem_hyp_3572 v core_arithmetic_eq_lem_15176).2)
  obtain ⟨v, h_step_hyp_49218, h_step_hyp_36646⟩ : ∃ v ∈ O, PolynomialRingsNs360.I.CoreArithmeticNs3170 X.α0 (A (pick v)) := by
    by_contra hcon
    push Not at hcon
    apply h_not_hyp_84
    refine Set.Countable.mono ?_ h_card_hyp_132
    intro v core_arithmetic_eq_lem_15176
    exact ⟨core_arithmetic_eq_lem_15176, Or.inr (hcon v core_arithmetic_eq_lem_15176)⟩
  obtain ⟨hT, -⟩ := h_mem_hyp_3572 v h_step_hyp_49218
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hT
  refine ⟨Function.update (pick v).1 i (h * (pick v).1 i), (pick v).2.1, m,
    (h_step_hyp_1756 _ (pick v).2.2).1, h_step_hyp_36646, (h_step_hyp_1756 _ (pick v).2.2).2, ?_⟩
  rw [Function.update_self, hm]

end

end PolynomialRingsNs360.I.ConvexMeasureNs502

namespace PolynomialRingsNs360.I

open scoped MatrixGroups

theorem convex_measure_prop_lem_334 (hJ1 : PolynomialRingsNs360.P.ConvexMeasureNs1344) (h_step_hyp_50772 : PolynomialRingsNs360.P.WittSubspaceStruct214) (h_step_hyp_59336 : PolynomialRingsNs360.I.IsAbsExistsPred374) (h2 : PolynomialRingsNs360.I.polynomialRingsDef_1182) :
    PolynomialRingsNs360.I.IsMatrixLinearExistsPred608 := by
  intro n X i hi
  constructor
  · obtain ⟨γ, P, m, h_mem_hyp_1504, hg, he, hγ⟩ := ConvexMeasureNs502.convex_measure_exists_lem_398 hJ1 h_step_hyp_50772 h_step_hyp_59336 h2 X i hi 1
    refine ⟨γ, P, h_mem_hyp_1504, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [PolynomialRingsNs360.I.matrixLinearDef_296]
    rw [hγ, one_mul, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [PolynomialRingsNs360.I.cont_measurable_norm_eq_lem]
  · obtain ⟨γ, P, m, h_mem_hyp_1504, hg, he, hγ⟩ :=
      ConvexMeasureNs502.convex_measure_exists_lem_398 hJ1 h_step_hyp_50772 h_step_hyp_59336 h2 X i hi ModularGroup.S
    refine ⟨γ, P, h_mem_hyp_1504, hg, (P.e i : ℚ), by exact_mod_cast he, ?_⟩
    simp only [PolynomialRingsNs360.I.matrixLinearDef_296]
    rw [hγ, Matrix.SpecialLinearGroup.coe_mul,
      ModularGroup.coe_S, ModularGroup.coe_T_zpow]
    ext j
    fin_cases j <;> simp [PolynomialRingsNs360.I.cont_measurable_norm_eq_lem, Matrix.mul_apply, Fin.sum_univ_two]

theorem convex_measure_eq_lem_7018 (h_step_hyp_42088 : PolynomialRingsNs360.I.IsMatrixLinearExistsPred608) : PolynomialRingsNs360.I.IsMatrixLinearEqPred1690 :=
  PolynomialRingsNs360.I.matrix_linear_eq_lem_9214 PolynomialRingsNs360.I.polynomial_rings_eq_lem_1172 PolynomialRingsNs360.I.matrix_linear_eq_lem_7050 h_step_hyp_42088

end PolynomialRingsNs360.I
