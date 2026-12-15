import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.ComplexAnalytic.ComplexAnalyticNs206PolynomialRingsEq
import Proofs.SchemesCurves.CoreArithmeticNs2522SumEqZero
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField CategoryTheory AlgebraicGeometry PolynomialRingsNs1366 MvPolynomial
open scoped Pointwise

namespace ComplexAnalyticNs206

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (PolynomialRingsStruct384 (Fin g))} {q : ℕ}

theorem card_prod_mem_lem_4 : MatrixLinearNs1424 Ω L 0 1 :=
  ⟨⟨fun _ => 1, differentiable_const 1, fun a => by simp [ex]⟩, fun l _ => funext fun x => by simp [mvpoly_poly_eq_lem_4, ex]⟩

theorem card_prod_mem_of_matrix_lem {β : Type} (s : Finset β) {f : β → V (Fin g) → ℂ} (h : ∀ b, MatrixLinearNs1424 Ω L q (f b)) :
    MatrixLinearNs1424 Ω L (s.card * q) (∏ b ∈ s, f b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (card_prod_mem_lem_4 : MatrixLinearNs1424 Ω L 0 1)
  | insert b s hb ih =>
    rw [Finset.prod_insert hb, Finset.card_insert_of_notMem hb, add_mul, one_mul, add_comm]
    exact (h b).mul ih

end ComplexAnalyticNs206

open ComplexAnalyticNs206 in
theorem schemes_curves_eq_lem_3834 : SchemesCurvesNs230 → ComplexAnalyticNs206 := by
  intro lift K _ A e m c U t u hu k Z X α P a law param dense r r₀ hr F hF zero
  obtain ⟨rat, nz, -⟩ := lift K A e m c U t u hu k Z X law
  obtain ⟨s, rfl⟩ := hr
  classical
  have s₀ : s ≠ 0 := by rintro rfl; exact r₀ rfl
  let lin_indep_exists_lem : Option (Fin (s ^ 2) → Fin 4 → Fin m) → V (Fin (dim A)) → ℂ :=
    fun o => o.elim F fun μ => ∏ j, Z.artin_galois_prop_lem_18 (μ j)
  have artin_galois_eq_lem_1188 (μ : Fin (s ^ 2) → Fin 4 → Fin m) (x) : lin_indep_exists_lem (some μ) x = ∏ j, Z.artin_galois_prop_lem_18 (μ j) x :=
    Finset.prod_apply ..
  have sumDef_588 (o) : MatrixLinearNs1424 X.Ω X.lattice ((s + s) ^ 2) (lin_indep_exists_lem o) := by
    cases o with
    | none => exact hF
    | some μ =>
      have := card_prod_mem_of_matrix_lem Finset.univ fun j => rat.form (μ j)
      rwa [Finset.card_univ, Fintype.card_fin, show s ^ 2 * 2 ^ 2 = (s + s) ^ 2 by ring] at this
  choose h hd he using fun o => (sumDef_588 o).1
  obtain ⟨E, E₀, value⟩ : ∃ E : V (Fin (dim A)) → ℂ, (∀ x, E x ≠ 0) ∧ ∀ o x, lin_indep_exists_lem o x = E x * h o (convex_measure_exists_lem_240 X.Ω x) :=
    ⟨fun x => ex ((((s + s) ^ 2 : ℕ) : ℝ) * (artinGaloisDef_132 x.1 ⬝ᵥ convex_measure_exists_lem_240 X.Ω x)), fun x => matrix_linear_ne_zero_lem_362 _, he⟩
  obtain ⟨R, hR⟩ := X.absDef_314.polynomial_rings_prop_lem_1754
  have h_exists_hyp_376 (w) : ∃ μ, h (some μ) w ≠ 0 := by
    obtain ⟨x, rfl⟩ : ∃ x, convex_measure_exists_lem_240 X.Ω x = w := ⟨R.symm w, by rw [← hR]; exact R.apply_symm_apply w⟩
    obtain ⟨i, hi⟩ := nz x
    refine ⟨fun _ => i, fun h0 => hi ?_⟩
    have := value (some fun _ => i) x
    rw [h0, mul_zero, artin_galois_eq_lem_1188, Finset.prod_const, Finset.card_univ] at this
    exact (pow_eq_zero_iff (by simp [s₀])).1 this
  let W := (Z.linear.toLinearEquiv' (Z.linear.invertibleOfIsUnitDet Z.det_ne_zero.isUnit)).toContinuousLinearEquiv
  have cover (x) : Z.cover x = u (W (convex_measure_exists_lem_240 X.Ω x)) := by
    rw [Z.schemes_curves_eq_lem_2768, law.period]
    rfl
  have T1 : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ j, eval (fun μ => h (some μ) (convex_measure_exists_lem_240 X.Ω (a j))) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 := by
    intro Q d hQ hz w
    have key := schemes_curves_prop_of_diff_lem (A := CoreArithmeticNs1650.CoreArithmeticNs2796.IsNormLePred22 A) (P := P) ⟨hu.1, hu.2, hu.3, hu.4⟩ (e.comp (algebraMap K AlgebraicNumbers))
      (f := fun v μ => h (some μ) (W.symm v)) (differentiable_pi.2 fun μ => (hd (some μ)).comp W.symm.differentiable)
      (fun v h0 => (h_exists_hyp_376 (W.symm v)).elim fun μ hμ => hμ (congrFun h0 μ)) (fun τ v hτ hp b c' => ?_) dense
      (z := fun j => W (convex_measure_exists_lem_240 X.Ω (a j))) (fun j => (congrArg ArtinGaloisNs1088.artinGaloisDef_16 (cover (a j))).symm.trans (param j)) hQ
      (fun j => by simpa using hz j) (W w)
    · simpa using key
    · obtain ⟨x, hx⟩ : ∃ x, W (convex_measure_exists_lem_240 X.Ω x) = v := ⟨R.symm (W.symm v), by rw [← hR, R.apply_symm_apply, W.apply_symm_apply]⟩
      subst hx
      simp only [W.symm_apply_apply]
      have h_step_hyp_54162 : (τ : ℂ →+* ℂ).comp (e.comp (algebraMap K AlgebraicNumbers)) = e.comp (algebraMap K AlgebraicNumbers) := RingHom.ext hτ
      have h_step_hyp_52016 : specMap (τ : ℂ →+* ℂ) ≫ (Z.cover x).artinGaloisDef_16 = (Z.cover x).artinGaloisDef_16 := by rw [cover]; exact hp
      have h_step_hyp_42250 : specMap (τ : ℂ →+* ℂ) ≫ (Z.cover (-x)).artinGaloisDef_16 = (Z.cover (-x)).artinGaloisDef_16 := by
        have h1 : ArtinGaloisNs1088.map A (τ : ℂ →+* ℂ) h_step_hyp_54162 (Z.cover x) = Z.cover x := ArtinGaloisNs1088.ext h_step_hyp_52016
        rw [map_neg]
        exact congrArg ArtinGaloisNs1088.artinGaloisDef_16 ((map_neg _ _).trans (congrArg Neg.neg h1))
      let co : PolynomialRingsNs410.SchemesCurvesNs6 A.X (Fin m) := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
      have scale (y) (hy : specMap (τ : ℂ →+* ℂ) ≫ (Z.cover y).artinGaloisDef_16 = (Z.cover y).artinGaloisDef_16) :
          ∃ l : ℂ, l ≠ 0 ∧ ∀ i, τ (Z.form i y) = l * Z.form i y := by
        have h1 := PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.map co (τ : ℂ →+* ℂ) (Z.mvpolyPolyDef_1202 y)
        rw [hy] at h1
        obtain ⟨l, hl⟩ := (PolynomialRingsNs410.SchemesCurvesNs6.ArtinGaloisNs1958.smul co (Z.mvpolyPolyDef_1202 y)).1 h1
        exact ⟨l, l.ne_zero, fun i => by simpa [Units.smul_def] using congrFun hl i⟩
      obtain ⟨l₁, h_step_hyp_23326, hl₁⟩ := scale x h_step_hyp_52016
      obtain ⟨l₂, h_step_hyp_26774, hl₂⟩ := scale (-x) h_step_hyp_42250
      have h_step_hyp_27806 (μ : Fin (s ^ 2) → Fin 4 → Fin m) :
          τ (lin_indep_exists_lem (some μ) x) = ((l₁ * l₂) ^ 2) ^ (s ^ 2) * lin_indep_exists_lem (some μ) x := by
        have h_eq_hyp_3160 (i : Fin 4 → Fin m) : τ (Z.artin_galois_prop_lem_18 i x) = (l₁ * l₂) ^ 2 * Z.artin_galois_prop_lem_18 i x := by
          simp only [AbelianHeightsBoundsNs2.artin_galois_prop_lem_18, map_mul, hl₁, hl₂]
          ring
        rw [artin_galois_eq_lem_1188, map_prod, Finset.prod_congr rfl fun j _ => h_eq_hyp_3160 (μ j), Finset.prod_mul_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hh (μ : Fin (s ^ 2) → Fin 4 → Fin m) : h (some μ) (convex_measure_exists_lem_240 X.Ω x) = (E x)⁻¹ * lin_indep_exists_lem (some μ) x := by
        rw [value, inv_mul_cancel_left₀ (E₀ x)]
      rw [hh, hh, mul_div_mul_left _ _ (inv_ne_zero (E₀ x)), map_div₀, h_step_hyp_27806, h_step_hyp_27806,
        mul_div_mul_left _ _ (pow_ne_zero _ (pow_ne_zero _ (mul_ne_zero h_step_hyp_23326 h_step_hyp_26774)))]
  have transfer : ∀ (Q : MvPolynomial (Fin (s ^ 2) → Fin 4 → Fin m) ℂ) d, Q.IsHomogeneous d →
      (∀ w, h none w = 0 → eval (fun μ => h (some μ) w) Q = 0) → ∀ w, eval (fun μ => h (some μ) w) Q = 0 :=
    fun Q d hQ H => T1 Q d hQ fun j => H _ (by
      have := value none (a j)
      rw [show lin_indep_exists_lem none (a j) = F (a j) from rfl, zero (a j) ⟨j, rfl⟩] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (E₀ _))
  have combinatoricsGraphDef_362 (x : V (Fin (dim A))) (l : (Fin (dim A) → ℤ) × (Fin (dim A) → ℤ)) :
      ∃ c : ℂ, (fun o => h o (convex_measure_exists_lem_240 X.Ω (x + (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l))) = c • fun o => h o (convex_measure_exists_lem_240 X.Ω x) := by
    have mem : k • coreArithmeticDef_1954 l ∈ X.lattice := X.exponent _ (inj_mem_lem_12 l)
    have core_arithmetic_eq_of_has_deriv_lem_2 : linear_recurrence_eq_of_computable_lem (k • coreArithmeticDef_1954 l) = (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by rw [core_arithmetic_lt_lem_812, core_arithmetic_iff_lem_200]
    refine ⟨(E (x + (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l))⁻¹ *
      (ex ((((((s + s) ^ 2 : ℕ) : ℝ) * sym ((k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) x : ℝ) : ℂ)))⁻¹ * E x, funext fun o => ?_⟩
    have t := congrFun ((sumDef_588 o).2 _ mem) x
    rw [core_arithmetic_eq_of_has_deriv_lem_2, mvpoly_poly_eq_lem_4] at t
    rw [Pi.smul_apply, smul_eq_mul, ← inv_mul_cancel_left₀ (E₀ (x + (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l)) (h o _), ← value,
      ← inv_mul_cancel_left₀ (matrix_linear_ne_zero_lem_362 _) (lin_indep_exists_lem o _), t, value]
    push_cast
    ring
  obtain ⟨K₀, hK₀, h_step_hyp_53960⟩ := PolynomialRingsNs410.compact_norm_exists_lem_6 (n := Fin (dim A))
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Z.ne_zero
  have cp : ∃ C, IsCompact C ∧ C ⊆ Set.univ ∧ ∀ w ∈ Set.univ, ∃ y ∈ C,
      (∀ _ : Unit, ∃ c : ℂ, (fun o => h o w) = c • fun o => h o y) ∧
        ∀ _ : Unit, ∃ c : ℂ, abelianHeightsDef_556 2 X.Ω w = c • abelianHeightsDef_556 2 X.Ω y := by
    refine ⟨R '' ((k : ℝ) • K₀), (hK₀.smul (k : ℝ)).image R.continuous, Set.subset_univ _, fun w _ => ?_⟩
    obtain ⟨x, rfl⟩ := R.surjective w
    obtain ⟨y, hy, l, hl⟩ := h_step_hyp_53960 ((k : ℝ)⁻¹ • x)
    have hx : x = (k : ℝ) • y + (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l := by rw [← smul_add, ← hl, smul_inv_smul₀ k₀]
    have h_step_hyp_7594 : (k : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = polynomial_rings_ne_zero_of_matrix_abs_lem ((k : ℤ) • l) := by ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem]
    refine ⟨R ((k : ℝ) • y), ⟨_, Set.smul_mem_smul_set hy, rfl⟩, fun _ => ?_, fun _ => ?_⟩
    · rw [hx, hR]
      exact combinatoricsGraphDef_362 _ l
    · rw [hx, h_step_hyp_7594, hR]
      exact ⟨_, by rw [complex_analytic_eq_lem_820 X.absDef_314, X.absDef_314.complex_analytic_eq_lem_546 even_two, X.absDef_314.complex_analytic_eq_lem_190, smul_smul, smul_smul]⟩
  have core_arithmetic_eq_lem_13466 : AnalyticOnNhd ℂ (abelianHeightsDef_556 2 X.Ω) Set.univ := analytic_eq_of_diff_on_diff_lem_10 (Ω := fun _ => X.Ω) (z := fun z => z) isOpen_univ
    (fun _ _ => differentiableOn_const _) differentiableOn_id (fun _ _ => X.absDef_314) 2
  have matrix_linear_ne_zero_lem_722 (w) : abelianHeightsDef_556 2 X.Ω w ≠ 0 := by
    obtain ⟨x, rfl⟩ := R.surjective w
    rw [hR, complex_analytic_eq_lem_820 X.absDef_314]
    exact smul_ne_zero (inv_ne_zero (matrix_linear_ne_zero_lem_362 _)) (X.absDef_314.abelian_heights_ne_zero_lem_360 even_two two_ne_zero x)
  have h_analytic_hyp_28 : AnalyticOnNhd ℂ (fun w o => h o w) Set.univ :=
    analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (differentiable_pi.2 hd).differentiableOn
  have abelian_heights_ne_lem_4 (w) : (fun o => h o w) ≠ 0 := fun h0 => (h_exists_hyp_376 w).elim fun μ hμ => hμ (congrFun h0 (some μ))
  obtain ⟨S, hS⟩ := ComplexAnalyticNs.complex_analytic_iff_of_mvpoly_poly_lem_16 (K := Unit) (J := Unit) (g := fun _ => abelianHeightsDef_556 2 X.Ω) (f := fun _ w o => h o w)
    ⟨isOpen_univ, isPreconnected_univ, fun _ => core_arithmetic_eq_lem_13466, fun w _ _ => matrix_linear_ne_zero_lem_722 w,
      cp.imp fun C k => ⟨k.1, k.2.1, fun w hw => (k.2.2 w hw).imp fun y hy => ⟨hy.1, hy.2.2⟩⟩,
      fun w _ t k => (k ()).elim fun c hc => X.absDef_314.complex_analytic_eq_zero_of_deriv_lem hc⟩ (fun _ => h_analytic_hyp_28) (fun w _ _ => abelian_heights_ne_lem_4 w) cp
  obtain ⟨d, Q, rel⟩ := ComplexAnalyticNs206.mvpoly_poly_sum_exists_lem_16 (x := fun w o => h o w)
    (fun o => analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (hd o).differentiableOn) hS h_exists_hyp_376
  have F₀ := ComplexAnalyticNs206.complex_analytic_eq_zero_of_mvpoly_poly_lem_6 (F := h none) (M := fun w μ => h (some μ) w) (hd none)
    (differentiable_pi.2 fun μ => hd (some μ)) transfer rel
  funext x
  rw [show F x = lin_indep_exists_lem none x from rfl, value, congrFun F₀, Pi.zero_apply, mul_zero, Pi.zero_apply]

end CoreArithmeticNs2522.AbelianHeightsNs4
