import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1428CoeffMvpolyPoly
import Proofs.MatrixLinear.MatrixLinearNs1428SumEqMatrix
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

open MvPolynomial (eval monomial rename)

section
variable {X ι n : Type} {𝒩 : Subring (X → ℂ)}
theorem sum_mem_lem_1854 (s : Finset ι) {f : ι → X → ℂ} (h : ∀ i, f i ∈ 𝒩) : (fun w => ∑ i ∈ s, f i w) ∈ 𝒩 := by
  have h1 := 𝒩.sum_mem (t := s) fun i _ => h i
  rwa [Finset.sum_fn] at h1
theorem matrixLinearDef_60 [Fintype ι] {K : Subfield ℂ} (hK : ∀ t ∈ K, (fun _ => t) ∈ 𝒩) {φ : X → ι → ℂ}
    (h : ∀ i, (fun w => φ w i) ∈ 𝒩) {R : MvPolynomial ι ℂ} (hR : Over K R) : (fun w => eval (φ w) R) ∈ 𝒩 := by
  simp only [MvPolynomial.eval_eq']
  refine sum_mem_lem_1854 _ fun α => 𝒩.mul_mem (hK _ (hR α)) ?_
  have h1 := 𝒩.prod_mem (t := Finset.univ) fun i _ => 𝒩.pow_mem (h i) (α i)
  rwa [Finset.prod_fn] at h1
theorem det_mem_of_matrix_lem_4 [Fintype n] [DecidableEq n] {N : X → Matrix n n ℂ} (h : ∀ i j, (fun x => N x i j) ∈ 𝒩) :
    (fun x => (N x).det) ∈ 𝒩 ∧ ∀ i j, (fun x => (N x).adjugate i j) ∈ 𝒩 := by
  let N' : Matrix n n 𝒩 := of fun i j => ⟨_, h i j⟩
  let φ : X → 𝒩 →+* ℂ := fun x => (Pi.evalRingHom _ x).comp 𝒩.subtype
  refine ⟨?_, fun i j => ?_⟩
  · convert N'.det.2 using 1
    exact funext fun x => ((φ x).map_det N').symm
  · convert (N'.adjugate i j).2 using 1
    exact funext fun x => (congrFun (congrFun ((φ x).map_adjugate N') i) j).symm
end

theorem polynomial_rings_ne_zero_of_mvpoly_poly_lem_28 {d : Type} {K : Subfield ℂ} {a : d → ℂ} (ha : AlgebraicIndependent K a) {h : MvPolynomial d ℂ}
    (hK : Over K h) (h0 : h ≠ 0) : eval a h ≠ 0 := fun e => by
  have e1 : MvPolynomial.map (algebraMap K ℂ) (∑ α ∈ h.support, monomial α (⟨_, hK α⟩ : K)) = h := by
    simp only [map_sum, MvPolynomial.map_monomial]
    exact h.as_sum.symm
  rw [← e1, MvPolynomial.eval_map] at e
  rw [algebraicIndependent_iff.1 ha _ e, map_zero] at e1
  exact h0 e1.symm

theorem polynomial_rings_eq_lem_7110 {d1 d2 : Type} {K : Subfield ℂ} {a : d1 ⊕ d2 → ℂ} {t : ℂ} (h : IsMatrixLinearExistsPred456 K (a ∘ .inl) t) : IsMatrixLinearExistsPred456 K a t := by
  obtain ⟨P, h0, h1, h2⟩ := h
  refine ⟨P.map (rename (R := ℂ) Sum.inl).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective _ Sum.inl_injective)).2 h0, fun k α => ?_, ?_⟩
  · rw [Polynomial.coeff_map]
    change (rename Sum.inl (P.coeff k)).coeff α ∈ K
    by_cases e : (rename Sum.inl (P.coeff k)).coeff α = 0
    · rw [e]; exact K.zero_mem
    obtain ⟨u, rfl, -⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ e
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact h1 k u
  · rw [← h2, zmodDef_250, zmodDef_250, Polynomial.map_map]
    congr 2
    exact RingHom.ext fun R => MvPolynomial.eval_rename _ _ R

theorem polynomial_rings_prop_lem_2046 {d : Type} [Fintype d] {K : Subfield ℂ} {a : d → ℂ} {ψ ψ' : (d → ℂ) → ℂ} (h : IsMatrixEventuallyPred K a ψ)
    (e : ∀ᶠ w in 𝓝 a, ψ w = ψ' w) : IsMatrixEventuallyPred K a ψ' :=
  let ⟨h1, P, h2, h3, h4⟩ := h
  ⟨h1.congr e, P, h2, h3, (h4.and e).mono fun _ hw => hw.2 ▸ hw.1⟩

theorem mvpoly_poly_eq_zero_lem_220 (c0 : MatrixLinearNs2372.MatrixLinearNs1428.CoreArithmeticNs100) (core_arithmetic_eq_lem_18510 : IsComplexAnalyticEqPred54) {d ι : Type} [Fintype d] [Fintype ι] {K : Subfield ℂ} {a : d → ℂ}
    (ha : AlgebraicIndependent K a) (t : ι → ℂ) (ht : ∀ j, IsMatrixLinearExistsPred456 K a (t j)) :
    ∃ (Q : ComplexAnalyticNs60 d ι) (φ : (d → ℂ) → ι → ℂ), eval a Q.h ≠ 0 ∧ φ a = t ∧ ∀ j, IsCoeffMvpolyPolyEqPred K (Q.P j) ∧
      IsMatrixEventuallyPred K a (fun w => φ w j) ∧ ∀ᶠ w in 𝓝 a, zmodDef_250 (Q.P j) w (φ w j) = 0 := by
  choose P h0 h1 h2 using ht
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_lem_18510 d ι K P fun j => ⟨h0 j, h1 j⟩
  have matrix_linear_ne_zero_lem_334 := polynomial_rings_ne_zero_of_mvpoly_poly_lem_28 ha witt_subspace_eq_lem_336 Q.ne
  have r1 : ∀ j, zmodDef_250 (Q.P j) a (t j) = 0 := fun j => by
    obtain ⟨n, -, R, e⟩ := (core_arithmetic_exists_lem_182 j).2.1
    have e1 := congrArg (fun S => zmodDef_250 S a (t j)) e
    have e2 : (Polynomial.map (eval a) (P j)).eval (t j) = 0 := h2 j
    simp only [zmodDef_250, Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, e2,
      zero_mul] at e1
    exact pow_eq_zero_iff'.1 e1 |>.1
  have r2 : ∀ j, zmodDef_250 (Polynomial.derivative (Q.P j)) a (t j) ≠ 0 := fun j e => by
    obtain ⟨u, v, e0⟩ := Q.sep j
    have e1 := congrArg (fun S => zmodDef_250 S a (t j)) e0
    have e2 := r1 j
    unfold zmodDef_250 at e e1 e2
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul, e, e2, mul_zero,
      add_zero, Polynomial.map_C, Polynomial.eval_C] at e1
    exact matrix_linear_ne_zero_lem_334 e1.symm
  choose φ p1 p2 core_arithmetic_ne_zero_lem_70 _ using fun j => c0 d _ a _ (r1 j) (r2 j)
  exact ⟨Q, fun w j => φ j w, matrix_linear_ne_zero_lem_334, funext p2, fun j => ⟨(core_arithmetic_exists_lem_182 j).1, ⟨p1 j, _, fun e => r2 j (by simp [e, zmodDef_250]), (core_arithmetic_exists_lem_182 j).1,
    core_arithmetic_ne_zero_lem_70 j⟩, core_arithmetic_ne_zero_lem_70 j⟩⟩

theorem polynomial_rings_eq_lem_2290 : IsMatrixLinearEqPred540 := by
  intro u1 core_arithmetic_eq_lem_20322 c0 polynomial_rings_le_lem_1608 val_fld_4210 core_arithmetic_eq_lem_18510 matrix_eq_lem_630 polynomial_rings_mem_lem_576 G m d1 d2 _ _ _ _ _ U v1 C K 𝒢 a σ y v core_arithmetic_eq_lem_15176 sep full fin matrix_linear_eventually_lem_124 complex_analytic_exists_of_deriv_inj_lem ha hσ hx hy diff_det_eq_of_matrix_lem_6 flag
  obtain ⟨𝒩, hN, hK, hX, h⟩ := matrix_eq_lem_630 _ K a ha
  have matrix_linear_eq_lem_6810 : ∀ φ ∈ 𝒩, AnalyticAt ℂ φ a := fun φ hφ => ((hN φ).1 hφ).1
  have flat : ∀ ψ ∈ 𝒩, IsMatrixLinearExistsPred456 K (a ∘ .inl) (ψ a) → ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → fderiv ℂ ψ a z = 0 := by
    intro ψ hψ ⟨P, p0, p1, p2⟩
    have h1 : (fun w : d1 ⊕ d2 → ℂ => zmodDef_250 P (fun i => w (.inl i)) (ψ w)) ∈ 𝒩 := by
      simp only [zmodDef_250, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
      exact sum_mem_lem_1854 _ fun k => 𝒩.mul_mem (matrixLinearDef_60 hK (fun i => hX _) (p1 k)) (𝒩.pow_mem hψ k)
    obtain ⟨D, d1, d2, d3⟩ := _root_.eventually_nhds_iff.1
      (((h _ h1).2.2.1 p2).and (matrix_linear_eq_lem_6810 ψ hψ).eventually_analyticAt)
    exact polynomial_rings_le_lem_1608.2 _ _ D ψ d2 (fun w hw => (d1 w hw).2) ⟨P, p0, fun w hw => (d1 w hw).1⟩ a d3
  obtain ⟨Q, φ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334⟩ := mvpoly_poly_eq_zero_lem_220 c0 core_arithmetic_eq_lem_18510 ha (Sum.elim (U.x v) fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => y x.1 x.2)
    (by rintro (j | j); exacts [polynomial_rings_eq_lem_7110 (hx j), hy _ _])
  obtain ⟨Q', τ, -, t2, matrix_linear_le_lem_2088⟩ := mvpoly_poly_eq_zero_lem_220 c0 core_arithmetic_eq_lem_18510 ha σ fun p => polynomial_rings_eq_lem_7110 (hσ p)
  have h_step_hyp_37134 : ∀ p, (fun w => τ w p) ∈ 𝒩 := fun p => (hN _).2 (matrix_linear_le_lem_2088 p).2.1
  obtain ⟨ξ, hξ⟩ : ∃ ξ : (d1 ⊕ d2 → ℂ) → m → ℂ, ∀ w j, ξ w j = φ w (.inl j) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨artinGaloisDef_1108, hgm⟩ : ∃ artinGaloisDef_1108 : (d1 ⊕ d2 → ℂ) → AbelianHeightsNs14 G ℂ, ∀ w i j, artinGaloisDef_1108 w i j = φ w (.inr (i, j)) :=
    ⟨fun w => of fun i j => φ w (.inr (i, j)), fun _ _ _ => rfl⟩
  have h_step_hyp_53830 : ∀ j, (fun w => ξ w j) ∈ 𝒩 := fun j => by simp only [hξ]; exact (hN _).2 (matrix_linear_ne_zero_lem_334 _).2.1
  have matrix_linear_eq_lem_8260 : ∀ i j, (fun w => artinGaloisDef_1108 w i j) ∈ 𝒩 := fun i j => by simp only [hgm]; exact (hN _).2 (matrix_linear_ne_zero_lem_334 _).2.1
  have h_step_hyp_30086 : ξ a = U.x v := funext fun j => by rw [hξ, core_arithmetic_exists_lem_182]; rfl
  have ga : artinGaloisDef_1108 a = y := Matrix.ext fun i j => by rw [hgm, core_arithmetic_exists_lem_182]; rfl
  obtain ⟨hW, hμ⟩ := full.all
  obtain ⟨ψ, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308⟩ := polynomial_rings_mem_lem_576 G m U C.f sep v core_arithmetic_eq_lem_15176 (C.artin_galois_eq_lem_7100 v (hW ▸ core_arithmetic_eq_lem_15176))
  rw [← h_step_hyp_30086] at l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308
  have h_mem_hyp_1798 : AnalyticAt ℂ ξ a := analyticAt_pi_iff.2 fun j => matrix_linear_eq_lem_6810 _ (h_step_hyp_53830 j)
  have h_step_hyp_36274 : AnalyticAt ℂ (fun w => ξ w ∘ C.f) a := analyticAt_pi_iff.2 fun p => matrix_linear_eq_lem_6810 _ (h_step_hyp_53830 (C.f p))
  obtain ⟨s, hs⟩ : ∃ s : (d1 ⊕ d2 → ℂ) → complexAnalyticDef_90 G, s = ψ ∘ fun w => ξ w ∘ C.f := ⟨_, rfl⟩
  have as : AnalyticAt ℂ s a := hs ▸ l1.comp (f := fun w => ξ w ∘ C.f) h_step_hyp_36274
  have polynomialRingsDef_692 : s a = v := by rw [hs]; exact sqrtNormIntegralDef
  have IsConvexMeasureExistsPred82 : ∀ z, z ∈ U.x '' U.Ω ↔ ∀ P ∈ 𝒢, eval z P = 0 := fun z => by
    rw [← complex_analytic_exists_of_deriv_inj_lem.2, MvPolynomial.zeroLocus_span]; rfl
  have e1 : ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w := by
    filter_upwards [h_mem_hyp_1798.continuousAt.eventually core_arithmetic_le_lem_1308, fin.eventually_all.2 fun P hP =>
      (h _ (matrixLinearDef_60 hK h_step_hyp_53830 (matrix_linear_eventually_lem_124 P hP))).2.2.1 ((IsConvexMeasureExistsPred82 _).1 ⟨v, core_arithmetic_eq_lem_15176, h_step_hyp_30086.symm⟩ P hP)] with w linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
    rw [hs]
    exact linear_recurrence_eq_lem_486 ((IsConvexMeasureExistsPred82 _).2 linear_recurrence_eq_lem_500)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (show ∀ᶠ w in 𝓝 a, U.x (s w) = ξ w ∧ s w ∈ U.Ω ∧
      AnalyticAt ℂ s w ∧ (∀ x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G, AnalyticAt ℂ (fun w => artinGaloisDef_1108 w x.1 x.2) w) ∧ eval w Q.h ≠ 0 ∧
      (artinGaloisDef_1108 w).det ≠ 0 ∧ ∀ j, zmodDef_250 (Q.P j) w (φ w j) = 0 from
    e1.and ((as.continuousAt.eventually (U.isOpen.mem_nhds (polynomialRingsDef_692 ▸ core_arithmetic_eq_lem_15176))).and (as.eventually_analyticAt.and
      ((eventually_all.2 fun x : PolynomialRingsNs1822 G × PolynomialRingsNs1822 G => (matrix_linear_eq_lem_6810 _ (matrix_linear_eq_lem_8260 x.1 x.2)).eventually_analyticAt).and
        (((MvPolynomial.continuous_eval Q.h).continuousAt.eventually_ne witt_subspace_eq_lem_336).and
          (((matrix_linear_eq_lem_6810 _ (det_mem_of_matrix_lem_4 matrix_linear_eq_lem_8260).1).continuousAt.eventually_ne (ga ▸ diff_det_eq_of_matrix_lem_6)).and (eventually_all.2 fun j => (matrix_linear_ne_zero_lem_334 j).2.2)))))))
  choose n hn using full.mvpolyPolySuppDef_10
  obtain ⟨E, hE⟩ : ∃ E : (d1 ⊕ d2 → ℂ) → (d1 ⊕ d2 → ℂ) → AbelianHeightsNs14 G ℂ, ∀ w z, E w z = convexMeasureDef_96 ℂ artinGaloisDef_1108 w z -
    artinGaloisDef_1108 w * ∑ k, fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : AbelianHeightsNs14 G ℂ) := ⟨_, fun _ _ => rfl⟩
  have key : ∀ w ∈ ball a ε, (∀ z, convexMeasureDef_96 ℂ (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) w z = E w z * (C.IsPrimeAbsMemPred (s w))⁻¹) ∧
      ∀ i, artinGaloisDef_26 (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) i w = E w (Pi.single i 1) * (artinGaloisDef_1108 w)⁻¹ := by
    intro w hw
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := hb w hw
    have matrixLinearDef_936 := (C.ne _ (hW ▸ linear_recurrence_eq_lem_500)).2
    have u := isUnit_iff_ne_zero.2 matrixLinearDef_936
    have g1 : IsAnalyticMatrixMatrixEqPred ℂ (fun w => C.IsPrimeAbsMemPred (s w)) {w} := fun i j x hx => by
      rw [hx]
      exact AnalyticAt.comp (g := fun v => C.IsPrimeAbsMemPred v i j) (f := s) (C.val_fld_4678 i j _ linear_recurrence_eq_lem_500) linear_recurrence_eq_lem_320
    have g2 : IsAnalyticMatrixMatrixEqPred ℂ artinGaloisDef_1108 {w} := fun i j x hx => by rw [hx]; exact linear_recurrence_eq_lem_844 (i, j)
    have coreArithmeticDef_2204 : ∀ z, convexMeasureDef_96 ℂ (fun w => artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (s w))⁻¹) w z = E w z * (C.IsPrimeAbsMemPred (s w))⁻¹ := fun z => by
      have c1 := C.conn _ (hW ▸ linear_recurrence_eq_lem_500) (fderiv ℂ s w z)
      simp only [hμ, Pi.one_apply, inv_one, one_smul] at c1
      have c2 : ∀ k, fderiv ℂ (fun y => U.x y (C.f k)) (s w) (fderiv ℂ s w z) • C.B k (s w) =
          fderiv ℂ (fun w => ξ w (C.f k)) w z • (of fun i j => ξ w (n k i j) : AbelianHeightsNs14 G ℂ) := fun k => by
        have matrix_linear_eq_lem_12938 : (fun w => ξ w (C.f k)) =ᶠ[𝓝 w] (fun y => U.x y (C.f k)) ∘ s :=
          (isOpen_ball.eventually_mem hw).mono fun x hx => (congrFun (hb x hx).1 _).symm
        rw [matrix_linear_eq_lem_12938.fderiv_eq, fderiv_comp w (analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ linear_recurrence_eq_lem_500) _).differentiableAt linear_recurrence_eq_lem_320.differentiableAt]
        congr 1
        exact Matrix.ext fun i j => by rw [hn k i j _ linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_486]; rfl
      rw [((u1 ℂ _ {w}).1 _ _ _ _ _ g2 (((u1 ℂ _ {w}).2.2 _ _ g1).2.2 fun x hx => by rw [hx]; exact matrixLinearDef_936)).2 w rfl,
        (core_arithmetic_eq_lem_20322 ℂ _ _ _ w z g1 matrixLinearDef_936).1, deriv_eq_of_diff_matrix_lem_4 (f := C.IsPrimeAbsMemPred) (fun i j => (C.val_fld_4678 i j _ linear_recurrence_eq_lem_500).differentiableAt)
          linear_recurrence_eq_lem_320.differentiableAt, c1, Matrix.nonsing_inv_mul_cancel_left _ _ u, hE, Matrix.sub_mul, Matrix.mul_neg,
        ← sub_eq_add_neg, Matrix.mul_assoc]
      simp only [c2]
    exact ⟨coreArithmeticDef_2204, fun i => by
      rw [artinGaloisDef_26, coreArithmeticDef_2204, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ u, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ u]⟩
  have h_step_hyp_50782 : ∀ z : d1 ⊕ d2 → ℂ, (∀ i, z (.inl i) = 0) → ∀ j, fderiv ℂ (fun w => ξ w j) a z = 0 :=
    fun z hz j => flat _ (h_step_hyp_53830 j) (by simpa only [h_step_hyp_30086] using hx j) z hz
  have matrixLinearDef_800 := key a (mem_ball_self hε)
  refine ⟨Q, ball a ε, s, artinGaloisDef_1108, ⟨⟨isOpen_ball, convex_ball a ε, mem_ball_self hε⟩,
    ⟨fun w hw => (hb w hw).2.2.1, fun i j w hw => (hb w hw).2.2.2.1 (i, j)⟩, fun w hw => ?_, ?_⟩, polynomialRingsDef_692, ga,
    fun j => (matrix_linear_ne_zero_lem_334 j).1, fun j => polynomial_rings_prop_lem_2046 ((hN _).1 (h_step_hyp_53830 j)) (e1.mono fun w hw => (congrFun hw j).symm),
    fun z hz => ?_, fun i p q => ?_, fun i => ?_, fun δ hδ e => ?_⟩
  · obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -, -, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820⟩ := hb w hw
    refine ⟨⟨linear_recurrence_eq_lem_372, linear_recurrence_eq_lem_500, ?_⟩, core_arithmetic_le_of_matrix_zmod_lem⟩
    rintro (j | j)
    · rw [← core_arithmetic_eq_lem_21820 (.inl j), ← hξ, ← linear_recurrence_eq_lem_486]; rfl
    · rw [← core_arithmetic_eq_lem_21820 (.inr j), ← hgm]; rfl
  · rw [ga, polynomialRingsDef_692, Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6)]
  · have h1 : fderiv ℂ (fun w => ξ w ∘ C.f) a z = 0 := by
      rw [show (fun w => ξ w ∘ C.f) = fun w p => ξ w (C.f p) from rfl,
        fderiv_pi fun p => (matrix_linear_eq_lem_6810 _ (h_step_hyp_53830 (C.f p))).differentiableAt]
      exact funext fun p => h_step_hyp_50782 z hz _
    rw [hs, fderiv_comp a l1.differentiableAt h_step_hyp_36274.differentiableAt, ContinuousLinearMap.comp_apply, h1, map_zero]
  · refine polynomial_rings_prop_lem_2046 (ψ := fun w => (E w (Pi.single i 1) * (artinGaloisDef_1108 w)⁻¹) p q) ((hN _).1 ?_)
      (Filter.mem_of_superset (ball_mem_nhds a hε) fun w hw => congrFun (congrFun ((key w hw).2 i).symm p) q)
    simp only [hE, Matrix.mul_apply, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.inv_def,
      Ring.inverse_eq_inv, smul_eq_mul, of_apply, convexMeasureDef_96]
    exact sum_mem_lem_1854 _ fun l => 𝒩.mul_mem (𝒩.sub_mem ((h _ (matrix_linear_eq_lem_8260 p l)).1 i) (sum_mem_lem_1854 _ fun l' => 𝒩.mul_mem (matrix_linear_eq_lem_8260 p l')
      (sum_mem_lem_1854 _ fun k => 𝒩.mul_mem ((h _ (h_step_hyp_53830 _)).1 i) (h_step_hyp_53830 _))))
      (𝒩.mul_mem ((h _ (det_mem_of_matrix_lem_4 matrix_linear_eq_lem_8260).1).2.1 (ga ▸ diff_det_eq_of_matrix_lem_6)) ((det_mem_of_matrix_lem_4 matrix_linear_eq_lem_8260).2 l q))
  · have hz : ∀ j, (Pi.single (.inr i) 1 : d1 ⊕ d2 → ℂ) (.inl j) = 0 := fun j => Pi.single_eq_of_ne Sum.inl_ne_inr 1
    have deriv_norm_integral_le_lem : ∀ p q, (fun w => sym (τ w) p q) ∈ 𝒩 := fun p q => by
      by_cases e : p ≤ q
      · simp only [sym, of_apply, dif_pos e]; exact h_step_hyp_37134 _
      · simp only [sym, of_apply, dif_neg e]; exact h_step_hyp_37134 _
    rw [matrixLinearDef_800.2, hE, ← t2]
    simp only [h_step_hyp_50782 _ hz, zero_smul, Finset.sum_const_zero, Matrix.mul_zero, sub_zero]
    refine val_fld_4210 G _ artinGaloisDef_1108 τ a _ (fun p q x hx => by rw [hx]; exact matrix_linear_eq_lem_6810 _ (matrix_linear_eq_lem_8260 p q))
      (analyticAt_pi_iff.2 fun p => matrix_linear_eq_lem_6810 _ (h_step_hyp_37134 p)) ?_ (ga ▸ diff_det_eq_of_matrix_lem_6) ?_
    · refine (eventually_all.2 fun x : Fin G × Fin G => (h _ (𝒩.sub_mem (matrix_linear_eq_lem_8260 (.inl x.1) (.inr x.2))
        (sum_mem_lem_1854 Finset.univ fun l => 𝒩.mul_mem (deriv_norm_integral_le_lem x.1 l) (matrix_linear_eq_lem_8260 (.inr l) (.inr x.2))))).2.2.1 ?_).mono fun w hw =>
          Matrix.ext fun p q => sub_eq_zero.1 (hw (p, q))
      rw [← ga, ← t2] at flag
      exact sub_eq_zero.2 (congrFun (congrFun flag x.1) x.2)
    · rw [fderiv_pi fun p => (matrix_linear_eq_lem_6810 _ (h_step_hyp_37134 p)).differentiableAt]
      exact funext fun p => flat _ (h_step_hyp_37134 p) (by simpa only [t2] using hσ p) _ hz
  · have h1 : convexMeasureDef_96 ℂ artinGaloisDef_1108 a (fun i => δ (a i)) = y.map δ :=
      Matrix.ext fun i j => ((h _ (matrix_linear_eq_lem_8260 i j)).2.2.2 δ hδ).symm.trans (by rw [← ga]; rfl)
    have h2 : ∀ k, fderiv ℂ (fun w => ξ w (C.f k)) a (fun i => δ (a i)) • (of fun i j => ξ a (n k i j) : AbelianHeightsNs14 G ℂ) =
        δ (U.x v (C.f k)) • C.B k v := fun k => by
      rw [← (h _ (h_step_hyp_53830 (C.f k))).2.2.2 δ hδ, h_step_hyp_30086]
      congr 1
      exact Matrix.ext fun i j => (hn k i j v core_arithmetic_eq_lem_15176).symm
    rw [matrixLinearDef_800.1, hE, h1, ga]
    simp only [h2]
    rw [← e, sub_self, Matrix.zero_mul]

end OptimalSubvarieties.MatrixLinearNs1428.CoreArithmeticNs3312
