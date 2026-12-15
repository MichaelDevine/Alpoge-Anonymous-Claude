import Proofs.CoreArithmetic.PolynomialRingsNs1682MatrixLinearEq

noncomputable section

namespace Arithmetic2.PolynomialRingsNs1682

open Arithmetic2.ArtinGaloisNs2112

namespace PolynomialRingsNs1848

open MvPolynomial Arithmetic2.V.SchemeSetting

theorem schemes_curves_eq_of_scheme_lem_404 (matrixLinearDef_1286 : SchemesCurvesNs258) {L K : Type} [Field L] [Field K] [Algebra L K]
    {X : ArtinGaloisNs80 L K} {y : Fin (X.M + 1) → L} {b : Fin (X.M + 1)} (hy : IsArtinGaloisPropPred76 X y) (hb : y b ≠ 0)
    {r : K} {v v' : L} (h : HasValue X r y v) (h' : HasValue X r y v') : v = v' := by
  obtain ⟨q, ev, -, hiff⟩ := matrixLinearDef_1286 L K X y b hy hb
  obtain ⟨h1, rfl⟩ := (hiff r v).1 h
  obtain ⟨h2, rfl⟩ := (hiff r v').1 h'
  rfl

theorem artin_galois_eq_of_mvpoly_poly_lem_112 {R S : Type} [CommSemiring R] [CommSemiring S] [Algebra R S] {m : ℕ}
    {φ : MvPolynomial (Fin m) R} {e : ℕ} (hφ : φ.IsHomogeneous e) (c : S) (v : Fin m → S) :
    aeval (fun l => c * v l) φ = c ^ e * aeval v φ := by
  simp only [aeval_def, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    rw [hφ.degree_eq_sum_deg_support hd]
    exact (Finset.sum_subset (Finset.subset_univ _) (by intro i _ hi; simpa using hi)).symm
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem deriv_eq_of_mvpoly_poly_lem_214 {K : Type} [Field K] [Algebra ℂ K] {m : ℕ} (D : Derivation ℂ K K)
    (u : Fin m → K) (P : MvPolynomial (Fin m) ℂ) :
    D (aeval u P) = ∑ l, aeval u (pderiv l P) * D (u l) := by
  induction P using MvPolynomial.induction_on
  next a => simp
  next p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  next p n hp =>
    have h_step_hyp_58522 : ∀ x, aeval u (if n = x then p else 0) = if n = x then aeval u p else 0 :=
      fun x => by split_ifs <;> simp
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X,
      Pi.single_apply]
    simp [h_step_hyp_58522, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    ring_nf

theorem deriv_eq_of_mvpoly_poly_lem_136 {m : ℕ} (P : MvPolynomial (Fin m) ℂ) (y : Fin m → ℂ) :
    ∃ P' : (Fin m → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun y => aeval y P) P' y ∧
      ∀ v, P' v = ∑ l, aeval y (pderiv l P) * v l := by
  induction P using MvPolynomial.induction_on
  next a => exact ⟨0, (hasFDerivAt_const a y).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w => by simp), by simp⟩
  next p q hp hq =>
    obtain ⟨p', h1, h2⟩ := hp
    obtain ⟨q', h3, h4⟩ := hq
    exact ⟨p' + q', (h1.add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp),
      fun v => by simp [h2, h4, add_mul, Finset.sum_add_distrib]⟩
  next p n hp =>
    obtain ⟨p', h1, h2⟩ := hp
    refine ⟨aeval y p • ContinuousLinearMap.proj n + y n • p', ?_, fun v => ?_⟩
    · exact (h1.fun_mul (hasFDerivAt_apply n y)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w => by simp)
    · have h_step_hyp_58522 : ∀ x, eval y (if n = x then p else 0) = if n = x then eval y p else 0 :=
        fun x => by split_ifs <;> simp
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, h2, pderiv_mul, pderiv_X, Pi.single_apply]
      simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      simp [h_step_hyp_58522, ite_mul]
      ring_nf

theorem polynomial_rings_eq_of_mvpoly_poly_lem {m : ℕ} (P : MvPolynomial (Fin m) ℂ) {k : WithTop ℕ∞} :
    ContDiff ℂ k (fun y : Fin m → ℂ => aeval y P) := by
  induction P using MvPolynomial.induction_on
  next a => simpa using contDiff_const (c := a)
  next p q hp hq => simpa using hp.add hq
  next p n hp => simpa using hp.mul (contDiff_apply ℂ ℂ n)


theorem polynomial_rings_prop_lem_1418 (matrixLinearDef_1286 : SchemesCurvesNs258) {K : Type} [Field K] [Algebra ℂ K] {X : ArtinGaloisNs80 ℂ K} {n : ℕ}
    {b : Fin (X.M + 1)} {D : Fin n → Derivation ℂ K K} {z : Fin n → K} {U : Set (Fin n → ℂ)}
    {W : Set (Fin (X.M + 1) → ℂ)} {ψ : (Fin n → ℂ) → Fin (X.M + 1) → ℂ} {S : Set (Fin n → ℂ)}
    {r : K} {g : (Fin n → ℂ) → ℂ} (hc : IsChart X b D z U W ψ) (hS : IsOpen S) (hSU : S ⊆ U)
    (core_arithmetic_eq_lem_15176 : ∀ w ∈ S, HasValue X r (ψ w) (g w)) {polynomial_rings_lt_lem_158 : Fin n → ℂ} (hw0 : polynomial_rings_lt_lem_158 ∈ S) :
    ContDiffAt ℂ 1 g polynomial_rings_lt_lem_158 ∧ ∀ i, HasValue X (D i r) (ψ polynomial_rings_lt_lem_158) (fderiv ℂ g polynomial_rings_lt_lem_158 (Pi.single i 1)) := by
  obtain ⟨h_step_hyp_42188, polynomial_rings_eq_lem_496, -⟩ := hc.point polynomial_rings_lt_lem_158 (hSU hw0)
  obtain ⟨G, H, e, hG, hH, h_ne_zero_hyp_280, hr, -⟩ := core_arithmetic_eq_lem_15176 polynomial_rings_lt_lem_158 hw0
  obtain ⟨F, hF⟩ : ∃ F : (Fin n → ℂ) → ℂ, F = fun w => aeval (ψ w) G * (aeval (ψ w) H)⁻¹ :=
    ⟨_, rfl⟩
  have h_step_hyp_12358 : IsOpen (S ∩ ψ ⁻¹' {y | aeval y H ≠ 0}) :=
    (hc.smooth.continuousOn.mono hSU).isOpen_inter_preimage hS
      (isOpen_ne_fun (polynomial_rings_eq_of_mvpoly_poly_lem H (k := 0)).continuous continuous_const)
  have hloc : g =ᶠ[nhds polynomial_rings_lt_lem_158] F := by
    filter_upwards [h_step_hyp_12358.mem_nhds ⟨hw0, h_ne_zero_hyp_280⟩] with w hw
    obtain ⟨matrix_linear_exists_lem_288, hb, -⟩ := hc.point w (hSU hw.1)
    rw [hF]
    exact schemes_curves_eq_of_scheme_lem_404 matrixLinearDef_1286 matrix_linear_exists_lem_288 (by rw [hb]; exact one_ne_zero) (core_arithmetic_eq_lem_15176 w hw.1)
      ⟨G, H, e, hG, hH, hw.2, hr, div_eq_mul_inv _ _⟩
  have h_diff_on_diff_hyp_28 : ContDiffAt ℂ 1 ψ polynomial_rings_lt_lem_158 := hc.smooth.contDiffAt (hc.isOpen.1.mem_nhds (hSU hw0))
  have h_step_hyp_52948 : HasFDerivAt ψ (fderiv ℂ ψ polynomial_rings_lt_lem_158) polynomial_rings_lt_lem_158 := (h_diff_on_diff_hyp_28.differentiableAt one_ne_zero).hasFDerivAt
  have hFc : ContDiffAt ℂ 1 F polynomial_rings_lt_lem_158 := by
    rw [hF]
    exact ((polynomial_rings_eq_of_mvpoly_poly_lem G).comp_contDiffAt polynomial_rings_lt_lem_158 h_diff_on_diff_hyp_28).mul
      (((polynomial_rings_eq_of_mvpoly_poly_lem H).comp_contDiffAt polynomial_rings_lt_lem_158 h_diff_on_diff_hyp_28).inv h_ne_zero_hyp_280)
  refine ⟨hFc.congr_of_eventuallyEq hloc, fun i => ?_⟩
  obtain ⟨G', h_le_hyp_9870, h_step_hyp_34142⟩ := deriv_eq_of_mvpoly_poly_lem_136 G (ψ polynomial_rings_lt_lem_158)
  obtain ⟨H', h_step_hyp_58012, h_step_hyp_57982⟩ := deriv_eq_of_mvpoly_poly_lem_136 H (ψ polynomial_rings_lt_lem_158)
  have h_eq_hyp_9400 := h_le_hyp_9870.comp polynomial_rings_lt_lem_158 h_step_hyp_52948
  have h_eq_hyp_6058 := h_step_hyp_58012.comp polynomial_rings_lt_lem_158 h_step_hyp_52948
  have hinv := (hasFDerivAt_inv h_ne_zero_hyp_280).comp polynomial_rings_lt_lem_158 h_eq_hyp_6058
  have h_diff_hyp_104 := h_eq_hyp_9400.fun_mul hinv
  set h_eq_hyp_6418 : Fin (X.M + 1) → ℂ := fderiv ℂ ψ polynomial_rings_lt_lem_158 (Pi.single i 1) with hdψ
  have zmodDef_48 : fderiv ℂ g polynomial_rings_lt_lem_158 (Pi.single i 1) =
      (∑ l, aeval (ψ polynomial_rings_lt_lem_158) (pderiv l G) * h_eq_hyp_6418 l) * (aeval (ψ polynomial_rings_lt_lem_158) H)⁻¹ + aeval (ψ polynomial_rings_lt_lem_158) G *
        (-((aeval (ψ polynomial_rings_lt_lem_158) H)⁻¹ ^ 2) * ∑ l, aeval (ψ polynomial_rings_lt_lem_158) (pderiv l H) * h_eq_hyp_6418 l) := by
    have h_step_hyp_41260 := h_diff_hyp_104.congr_of_eventuallyEq (f₁ := F) (Filter.Eventually.of_forall fun w => by
      rw [hF]; rfl)
    rw [hloc.fderiv_eq, h_step_hyp_41260.fderiv]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      Function.comp_apply, h_step_hyp_34142, h_step_hyp_57982, hdψ]
    ring
  obtain ⟨q, ev, -, hiff⟩ := matrixLinearDef_1286 ℂ K X (ψ polynomial_rings_lt_lem_158) b h_step_hyp_42188 (by rw [polynomial_rings_eq_lem_496]; exact one_ne_zero)
  have hxb := X.x_ne b
  obtain ⟨u, hu⟩ : ∃ u : Fin (X.M + 1) → K, u = fun l => X.x l / X.x b := ⟨_, rfl⟩
  have hxu : (fun l => X.x b * u l) = X.x := by
    funext l; rw [hu]; field_simp
  have hA : aeval X.x G = X.x b ^ e * aeval u G := by
    rw [← artin_galois_eq_of_mvpoly_poly_lem_112 hG, hxu]
  have hB : aeval X.x H = X.x b ^ e * aeval u H := by
    rw [← artin_galois_eq_of_mvpoly_poly_lem_112 hH, hxu]
  have hr' : r = aeval u G * (aeval u H)⁻¹ := by
    rw [hr, hA, hB, mul_div_mul_left _ _ (pow_ne_zero _ hxb), div_eq_mul_inv]
  have hvu : ∀ l, HasValue X (u l) (ψ polynomial_rings_lt_lem_158) (ψ polynomial_rings_lt_lem_158 l) := fun l =>
    ⟨MvPolynomial.X l, MvPolynomial.X b, 1, isHomogeneous_X _ _, isHomogeneous_X _ _, by simp [polynomial_rings_eq_lem_496],
      by simp [hu], by simp [polynomial_rings_eq_lem_496]⟩
  have h_eq_hyp_6104 : ∀ l, HasValue X (D i (u l)) (ψ polynomial_rings_lt_lem_158) (h_eq_hyp_6418 l) := fun l => by
    rw [hu]; exact hc.deriv polynomial_rings_lt_lem_158 (hSU hw0) i l
  have hvb : HasValue X (aeval u H)⁻¹ (ψ polynomial_rings_lt_lem_158) (aeval (ψ polynomial_rings_lt_lem_158) H)⁻¹ := by
    refine ⟨MvPolynomial.X b ^ e, H, e, by simpa using (isHomogeneous_X ℂ b).pow e, hH, h_ne_zero_hyp_280, ?_, ?_⟩
    · rw [map_pow, aeval_X, hB, div_mul_cancel_left₀ (pow_ne_zero _ hxb)]
    · simp [polynomial_rings_eq_lem_496]
  choose h_eq_hyp_9392 h_step_hyp_25926 using fun l => (hiff _ _).1 (hvu l)
  choose h_finrank_le_hyp_74 h_step_hyp_17000 using fun l => (hiff _ _).1 (h_eq_hyp_6104 l)
  obtain ⟨hmb, h_step_hyp_22520⟩ := (hiff _ _).1 hvb
  let cont_eq_zero_lem : Fin (X.M + 1) → core_arithmetic_eq_lem_236 q := fun l => ⟨u l, h_eq_hyp_9392 l⟩
  let dq : Fin (X.M + 1) → core_arithmetic_eq_lem_236 q := fun l => ⟨D i (u l), h_finrank_le_hyp_74 l⟩
  let sumProdDef_16 : core_arithmetic_eq_lem_236 q := ⟨_, hmb⟩
  let E : core_arithmetic_eq_lem_236 q := (∑ l, aeval cont_eq_zero_lem (pderiv l G) * dq l) * sumProdDef_16 +
    aeval cont_eq_zero_lem G * (-(sumProdDef_16 ^ 2) * ∑ l, aeval cont_eq_zero_lem (pderiv l H) * dq l)
  have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ((aeval cont_eq_zero_lem P : core_arithmetic_eq_lem_236 q) : K) = aeval u P :=
    fun P => comp_aeval_apply cont_eq_zero_lem (core_arithmetic_eq_lem_236 q).val P
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (Fin (X.M + 1)) ℂ, ev (aeval cont_eq_zero_lem P) = aeval (ψ polynomial_rings_lt_lem_158) P := by
    intro P; rw [comp_aeval_apply, show (fun l => ev (cont_eq_zero_lem l)) = ψ polynomial_rings_lt_lem_158 from funext h_step_hyp_25926]
  have hE : D i r = (E : K) := by
    rw [hr', Derivation.leibniz, Derivation.leibniz_inv, deriv_eq_of_mvpoly_poly_lem_214, deriv_eq_of_mvpoly_poly_lem_214]
    simp only [E, smul_eq_mul]
    push_cast [hcoe]
    ring
  refine (hiff _ _).2 ⟨hE ▸ E.2, ?_⟩
  have hsub : (⟨D i r, hE ▸ E.2⟩ : core_arithmetic_eq_lem_236 q) = E := Subtype.ext hE
  rw [hsub, zmodDef_48]
  simp only [E, map_add, map_mul, map_neg, map_pow, map_sum, matrix_linear_eq_of_mvpoly_poly_lem_12]
  rw [h_step_hyp_22520]
  simp only [dq, h_step_hyp_17000]

end PolynomialRingsNs1848

theorem PolynomialRingsNs1848 : IsCoreArithmeticEqPred376 := by
  intro matrixLinearDef_1286 K _ _ X n b D z U W ψ S r g hc hS hSU core_arithmetic_eq_lem_15176
  exact ⟨fun w hw => (PolynomialRingsNs1848.polynomial_rings_prop_lem_1418 matrixLinearDef_1286 hc hS hSU core_arithmetic_eq_lem_15176 hw).1.contDiffWithinAt,
    fun w hw i => (PolynomialRingsNs1848.polynomial_rings_prop_lem_1418 matrixLinearDef_1286 hc hS hSU core_arithmetic_eq_lem_15176 hw).2 i⟩

end Arithmetic2.PolynomialRingsNs1682
