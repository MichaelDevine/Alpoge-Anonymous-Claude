import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440

noncomputable section

open scoped LaurentSeries
open Polynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs148.SchemesCurvesNs632
open Genus Genus.PolynomialRingsNs50

variable {R : Type} [CommRing R]

private def mvpolyPolyDef_654 : MvPolynomial (Fin 2) R →ₐ[R] R[X][X] := MvPolynomial.aeval ![C X, X]

private def mvpolyPolyDef_856 : R[X][X] →+* MvPolynomial (Fin 2) R :=
  eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1)

private theorem schemes_curves_eq_lem_1668 (p : R[X][X]) : mvpolyPolyDef_654 (mvpolyPolyDef_856 p) = p := by
  have h : (mvpolyPolyDef_654.toRingHom.comp mvpolyPolyDef_856 : R[X][X] →+* R[X][X]) = RingHom.id _ := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvpolyPolyDef_856, mvpolyPolyDef_654, Polynomial.algebraMap_apply]
    · simp [mvpolyPolyDef_856, mvpolyPolyDef_654]
    · simp [mvpolyPolyDef_856, mvpolyPolyDef_654]
  exact RingHom.congr_fun h p

private theorem mvpoly_poly_deriv_eq_lem_122 (G : MvPolynomial (Fin 2) R) :
    mvpolyPolyDef_654 (MvPolynomial.pderiv 1 G) = derivative (mvpolyPolyDef_654 G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [mvpolyPolyDef_654, Polynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul, derivative_mul, hp]
    fin_cases n <;> simp [mvpolyPolyDef_654, MvPolynomial.pderiv_X] <;> ring

private theorem mvpoly_poly_eq_lem_1466 {T : Type} [CommRing T] [Algebra R T] (y z : T) (G : MvPolynomial (Fin 2) R) :
    eval₂ (eval₂RingHom (algebraMap R T) y) z (mvpolyPolyDef_654 G) = MvPolynomial.aeval ![y, z] G := by
  have h : ((eval₂RingHom (eval₂RingHom (algebraMap R T) y) z).comp mvpolyPolyDef_654.toRingHom :
      MvPolynomial (Fin 2) R →+* T) = (MvPolynomial.aeval ![y, z]).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [mvpolyPolyDef_654, Polynomial.algebraMap_apply]
    · fin_cases i <;> simp [mvpolyPolyDef_654]
  exact RingHom.congr_fun h G

private theorem mvpoly_poly_eq_lem_1966 {T : Type} [CommRing T] [Algebra R T] (y z : T) (p : R[X][X]) :
    MvPolynomial.aeval ![y, z] (mvpolyPolyDef_856 p) = eval₂ (eval₂RingHom (algebraMap R T) y) z p := by
  have h : ((MvPolynomial.aeval ![y, z]).toRingHom.comp mvpolyPolyDef_856 : R[X][X] →+* T) =
      eval₂RingHom (eval₂RingHom (algebraMap R T) y) z := by
    refine Polynomial.ringHom_ext' (Polynomial.ringHom_ext' ?_ ?_) ?_
    · ext r
      simp [mvpolyPolyDef_856]
    · simp [mvpolyPolyDef_856]
    · simp [mvpolyPolyDef_856]
  exact RingHom.congr_fun h p

private theorem mvpoly_poly_eq_lem_2546 (m : Fin 2 →₀ ℕ) (c : R) :
    mvpolyPolyDef_654 (MvPolynomial.monomial m c) = C (C c * X ^ (m 0)) * X ^ (m 1) := by
  simp only [mvpolyPolyDef_654, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.algebraMap_apply, C_mul, C_pow,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

private theorem schemes_curves_prop_of_mvpoly_poly_lem_24 {a b : ℕ} (ha : 0 < a) {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R}
    (hF : IsMvpolyPolySuppEqZeroPred a b y z F) : (mvpolyPolyDef_654 F).Monic := by
  classical
  obtain ⟨G, hG⟩ : ∃ G, G = F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b := ⟨_, rfl⟩
  have hFG : F = MvPolynomial.X 1 ^ a + (G - MvPolynomial.X 0 ^ b) := by rw [hG]; ring
  have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_654 G).degree < a := by
    rw [G.as_sum, map_sum]
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 ?_)
    intro m hm
    have hw := hF.2 m (hG ▸ hm)
    have hm1 : m 1 < a := by
      by_contra h
      push Not at h
      have : a * b ≤ m 1 * b := Nat.mul_le_mul_right _ h
      omega
    rw [mvpoly_poly_eq_lem_2546]
    exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le _ _) (by exact_mod_cast hm1)
  have h_step_hyp_61424 : (mvpolyPolyDef_654 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R)).degree < a := by
    have : mvpolyPolyDef_654 (MvPolynomial.X 0 ^ b : MvPolynomial (Fin 2) R) = C (X ^ b) := by simp [mvpolyPolyDef_654, C_pow]
    rw [this]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast ha)
  have hX1 : mvpolyPolyDef_654 (MvPolynomial.X 1 ^ a : MvPolynomial (Fin 2) R) = X ^ a := by
    simp [mvpolyPolyDef_654]
  rw [hFG, map_add, map_sub, hX1]
  exact monic_X_pow_add (lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt IsPolyCoeffNatDegLePred6 h_step_hyp_61424))

private theorem schemes_curves_prop_lem_294 (T : Type) [CommRing T] [Algebra R T] [Subsingleton T] :
    Algebra.Smooth R T := by
  rw [← RingHom.smooth_algebraMap]
  let ψ : Localization.Away (0 : R) →+* T :=
    IsLocalization.Away.lift (0 : R) (g := algebraMap R T) (isUnit_of_subsingleton _)
  have hψ : Function.Bijective ψ := by
    have : Subsingleton (Localization.Away (0 : R)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (0 : R)) ⟨1, pow_one _⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun t => ⟨0, Subsingleton.elim _ _⟩⟩
  have h : algebraMap R T = ψ.comp (algebraMap R (Localization.Away (0 : R))) :=
    RingHom.ext fun _ => Subsingleton.elim _ _
  rw [h]
  exact (RingHom.Smooth.holdsForLocalizationAway _ (0 : R)).comp (RingHom.Smooth.of_bijective hψ)

set_option maxHeartbeats 800000 in
theorem mvpoly_poly_prop_lem_282 (hS : WittSubspaceNs56) [IsDomain R] {g : ℕ} {D : CoreArithmeticNs2430 R g} {a b : ℕ} (ha : 0 < a)
    (hb : 0 < b) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : y ∈ D.ring) (hz : z ∈ D.ring) (h_step_hyp_56996 : CoreArithmeticEchelonNs2 a y)
    (h_norm_sum_le_hyp_2 : CoreArithmeticEchelonNs2 b z) {F : MvPolynomial (Fin 2) R} (hF : IsMvpolyPolySuppEqZeroPred a b y z F)
    (h_diff_on_diff_eventually_hyp : ∀ x ∈ D.ring, MvPolynomial.aeval ![y, z] (MvPolynomial.pderiv 1 F) * x ∈
      Algebra.adjoin R ({y, z} : Set R⸨X⸩)) :
    Algebra.Smooth R (Localization.Away
      (MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F))) := by
  classical
  set P : D.ring := MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] (MvPolynomial.pderiv 1 F) with h_step_hyp_50862
  have hcoe : ∀ G : MvPolynomial (Fin 2) R,
      ((MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G : D.ring) : R⸨X⸩) = MvPolynomial.aeval ![y, z] G := by
    intro G
    have core_arithmetic_eq_lem_15176 : (fun i => D.ring.val (![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] i)) = ![y, z] := by
      funext i
      fin_cases i <;> rfl
    change D.ring.val _ = _
    rw [MvPolynomial.comp_aeval_apply, core_arithmetic_eq_lem_15176]
  by_cases hP0 : P = 0
  · have : Subsingleton (Localization.Away P) :=
      IsLocalization.subsingleton (M := Submonoid.powers P) ⟨1, by simp [hP0]⟩
    exact schemes_curves_prop_lem_294 _
  set T := Localization.Away P
  set sqrtDef_16 : T := algebraMap D.ring T ⟨y, hy⟩
  set coreArithmeticDef_1264 : T := algebraMap D.ring T ⟨z, hz⟩
  let _ : Algebra R[X] T := (eval₂RingHom (algebraMap R T) sqrtDef_16).toAlgebra
  have hST : algebraMap R[X] T = eval₂RingHom (algebraMap R T) sqrtDef_16 := rfl
  have : IsScalarTower R R[X] T := IsScalarTower.of_algebraMap_eq fun r => by
    rw [hST, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, coe_eval₂RingHom, eval₂_C]
  let ev : R[X][X] →+* D.ring := eval₂RingHom (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) ⟨z, hz⟩
  have hcomp : (algebraMap D.ring T).comp (eval₂RingHom (algebraMap R D.ring) ⟨y, hy⟩) = algebraMap R[X] T := by
    refine Polynomial.ringHom_ext' ?_ ?_
    · ext r
      simp [hST, ← IsScalarTower.algebraMap_apply]
    · simp [hST, sqrtDef_16]
  have key : ∀ p : R[X][X], aeval coreArithmeticDef_1264 p = algebraMap D.ring T (ev p) := by
    intro p
    rw [aeval_def, ← hcomp]
    exact (Polynomial.hom_eval₂ p _ _ _).symm
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ G : MvPolynomial (Fin 2) R, ev (mvpolyPolyDef_654 G) = MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] G :=
    fun G => mvpoly_poly_eq_lem_1466 _ _ G
  let MatrixLinearNs1438 : StandardEtalePair R[X] :=
    { f := mvpolyPolyDef_654 F, monic_f := schemes_curves_prop_of_mvpoly_poly_lem_24 ha hF, g := derivative (mvpolyPolyDef_654 F), cond := ⟨1, 0, 1, by ring⟩ }
  have h_step_hyp_13988 : aeval coreArithmeticDef_1264 MatrixLinearNs1438.g = algebraMap D.ring T P := by
    change aeval coreArithmeticDef_1264 (derivative (mvpolyPolyDef_654 F)) = _
    rw [key, ← mvpoly_poly_deriv_eq_lem_122, matrix_linear_eq_of_mvpoly_poly_lem_12]
  have mvpoly_poly_coeff_eq_lem_106 : MatrixLinearNs1438.HasMap coreArithmeticDef_1264 := by
    refine ⟨?_, ?_⟩
    · change aeval coreArithmeticDef_1264 (mvpolyPolyDef_654 F) = 0
      rw [key, matrix_linear_eq_of_mvpoly_poly_lem_12]
      have h0 : MvPolynomial.aeval ![(⟨y, hy⟩ : D.ring), ⟨z, hz⟩] F = 0 := Subtype.ext (by rw [hcoe]; exact hF.1)
      rw [h0, map_zero]
    · rw [h_step_hyp_13988]
      exact IsLocalization.Away.algebraMap_isUnit P
  let φ := MatrixLinearNs1438.lift coreArithmeticDef_1264 mvpoly_poly_coeff_eq_lem_106
  have h_inj_hyp_200 : Function.Injective (algebraMap D.ring T) :=
    IsLocalization.injective T (powers_le_nonZeroDivisors_of_noZeroDivisors hP0)
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    let CoreArithmeticInjNs2 : StandardEtalePresentation R[X] MatrixLinearNs1438.Ring :=
      { P := MatrixLinearNs1438, x := MatrixLinearNs1438.X, hasMap := MatrixLinearNs1438.hasMap_X, lift_bijective := by
          rw [MatrixLinearNs1438.lift_X_left]
          exact Function.bijective_id }
    obtain ⟨p, n, hpn⟩ := CoreArithmeticInjNs2.exists_mul_aeval_x_g_pow_eq_aeval_x w
    have h1 : aeval coreArithmeticDef_1264 p = 0 := by
      have := congrArg φ hpn
      rw [map_mul, hw, zero_mul, ← Polynomial.aeval_algHom_apply] at this
      have hx : φ CoreArithmeticInjNs2.x = coreArithmeticDef_1264 := MatrixLinearNs1438.lift_X coreArithmeticDef_1264 mvpoly_poly_coeff_eq_lem_106
      rw [hx] at this
      exact this.symm
    rw [key] at h1
    have h2 : ev p = 0 := h_inj_hyp_200 (by rw [h1, map_zero])
    have h3 : MvPolynomial.aeval ![y, z] (mvpolyPolyDef_856 p) = 0 := by
      rw [← hcoe, mvpoly_poly_eq_lem_1966]
      exact congrArg Subtype.val h2
    have h4 : mvpolyPolyDef_654 F ∣ p := by
      have := (hS.relation R a b y z ha hb hab h_step_hyp_56996 h_norm_sum_le_hyp_2).2.2.1 F (mvpolyPolyDef_856 p) hF h3
      simpa [schemes_curves_eq_lem_1668] using map_dvd mvpolyPolyDef_654 this
    obtain ⟨c, rfl⟩ := h4
    have h5 : aeval MatrixLinearNs1438.X (mvpolyPolyDef_654 F * c) = 0 := by
      rw [map_mul]
      have : aeval MatrixLinearNs1438.X MatrixLinearNs1438.f = 0 := MatrixLinearNs1438.hasMap_X.1
      rw [show MatrixLinearNs1438.f = mvpolyPolyDef_654 F from rfl] at this
      rw [this, zero_mul]
    have core_arithmetic_eq_lem_23628 : w * aeval MatrixLinearNs1438.X MatrixLinearNs1438.g ^ n = 0 := by rw [show CoreArithmeticInjNs2.g = MatrixLinearNs1438.g from rfl, show CoreArithmeticInjNs2.x = MatrixLinearNs1438.X from rfl] at hpn; rw [hpn, h5]
    exact ((MatrixLinearNs1438.hasMap_X.2.pow n).mul_left_eq_zero).1 core_arithmetic_eq_lem_23628
  have hsurj : Function.Surjective φ := by
    have hAB : Algebra.adjoin R ({y, z} : Set R⸨X⸩) ≤ D.ring :=
      Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨hy, Set.singleton_subset_iff.2 hz⟩)
    have hA : ∀ c (hc : c ∈ Algebra.adjoin R ({y, z} : Set R⸨X⸩)),
        algebraMap D.ring T ⟨c, hAB hc⟩ ∈ φ.range := by
      intro c hc
      induction hc using Algebra.adjoin_induction with
      | mem c hc =>
        rcases hc with rfl | rfl
        · exact ⟨algebraMap R[X] MatrixLinearNs1438.Ring X, (φ.commutes X).trans (by rw [hST, coe_eval₂RingHom, eval₂_X])⟩
        · exact ⟨MatrixLinearNs1438.X, MatrixLinearNs1438.lift_X coreArithmeticDef_1264 mvpoly_poly_coeff_eq_lem_106⟩
      | algebraMap r =>
        refine ⟨algebraMap R[X] MatrixLinearNs1438.Ring (C r), (φ.commutes (C r)).trans ?_⟩
        rw [hST, coe_eval₂RingHom, eval₂_C, IsScalarTower.algebraMap_apply R D.ring T]
        rfl
      | add c d hc hd h_eq_hyp_5826 h_step_hyp_6462 =>
        have : (⟨c + d, hAB (add_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ + ⟨d, hAB hd⟩ := rfl
        rw [this, map_add]
        exact add_mem h_eq_hyp_5826 h_step_hyp_6462
      | mul c d hc hd h_eq_hyp_5826 h_step_hyp_6462 =>
        have : (⟨c * d, hAB (mul_mem hc hd)⟩ : D.ring) = ⟨c, hAB hc⟩ * ⟨d, hAB hd⟩ := rfl
        rw [this, map_mul]
        exact mul_mem h_eq_hyp_5826 h_step_hyp_6462
    obtain ⟨L, hL⟩ : ∃ L, algebraMap D.ring T P * L = 1 ∧ L ∈ φ.range := by
      refine ⟨φ ↑MatrixLinearNs1438.hasMap_X.2.unit⁻¹, ?_, ⟨_, rfl⟩⟩
      rw [← h_step_hyp_13988]
      have hx : φ MatrixLinearNs1438.X = coreArithmeticDef_1264 := MatrixLinearNs1438.lift_X coreArithmeticDef_1264 mvpoly_poly_coeff_eq_lem_106
      rw [← hx, Polynomial.aeval_algHom_apply, ← map_mul, IsUnit.mul_val_inv, map_one]
    have hb' : ∀ x : D.ring, algebraMap D.ring T x ∈ φ.range := by
      intro x
      have hx := h_diff_on_diff_eventually_hyp x x.2
      have hPx : (⟨_, hAB hx⟩ : D.ring) = P * x :=
        Subtype.ext (by rw [Subalgebra.coe_mul, h_step_hyp_50862, hcoe])
      have h1 := hA _ hx
      rw [hPx] at h1
      have : algebraMap D.ring T x = algebraMap D.ring T (P * x) * L := by
        rw [map_mul, mul_comm (algebraMap D.ring T P), mul_assoc, hL.1, mul_one]
      rw [this]
      exact mul_mem h1 hL.2
    intro t
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers P) t
    obtain ⟨n, hn⟩ := s.2
    have : IsLocalization.mk' T x s = algebraMap D.ring T x * L ^ n := by
      rw [IsLocalization.mk'_eq_iff_eq_mul, ← hn, mul_assoc, map_pow, ← mul_pow, mul_comm L, hL.1, one_pow,
        mul_one]
    change ∃ a, φ a = IsLocalization.mk' T x s
    rw [this]
    exact mul_mem (hb' x) (pow_mem hL.2 n)
  have e : MatrixLinearNs1438.Ring ≃ₐ[R[X]] T := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have : Algebra.Smooth R[X] T := Algebra.Smooth.of_equiv e
  have : Algebra.Smooth R R[X] := Algebra.Smooth.of_equiv (MvPolynomial.uniqueAlgEquiv R Unit)
  exact Algebra.Smooth.comp R R[X] T

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.MatrixLinearNs148.SchemesCurvesNs632
