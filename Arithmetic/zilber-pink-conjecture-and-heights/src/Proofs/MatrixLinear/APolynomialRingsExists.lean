import Proofs.MatrixLinear.AMatrixLinearEqPart8
import Proofs.PolynomialRings.AMvpolyPolyCoeff
import Proofs.PolynomialRings.PolynomialRingsNs1828MatrixLinear1292
import Proofs.MatrixLinear.PolynomialRingsNs2178ZmodLePred10

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem polynomial_rings_exists_lem (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) {c : ℂ} (h : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ PolynomialRingsNs2, σ a = a) → σ c = c) : c ∈ PolynomialRingsNs2 := by_contra fun n => by
  haveI : Countable PolynomialRingsNs2 := W.PolynomialRingsNs2178.IsZmodLePred10
  haveI := W.PolynomialRingsNs2178.mvpoly_poly_eq_lem_1628 PolynomialRingsNs2
  have k : ∀ c ∉ PolynomialRingsNs2, Function.Injective (Polynomial.aeval c : Polynomial PolynomialRingsNs2 →ₐ[PolynomialRingsNs2] ℂ).toRingHom := fun c n =>
    transcendental_iff_injective.1 fun a => n (matrix_linear_iff_lem_862.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (a.restrictScalars ℤ)))
  obtain ⟨σ, e⟩ := W.PolynomialRingsNs2178.matrix_exists_lem_184 aut _ _ (k c n) (k (c + 1) fun m => n ((add_mem_cancel_right (one_mem _)).1 m))
  exact one_ne_zero (left_eq_add.1 ((h σ fun a m => show σ (algebraMap PolynomialRingsNs2 ℂ ⟨a, m⟩) = algebraMap PolynomialRingsNs2 ℂ ⟨a, m⟩ by
    simpa using e (.C ⟨a, m⟩)).symm.trans (by simpa using e .X)))
section
variable {σ R : Type} [Fintype σ] [CommRing R] [Algebra ℂ R] {V : ℕ → Submodule ℂ R} {x : σ → R} {δ : σ → Derivation ℂ R R}
  {𝔇 : MvPolynomial σ ℂ} {d q : ℕ} (h : PolynomialRingsNs748 V x δ 𝔇 d)
include h
theorem IsAbelianHeightsLePred24 (i₀ : σ) {G : σ → R} (m : ∀ i, G i ∈ V q) (e : ∀ j, G i₀ * x j ^ q = G j * x i₀ ^ q) : ∃ c : ℂ, G i₀ = c • x i₀ ^ q := by
  haveI := h.dom.1
  have x0 : ∀ i, algebraMap R (FractionRing R) (x i) ^ q ≠ 0 := fun i => pow_ne_zero _
    ((map_ne_zero_iff _ (IsFractionRing.injective R _)).2 ((mvpoly_poly_val_le_lem h).ne_zero i))
  have i : IsIntegral ℂ (algebraMap R (FractionRing R) (G i₀) / algebraMap R _ (x i₀) ^ q) := by_contra fun n => by
    obtain ⟨O, o, n⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn (R := (integralClosure ℂ _).toSubring) n
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v : Valuation R O.ValueGroup, ∀ r, O.valuation (algebraMap R _ r) = v r := ⟨O.valuation.comap _, fun _ => rfl⟩
    obtain ⟨j, -, hj⟩ := Finset.univ.exists_max_image (fun i => v (x i)) ⟨i₀, Finset.mem_univ _⟩
    rw [(div_eq_div_iff (x0 i₀) (x0 j)).2 (by simpa only [map_mul, map_pow] using congrArg (algebraMap R (FractionRing R)) (e j)),
      ← O.valuation_le_one_iff, map_div₀, map_pow, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176] at n
    have lt : v (x j) ^ q < v (G j) := lt_of_not_ge fun l => n (div_le_one_of_le₀ l zero_le)
    have t0 := zero_le.trans_lt lt
    have mvpolyPolyDef_182 : ∀ μ, v (aeval x (monomial μ (1 : ℂ))) ≤ v (x j) ^ μ.degree := fun μ => by
      induction μ using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ← one_mul (1 : ℂ), ← monomial_mul, map_mul, map_mul, pow_add]; exact mul_le_mul' ha hb
      | single i n =>
        rw [← X_pow_eq_monomial, map_pow, aeval_X, Finsupp.degree_single, map_pow]
        exact pow_le_pow_left' (hj i (Finset.mem_univ _)) n
    obtain ⟨P, p1, p2⟩ := h.dom.2 (G j)
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.coeff_natDegree, map_one, one_mul, Finset.sum_range] at p2
    refine (map_pow v (G j) P.natDegree).not_lt (AddSubmonoid.closure_induction (motive := fun r _ => v r < v (G j) ^ P.natDegree) ?_
      (v.map_zero.trans_lt (pow_pos t0 _)) (fun _ _ _ _ => v.map_add_lt) (combinatorics_graph_eq_lem_1126 h ⊤ (φ := fun i : Fin P.natDegree => G j ^ i.1)
        (fun i => abs_exists_lem_200 h (m j) i) (abs_exists_lem_200 h (m j) _) (fun i => -P.coeff i) (by
          simp only [map_neg, neg_mul, Finset.sum_neg_distrib]; exact neg_eq_of_add_eq_zero_right p2)))
    rintro _ ⟨c, -, _, ⟨i, μ, e, rfl⟩, rfl⟩
    obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_lt i.2
    replace e : μ.degree + i * q = (i + l + 1) * q := e.trans (congrArg (· * q) hl)
    rw [Algebra.smul_def, map_mul, map_mul, map_pow]
    generalize i.1 = a at e hl
    refine (mul_le_of_le_one_left' ((core_arithmetic_eq_lem_15176 _).ge.trans ((O.valuation_le_one_iff _).2 (o isIntegral_algebraMap)))).trans_lt ?_
    rw [hl, add_assoc, add_comm, pow_add]
    exact mul_lt_mul_of_pos_right ((mvpolyPolyDef_182 μ).trans_lt (by
      rw [show μ.degree = q * (l + 1) by linarith, pow_mul]; exact pow_lt_pow_left₀ lt zero_le l.succ_ne_zero)) (pow_pos t0 _)
  obtain ⟨c, e⟩ := minpoly.mem_range_of_degree_eq_one ℂ _ (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible i))
  exact ⟨c, IsFractionRing.injective R (FractionRing R) (by
    rw [Algebra.smul_def, map_mul, map_pow, ← IsScalarTower.algebraMap_apply, e, div_mul_cancel₀ _ (x0 i₀)])⟩
theorem matrix_eq_lem_1402 (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) {I : Type} (t : I → R) (H : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ PolynomialRingsNs2, τ a = a) → ∃ χ : ℂ, χ ≠ 0 ∧ ∀ i
    (P : Polynomial (MvPolynomial σ ℂ)), P.eval₂ (aeval x).toRingHom (t i) = 0 →
      (P.map (map τ.toRingHom)).eval₂ (aeval x).toRingHom (χ • t i) = 0) : ∃ ρ : ℂ, ρ ≠ 0 ∧ ∀ i, MatrixLinearNs2282 x PolynomialRingsNs2 (ρ • t i) :=
  prime_val_lt_lem_2 h PolynomialRingsNs2 fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e e₀ => by
  have I := fun r : R => Algebra.IsIntegral.isIntegral (R := MvPolynomial σ ℂ) r
  have matrix_linear_le_lem_2338 : ∀ (c : ℂ) (r : R), (C c : MvPolynomial σ ℂ) • r = c • r := fun c r => by simp [Algebra.smul_def, e]
  have mp : ∀ c ≠ 0, ∀ r : R, minpoly (MvPolynomial σ ℂ) (c • r) = (minpoly _ r).scaleRoots (C c) := fun c c0 r =>
    matrix_linear_le_lem_2338 c r ▸ IsIntegrallyClosed.minpoly_smul (C_ne_zero.2 c0) (I r)
  rw [← e] at H
  choose! χ prop_fld_28 H using H
  have co : ∀ τ : ℂ ≃+* ℂ, (∀ a ∈ PolynomialRingsNs2, τ a = a) → ∀ i m μ, τ (((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ) =
      χ τ ^ ((minpoly (MvPolynomial σ ℂ) (t i)).natDegree - m) * ((minpoly (MvPolynomial σ ℂ) (t i)).coeff m).coeff μ :=
    fun τ a i m μ => by
    have := Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (I _)) ((minpoly.monic (I _)).map _)
      (minpoly.isIntegrallyClosed_dvd (I _) (H τ a i _ (minpoly.aeval _ _)))
      (by rw [mp _ (prop_fld_28 τ a), Polynomial.natDegree_scaleRoots]; exact Polynomial.natDegree_map_le)
    rw [← coeff_C_mul, map_pow, mul_comm, ← Polynomial.coeff_scaleRoots, ← mp _ (prop_fld_28 τ a), ← this, Polynomial.coeff_map, coeff_map]
    rfl
  by_cases! z : ∀ i, t i = 0
  · exact ⟨1, one_ne_zero, fun i => by rw [z, smul_zero]; exact (matrixDetDef_42 x PolynomialRingsNs2).isIntegralElem_zero⟩
  obtain ⟨i₀, z⟩ := z
  obtain ⟨μ₀, c0⟩ := ne_zero_iff.1 fun o : (minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0 = 0 => z (by
    simpa using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero (Polynomial.irreducible_X.dvd_symm (minpoly.irreducible (I _))
      (Polynomial.X_dvd_iff.2 o)) (minpoly.aeval _ (t i₀)))
  have n0 := minpoly.natDegree_pos (I (t i₀))
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (((minpoly (MvPolynomial σ ℂ) (t i₀)).coeff 0).coeff μ₀)⁻¹ n0
  have IsCoreArithmeticExistsPred468 := ne_zero_pow n0.ne' (hρ.trans_ne (inv_ne_zero c0))
  refine ⟨ρ, IsCoreArithmeticExistsPred468, fun i => ?_⟩
  obtain ⟨Q, witt_subspace_eq_lem_336, -, core_arithmetic_exists_lem_182⟩ := Polynomial.lifts_and_natDegree_eq_and_monic ((Polynomial.lifts_iff_coeff_lifts (f := map PolynomialRingsNs2.subtype) _).2
    fun m => mem_range_map_iff_coeffs_subset.2 fun c hc => ⟨⟨c, matrix_linear_le_lem_1766 c (IsIntegral.of_pow n0 (isIntegral_algebraMap
      (x := (⟨c ^ (minpoly (MvPolynomial σ ℂ) (t i₀)).natDegree, polynomial_rings_exists_lem aut fun τ a => by
        obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 hc
        have := congrArg τ hρ
        rw [map_inv₀, co τ a, Nat.sub_zero, mul_inv, ← hρ, map_pow, eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (prop_fld_28 τ a)), ← mul_pow] at this
        rw [mp ρ IsCoreArithmeticExistsPred468, Polynomial.coeff_scaleRoots, mul_comm, ← map_pow C, coeff_C_mul, map_pow, map_mul, co τ a, map_pow,
          ← mul_assoc, ← mul_pow, mul_comm (τ ρ), mul_pow, pow_right_comm, this, pow_right_comm, mul_pow]⟩ : PolynomialRingsNs2))))⟩, rfl⟩)
    (minpoly.monic (I (ρ • t i)))
  exact ⟨Q, core_arithmetic_exists_lem_182, by rw [mvpoly_poly_eq_lem_1838, ← Polynomial.eval₂_map, witt_subspace_eq_lem_336, ← e]; exact minpoly.aeval _ _⟩
end
theorem matrix_linear_eq_of_mvpoly_poly_lem_364 {κ : Type} (τ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) {u v : κ → ℂ} {a : ℂ}
    (e : τ ∘ u = a • v) : τ (eval u P) = a ^ j * eval v (map τ.toRingHom P) := by
  rw [show τ (eval u P) = _ from map_eval τ.toRingHom u P, show τ.toRingHom ∘ u = _ from e]
  exact W.ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) (h.map _) a v
theorem matrixLinearDef_962 {κ : Type} (τ : ℂ ≃+* ℂ) {u v : κ → ℂ} (h : MatrixLinearNs2372.ConvexMeasureNs1122 (fun i => τ.symm (v i)) u) : ∃ a : ℂ, a ≠ 0 ∧ τ ∘ u = a • v :=
  h.elim fun a e => ⟨τ a, (_root_.map_ne_zero τ).2 e.1, funext fun i => by simp [e.2]⟩
open PolynomialRingsNs606.PolynomialRingsNs1828 Z.ConvexMeasureSitesNs
section
variable {D : PolynomialRingsNs280} {Γ : Subgroup (matrixLinearDef_768 D.n)} {M w : ℕ}
theorem hom (h_step_hyp_16790 : IsSumIffPred12) : ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k, ∀ r ∈ complexAnalyticDef_90 M w Γ k, ∀ (y : D.X) t, matrixLinearDef_252 y t r = t ^ k * matrixLinearDef_252 y 1 r :=
  fun Γ l k r m y t => (congrFun (((h_step_hyp_16790 D M w).2.2.2.2 Γ l k r).1 m).2 (y, t)).trans (congrArg _ (matrix_linear_eq_lem_10554 y.2 r))
theorem expDef_4 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_16790 : IsSumIffPred12) (lv : PolynomialRingsNs606.ConvexMeasureCellNs8 D Γ M) : ∃ (I : Type) (_ : Fintype I)
    (ε : I → D.X → ℂ → PolynomialRingsNs1660 D M w →ₐ[ℂ] ℂ), (∀ Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, Γ ≤ Γ' → ∀ k, ∀ r ∈ complexAnalyticDef_90 M w Γ' k, ∀ i y t, ε i y t r = matrixLinearDef_252 y t r) ∧
      (∃ i, ∀ k, ∀ r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k, ∀ y t, ε i y t r = matrixLinearDef_252 y t r) ∧ ∀ k, ∀ u ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k,
        (∃ u' ∈ complexAnalyticDef_90 M w Γ k, ∀ y t, matrixLinearDef_252 y t u' = ∑ i, ε i y t u) ∧ ∀ i, ∃ v : PolynomialRingsNs1660 D M w, ∀ y t, matrixLinearDef_252 y t v = ε i y t u := by
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  have core_arithmetic_le_lem_1308 := lv.2.2.1.trans lv.2.2.2
  have polynomial_rings_iff_lem_218 := fun Γ l k r => ((h_step_hyp_16790 D M w).2.2.2.2 Γ l k r).1
  obtain ⟨I, _, γ, h_mem_hyp_2934, h_step_hyp_49720, h_step_hyp_29354⟩ := artin_galois_prop_lem_1718 lv.1 (le_refl (D.core_arithmetic_eq_of_matrix_lem_476 M)) lv.2.2.2
  obtain ⟨ε, hε⟩ : ∃ ε : I → D.X → ℂ → PolynomialRingsNs1660 D M w →ₐ[ℂ] ℂ, ∀ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ k, ∀ r ∈ complexAnalyticDef_90 M w Γ k, ∀ i y t,
      ε i y t r = t ^ k * MatrixLinearNs826.idealIdealDef D (L.artinGaloisDef_1108 ℝ (γ i)) (w * k) (polynomial_rings_eq_lem_74 r) y :=
    ⟨fun i y t => matrixLinearDef_252 ⟨_, polynomial_rings_mem_lem_224 (lv.2.2.2 (h_mem_hyp_2934 i)) y.2⟩ (t / D.detDef_26 ((L.artinGaloisDef_1108 ℝ (γ i)).map Complex.ofReal) y ^ w), fun Γ l k r m i y t => by
      rw [hom h_step_hyp_16790 Γ l k r m, ← matrix_linear_eq_lem_10554, div_pow, ← pow_mul, div_mul_eq_mul_div, mul_div_assoc]; rfl⟩
  have core_arithmetic_iff_lem_206 : ∀ Γ' ≤ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ i, γ i ∈ Γ' → ∀ k, ∀ r ∈ complexAnalyticDef_90 M w Γ' k, ∀ y t, ε i y t r = matrixLinearDef_252 y t r := fun Γ' l i l' k r m y t => by
    rw [hε _ l k r m, hom h_step_hyp_16790 _ l k r m, ← matrix_linear_eq_lem_10554 y.2]
    refine congrArg _ ((div_eq_iff (pow_ne_zero _ (MatrixLinearNs826.K.IsAbsPropPred42 cn (MatrixLinearNs826.K.det_eq_lem_310 cn (l l')) y.2).1)).2
      (((polynomial_rings_iff_lem_218 _ l k r m).1.2 _ l' y y.2).trans ((mul_comm _ _).trans ?_)))
    exact congrArg (fun A => _ * D.detDef_26 A y ^ _) (Matrix.ext fun _ _ => (Complex.ofReal_intCast _).symm)
  refine ⟨I, inferInstance, ε, fun Γ' l l' k r m i => core_arithmetic_iff_lem_206 Γ' l i (l' (h_mem_hyp_2934 i)) k r m, (h_step_hyp_49720 1 (one_mem _)).imp fun i a =>
    core_arithmetic_iff_lem_206 _ core_arithmetic_le_lem_1308 i (inv_mem_iff.1 (one_mul (γ i)⁻¹ ▸ a)), fun k u m => ⟨(mk lv (trace cn c lv.2.2.2 h_mem_hyp_2934 h_step_hyp_49720 h_step_hyp_29354 (polynomial_rings_iff_lem_218 _ core_arithmetic_le_lem_1308 _ u m).1)).imp
      fun u' a => ⟨a.1, fun y t => ?_⟩, fun i => (mk ⟨lv.1, lv.2.1, le_rfl, core_arithmetic_le_lem_1308⟩ (polynomial_rings_exists_lem_452 cn c (lv.2.2.2 (h_mem_hyp_2934 i))
        (polynomial_rings_iff_lem_218 _ core_arithmetic_le_lem_1308 _ u m).1)).imp fun v a y t => by rw [hom h_step_hyp_16790 _ core_arithmetic_le_lem_1308 _ _ a.1, a.2, hε _ core_arithmetic_le_lem_1308 _ u m]⟩⟩
  simp only [hom h_step_hyp_16790 _ lv.2.2.2 _ _ a.1 y t, a.2, hε _ core_arithmetic_le_lem_1308 _ u m, Finset.mul_sum]
end

set_option maxHeartbeats 800000 in
theorem submodule_abs_le_of_matrix_lem {S : WittSubspaceNs1120} (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_16790 : IsSumIffPred12) (matrix_linear_exists_lem_284 : IsCardEqPred4 S) : IsSubmoduleAbsProdEventuallyPred S := fun n =>
  ⟨0, fun D Γ M w Ξ Y s 𝔇 β h x _ _ ch dl _ => by
  obtain ⟨lv, MvpolyPolyCardStruct14⟩ := ch.core_arithmetic_eq_of_matrix_lem_476
  have core_arithmetic_le_lem_1308 := lv.2.2.1.trans lv.2.2.2
  have combinatoricsGraphDef_88 : ∀ Γ, PolynomialRingsNs606.ConvexMeasureCellNs8 D Γ M → ∃ δ, PolynomialRingsNs748 (complexAnalyticDef_90 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := matrix_linear_exists_lem_284 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.polynomial_rings_eq_lem_2490, l, MvpolyPolyCardStruct14⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  have MvpolyPolyCardStruct14 : PolynomialRingsNs606.ConvexMeasureCellNs8 D (D.core_arithmetic_eq_of_matrix_lem_476 M) M := ⟨lv.1, lv.2.1, le_rfl, core_arithmetic_le_lem_1308⟩
  obtain ⟨⟨δ, h_le_hyp_3450⟩, _, matrix_linear_le_lem_238⟩ := And.intro (combinatoricsGraphDef_88 _ MvpolyPolyCardStruct14) (combinatoricsGraphDef_88 _ ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩)
  haveI := h_le_hyp_3450.dom.1
  letI := (matrixDetDef_42 x PolynomialRingsNs2).toAlgebra
  have polynomial_rings_iff_lem_218 := fun Γ l k r => ((h_step_hyp_16790 D M w).2.2.2.2 Γ l k r).1
  have hom := hom (D := D) (M := M) (w := w) h_step_hyp_16790
  have ext : ∀ {a b : PolynomialRingsNs1660 D M w}, (∀ y t, matrixLinearDef_252 y t a = matrixLinearDef_252 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  have ex : ∀ (y : D.X) t, matrixLinearDef_252 y t ∘ x = t • s y := fun y t => funext fun i => (congrFun (dl i).1 _).trans (by simp [hat])
  obtain ⟨ρ, _, z, -, -, ⟨polynomial_rings_lt_lem_158, -, e, P, hP, ⟨y₀, m₀, i₀, n₀⟩, par⟩, ⟨A, -, hA⟩, -⟩ := ch.emb
  generalize S.C D = C at *
  obtain ⟨⟨-, ⟨q, q0, wt⟩, -⟩, AlgClosureLoc2⟩ := C.base M lv.1 lv.2.1
  obtain ⟨⟨-, ⟨q', -, IsArtinGaloisLtPred98⟩, -⟩, a3⟩ := C.base 3 three_pos dvd_rfl
  have h_step_hyp_56342 : ∀ j (Q : MvPolynomial _ ℂ), Q.IsHomogeneous (w * j) → ∃ r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) (q * j), ∀ (y : D.X) t,
      matrixLinearDef_252 y t r = t ^ (q * j) * eval (C.θ M y) Q := fun j Q a => (mk MvpolyPolyCardStruct14 (f := fun y => eval (C.θ M y) Q)
    (mul_left_comm q w j ▸ (wt _ _).2 ⟨Q, a, fun _ _ => rfl⟩)).imp fun r b => ⟨b.1, fun y t => by rw [hom _ core_arithmetic_le_lem_1308 _ r b.1, b.2]⟩
  have h_mem_hyp_1884 : ∀ j, ∀ r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) (q * j), ∃ Q : MvPolynomial _ ℂ, Q.IsHomogeneous (w * j) ∧ ∀ y : D.X,
      matrixLinearDef_252 y 1 r = eval (C.θ M y) Q := fun j r a => ((wt _ _).1 (mul_left_comm w q j ▸ (polynomial_rings_iff_lem_218 _ core_arithmetic_le_lem_1308 _ r a).1)).imp fun Q b =>
    ⟨b.1, fun y => (matrix_linear_eq_lem_10554 y.2 r).symm.trans (b.2 y y.2)⟩
  obtain ⟨g, artinGaloisDef_1108, hg⟩ := mk (k := q' * e) ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩ (f := fun y => eval (C.θ 3 y) (P i₀ ^ w))
    ((by ring : q' * (e * w) = w * (q' * e)) ▸ (IsArtinGaloisLtPred98 _ _).2 ⟨_, (hP i₀).1.pow w, fun _ _ => rfl⟩)
  have matrixLinearDef_936 : g * x 0 ≠ 0 := mul_ne_zero (fun o => pow_ne_zero w n₀ (by rw [← map_pow, ← hg ⟨y₀, m₀⟩, o, map_zero]))
    ((mvpoly_poly_val_le_lem h_le_hyp_3450).ne_zero 0)
  have deriv_norm_integral_le_lem_2 : ∀ r : PolynomialRingsNs1660 D M w, (∀ y : D.X, eval (C.θ 3 y) (P i₀) ≠ 0 → s y 0 ≠ 0 → ∀ t, matrixLinearDef_252 y t r = 0) → r = 0 := fun r a => by
    have k : ∀ t, ∀ y : D.X, matrixLinearDef_252 y 1 (g * x 0) * matrixLinearDef_252 y t r = 0 := fun t y => mul_eq_zero.2 (or_iff_not_imp_left.2 fun o => by
      rw [map_mul, hg, map_pow, mul_eq_zero, not_or] at o
      exact a y (ne_zero_pow polynomial_rings_lt_lem_158.ne' o.1) (congrFun (artin_galois_le_lem_1072 dl y) 0 ▸ o.2) t)
    exact (mul_eq_zero.1 (ext fun y t => by
      rw [map_mul, hom _ le_rfl _ _ (matrix_linear_le_lem_238.matrixLinearDef_1292.2.2 _ _ _ artinGaloisDef_1108 _ (matrix_linear_le_lem_238.matrixLinearDef_1292.2.1 0)), mul_assoc, k, mul_zero, map_zero])).resolve_left matrixLinearDef_936
  choose t t1 t2 using fun i => h_step_hyp_56342 1 (X i ^ w) (mul_comm 1 w ▸ (isHomogeneous_X ℂ i).pow w)
  obtain ⟨ρ, IsCoreArithmeticExistsPred468, it⟩ := matrix_eq_lem_1402 h_le_hyp_3450 aut t fun τ a => by
    have fx : ∀ c, IsAlgebraic ℚ c → τ.symm c = c := fun c m => τ.symm_apply_eq.2 (a c (matrix_linear_iff_lem_862.2 m)).symm
    have key : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∃ (y : D.X) (a b : ℂ), a ≠ 0 ∧ b ≠ 0 ∧ τ ∘ C.θ M y = a • C.θ M y' ∧
        τ ∘ s y = b • s y' := fun y' n => by
      obtain ⟨y, u, m, c⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ AlgClosureLoc2)).1 y' y'.2
      obtain ⟨-, hy, p⟩ := (C.ex M _ lv.1 lv.2.1 (fx _ AlgClosureLoc2)).2 _ _ u m c
      obtain ⟨⟨a₁, n1, e1⟩, a₃, convexMeasureDef_106, matrix_linear_eq_lem_9940⟩ := And.intro (matrixLinearDef_962 τ p)
        (matrixLinearDef_962 τ ((C.ex 3 _ three_pos dvd_rfl (fx _ a3)).2 _ _ u m (C.wf _ _ _ _ m).2.2.1).2.2)
      obtain ⟨⟨l, hl⟩, l', hl'⟩ := And.intro (par y hy) (par y' y'.2)
      have k : ∀ i, τ l * τ (z y i) = a₃ ^ e * (l' * z y' i) := fun i => by
        have := matrix_linear_eq_of_mvpoly_poly_lem_364 τ (hP i).1 matrix_linear_eq_lem_9940
        rwa [show map τ.toRingHom (P i) = P i from MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans
          (a _ (matrix_linear_iff_lem_862.2 ((hP i).2 μ))), congrFun hl i, congrFun hl' i, Pi.smul_apply, smul_eq_mul, map_mul] at this
      replace n : l' * z y' i₀ ≠ 0 := (congrFun hl' i₀).symm.trans_ne n
      have convexMeasureDef_642 := left_ne_zero_of_mul ((k i₀).trans_ne (mul_ne_zero (pow_ne_zero _ convexMeasureDef_106) n))
      refine ⟨⟨y, hy⟩, a₁, (τ l)⁻¹ * (a₃ ^ e * l'), n1, mul_ne_zero (inv_ne_zero convexMeasureDef_642) (mul_ne_zero (pow_ne_zero _ convexMeasureDef_106)
        (left_ne_zero_of_mul n)), e1, funext fun i => ?_⟩
      simp only [hA, Function.comp, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_intCast, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, (eq_inv_mul_iff_mul_eq₀ convexMeasureDef_642).2 (k _)]
      exact Finset.sum_congr rfl fun _ _ => by ring
    choose Q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun i => h_mem_hyp_1884 1 _ (abs_exists_lem_200 h_le_hyp_3450 (h_le_hyp_3450.matrixLinearDef_1292.2.1 i) q)
    choose G g1 g2 using fun i => h_step_hyp_56342 1 _ ((witt_subspace_eq_lem_336 i).map τ.toRingHom)
    choose! y a b a0 matrix_linear_eq_lem_4104 matrix_linear_eq_lem_13958 artin_galois_le_lem_2990 using key
    simp only [mul_one] at witt_subspace_eq_lem_336 g1 g2 t2
    have xs : ∀ (y : D.X) t i, matrixLinearDef_252 y t (x i) = t * s y i := fun y t => congrFun (ex y t)
    have k : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → ∀ t i, matrixLinearDef_252 y' t (G i) = (b y' ^ q / a y' ^ w) * matrixLinearDef_252 y' t (x i) ^ q :=
      fun y' n t i => by
      have := matrix_linear_eq_of_mvpoly_poly_lem_364 τ (witt_subspace_eq_lem_336 i) (matrix_linear_eq_lem_13958 y' n)
      rw [← core_arithmetic_exists_lem_182, map_pow, xs, one_mul, map_pow, show τ _ = b y' * s y' i from congrFun (artin_galois_le_lem_2990 y' n) i] at this
      rw [g2, xs, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ (a0 y' n))]
      linear_combination (exp := 1) -t ^ q * this
    obtain ⟨c, hc⟩ := IsAbelianHeightsLePred24 h_le_hyp_3450 0 g1 fun j => sub_eq_zero.1 (deriv_norm_integral_le_lem_2 _ fun y' n _ t => by
      simp only [map_sub, map_mul, map_pow, k y' n]; ring)
    replace hc : ∀ y' : D.X, eval (C.θ 3 y') (P i₀) ≠ 0 → s y' 0 ≠ 0 → c = b y' ^ q / a y' ^ w := fun y' n n' =>
      mul_right_cancel₀ (pow_ne_zero q n') (by simpa [hc, xs] using k y' n 1 0)
    refine ⟨c⁻¹, inv_ne_zero fun o => one_ne_zero (deriv_norm_integral_le_lem_2 1 fun y' n n' _ => absurd ((hc y' n n').symm.trans o)
      (div_ne_zero (pow_ne_zero _ (matrix_linear_eq_lem_4104 y' n)) (pow_ne_zero _ (a0 y' n)))), fun i R o => deriv_norm_integral_le_lem_2 _ fun y' n n' l => ?_⟩
    have := congrArg (τ.toRingHom.comp (matrixLinearDef_252 (y y') (τ.symm (l / b y'))).toRingHom) o
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ _ (matrixLinearDef_252 y' l).toRingHom _).trans (.trans ?_ this)
    have := matrix_linear_eq_lem_4104 y' n
    rw [Polynomial.eval₂_map]
    congr 1
    · refine ringHom_ext (fun c => by simp) fun j => ?_
      simp [xs, show τ _ = b y' * s y' j from congrFun (artin_galois_le_lem_2990 y' n) j]
      field_simp
    · simp [t2, hc y' n n', show τ _ = a y' * C.θ M y' i from congrFun (matrix_linear_eq_lem_13958 y' n) i, mul_pow, div_pow]
      ring
  refine ⟨q, q0, ?_⟩
  rintro _ ⟨j, rfl⟩ r m
  obtain ⟨I, _, ε, core_arithmetic_iff_lem_206, ⟨i₁, -⟩, tensor_liouville_eq_lem⟩ := expDef_4 (w := w) cn matrix_linear_le_lem_368 h_step_hyp_16790 lv
  have tr : ∀ u ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) (q * j), MatrixLinearNs2282 x PolynomialRingsNs2 u → ∃ u' ∈ complexAnalyticDef_90 M w Γ (q * j), MatrixLinearNs2282 x PolynomialRingsNs2 u' ∧ ∀ y t, matrixLinearDef_252 y t u' = ∑ i, ε i y t u :=
    fun u m ⟨R, r1, r2⟩ => by
    obtain ⟨⟨u', u1, core_arithmetic_eq_lem_20322⟩, v⟩ := tensor_liouville_eq_lem _ u m
    choose v v2 using v
    refine ⟨u', u1, (ext fun y t => by simp only [core_arithmetic_eq_lem_20322, map_sum, v2] : ∑ i, v i = u') ▸ IsIntegral.sum _ fun i _ =>
      ⟨R, r1, ext fun y t => ?_⟩, core_arithmetic_eq_lem_20322⟩
    have := congrArg (ε i y t).toRingHom r2
    rw [map_zero, Polynomial.hom_eval₂] at this
    refine (Polynomial.hom_eval₂ _ (matrixDetDef_42 x PolynomialRingsNs2) (matrixLinearDef_252 y t).toRingHom _).trans (.trans ?_ (this.trans (map_zero _).symm))
    congr 1
    exacts [ringHom_ext (fun c => by simp [matrixDetDef_42]) fun l => by simp [matrixDetDef_42, core_arithmetic_iff_lem_206 _ le_rfl lv.2.2.2 _ _ (matrix_linear_le_lem_238.matrixLinearDef_1292.2.1 l)], v2 i y t]
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := h_mem_hyp_1884 j r (Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, polynomial_rings_exists_lem_530 lv.2.2.1 a, b⟩) m)
  have dg : ∀ μ ∈ Q.support, μ.degree = w * j := fun μ a => by_contra fun o => mem_support_iff.1 a (witt_subspace_eq_lem_336.coeff_eq_zero o)
  choose! u u1 core_arithmetic_eq_lem_20322 using fun μ (a : μ ∈ Q.support) => h_step_hyp_56342 j _ (isHomogeneous_monomial (ρ ^ j) (dg μ a))
  choose! u' v1 v2 v3 using fun μ (a : μ ∈ Q.support) => tr _ (u1 μ a) (IsIntegral.of_pow polynomial_rings_lt_lem_158 ((ext fun y l => by
    simp only [map_prod, map_pow, map_smul, smul_eq_mul, t2, core_arithmetic_eq_lem_20322 μ a, eval_monomial, eval_X, Finsupp.prod_pow, mul_pow,
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, dg μ a]
    rw [Finset.prod_congr rfl fun i _ => pow_right_comm _ _ _, Finset.prod_pow]
    ring : ∏ i, (ρ • t i) ^ μ i = u μ ^ w) ▸ IsIntegral.prod _ fun i _ => IsIntegral.pow (it i) _))
  have r1 : r = ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u μ := ext fun y l => by
    rw [hom _ lv.2.2.2 _ r m, core_arithmetic_exists_lem_182, map_sum, eval_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ a => by rw [map_smul, core_arithmetic_eq_lem_20322 μ a, eval_monomial, smul_eq_mul, Finsupp.prod]; field_simp
  haveI : Nonempty I := ⟨i₁⟩
  refine (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero : (Fintype.card I : ℂ) ≠ 0)).1 ((ext fun y l => ?_ :
    ∑ μ ∈ Q.support, (Q.coeff μ / ρ ^ j) • u' μ = (Fintype.card I : ℂ) • r) ▸ sum_mem fun μ a => Submodule.smul_mem _ _
      (Submodule.subset_span (by exact ⟨v1 μ a, v2 μ a⟩)))
  rw [map_smul, smul_eq_mul, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    Finset.sum_congr rfl fun i _ => (core_arithmetic_iff_lem_206 _ lv.2.2.2 le_rfl _ r m i y l).symm, map_sum,
    Finset.sum_congr rfl fun μ a => (map_smul _ _ _).trans ((congrArg _ (v3 μ a y l)).trans Finset.smul_sum), Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => by rw [congrArg (ε i y l) r1]; simp only [map_sum, map_smul]⟩

end PureShimura.CombinatoricsGraphNs948.A
