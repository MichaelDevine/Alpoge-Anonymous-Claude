module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankPrimeStruct12
public import Proofs.PolynomialRings.ConvexMeasureNs62MvpolyPoly586
public import Proofs.ComplexAnalytic.ConvexMeasureNs62ComplexAnalyticDvd
public import Proofs.ComplexAnalytic.ConvexMeasureNs62AnalyticOrderEventually
public import Proofs.CoreArithmetic.ConvexMeasureNs62CoeffNatDeg
public import Proofs.CoreArithmetic.CorollariesDerivEq2

@[expose] public section

namespace Corollaries.ConvexMeasureNs62


open Polynomial UpperHalfPlane Filter

private lemma complex_analytic_eq_lem_50 (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => discrMatrixDef (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (discr_has_deriv_eq_lem ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma mvpoly_poly_eq_lem_478 {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma mvpoly_poly_eq_lem_2490 {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((mvpolyPolyDef_586 (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [mvpolyPolyDef_586, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← mvpoly_poly_eq_lem_478 x₀ y]

theorem complex_analytic_prop_of_mvpoly_poly_lem_24 {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (mvpoly_poly_tot_deg_le_lem_206 : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![discrMatrixDef z₁, discrMatrixDef z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = discrMatrixDef τ₀) (hx₁ : (x₁ : ℂ) = discrMatrixDef τ₁)
    (h0 : discrMatrixDef τ₁ ≠ 0) (h1728 : discrMatrixDef τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (mvpolyPolyDef_586 (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (coeffNatDegSumDef_4 (mvpolyPolyDef_586 (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := mvpolyPolyDef_586 (RingHom.id K) Q x₀ with hS
  have h_step_hyp_37968 : S.Monic := hQ.map _
  have h_mem_hyp_3994 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (mvpoly_poly_tot_deg_le_lem_206 τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (discrMatrixDef w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, mvpoly_poly_eq_lem_2490, hx₀]
    exact mvpoly_poly_tot_deg_le_lem_206 τ₀ w
  have h_step_hyp_40776 : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (discrMatrixDef (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply complex_analytic_dvd_of_analytic_order_lem K.subtype _ τ₁ x₁ hx₁ h0 h1728
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (discrMatrixDef (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (h_step_hyp_40776 i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga h_norm_hyp_92 using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr h_norm_hyp_92] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H h_ne_zero_hyp_124 h_mem_hyp_4022 hmem
  have hq : ∀ k, ∃ ArtinGaloisNs3002 : ℂ → ℂ, AnalyticAt ℂ ArtinGaloisNs3002 τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (discrMatrixDef (ofComplex z) - discrMatrixDef τ₁) ^ e * ArtinGaloisNs3002 z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → ArtinGaloisNs3002 τ₁ ≠ 0) :=
    fun k => analytic_order_eventually_lem (hF k).1 h0 h1728 e (hF k).2
  choose ArtinGaloisNs3002 h_step_hyp_24520 h_step_hyp_4300 _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else ArtinGaloisNs3002 k
  have h_eq_hyp_1068 := complex_analytic_eq_lem_50 τ₁
  have h_ideal_ne_zero_hyp : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, discrMatrixDef (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases h_eq_hyp_1068.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (discrMatrixDef (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := complex_analytic_dvd_of_analytic_order_lem K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h1728 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 := core_arithmetic_prop_of_cont_coeff_lem (Q := S.map (mapRingHom K.subtype))
    (h_step_hyp_37968.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => discrMatrixDef (ofComplex z)) h_eq_hyp_1068.continuousAt
    (by simp only [ofComplex_apply, hx₁]) h_ideal_ne_zero_hyp
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact h_ne_zero_hyp_124
      · simp only [H', hk, ite_false]; exact (h_step_hyp_24520 k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [h_mem_hyp_4022] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [h_step_hyp_4300 k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(h_step_hyp_37968).natDegree_map, h_mem_hyp_3994, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at witt_subspace_prop_of_mvpoly_poly_lem_138
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, polynomial_rings_eq_lem_5756]
  exact witt_subspace_prop_of_mvpoly_poly_lem_138

end Corollaries.ConvexMeasureNs62
