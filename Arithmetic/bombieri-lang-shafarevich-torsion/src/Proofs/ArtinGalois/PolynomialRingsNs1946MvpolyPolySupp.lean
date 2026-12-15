module
public import Proofs.PolynomialRings.PolynomialRingsNs1946PolynomialRingsNe
public import Proofs.ArtinGalois.ArtinGaloisNs1256PolynomialRingsMvpoly

public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

private lemma mvpoly_poly_supp_eq_lem_20 : Bounded2 1 (X () : MvPolynomial Unit ℤ) := by
  refine ⟨by rw [totalDegree_X], ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  norm_num

theorem artin_galois_eq_lem_2992 : IsMvpolyPolyIffPred20 := by
  intro G hG hT E g r t x h_has_deriv_hyp_4 ht hx hxi M h_step_hyp_27176 hM
  classical
  obtain ⟨⟨⟨h_mem_hyp_2498, h_step_hyp_56674, h_step_hyp_33998, -, h_step_hyp_23118, h_step_hyp_60506, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_step_hyp_36616⟩ := hT
  have it : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have polynomial_rings_le_lem_384 : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun h => CoreArithmeticNs3170.core_arithmetic_le_lem_2330 hG h le_rfl
  have core_arithmetic_le_lem_1050 : ∀ k, g ≤ G^[k] g := fun k => CoreArithmeticNs3170.core_arithmetic_le_lem_262 hG k g
  have pos : ∀ k, 1 ≤ G^[k + 1] g := fun k => by
    rw [← it]; have := CoreArithmeticNs3170.witt_subspace_le_lem_236 hG (G^[k] g); omega
  have hr : r ≤ g := by simpa using h_has_deriv_hyp_4.2.1
  have h_step_hyp_20930 : ∀ k, E.ConvexMeasureNs1988 (G^[k] g) t := fun k => ArtinGaloisNs758.ConvexMeasureNs1988.mono' h_has_deriv_hyp_4 (core_arithmetic_le_lem_1050 k)
  have hx' : ∀ k, AlgOfSize (G^[k] g) E.y x := fun k => artin_galois_prop_lem_3028 (core_arithmetic_le_lem_1050 k) hx
  obtain ⟨N, P, val_fld_4070, -, hP⟩ := mvpoly_poly_exists_of_card_lem hG hInt h_step_hyp_23118 E (G^[1] g) r t (h_step_hyp_20930 1)
    (fun _ : Unit => x) (by simpa using pos 0) (fun _ => hx' 1) fun _ => hxi
  have hm : M.natDegree ≤ G^[10] g := by
    refine (nat_deg_le_of_mvpoly_poly_lem_10 t M x hM (P ()) (hP ()).1 N val_fld_4070.ne' (hP ()).2.2).trans ?_
    have := (hP ()).2.1.1
    rw [← Function.iterate_add_apply] at this
    simpa using this
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j, j ≤ G^[10] g → AlgOfSize (G^[12] g) E.y (x ^ j) := fun j hj => by
    have hb : Bounded2 (G^[11] g) ((X () : MvPolynomial Unit ℤ) ^ j) :=
      polynomial_rings_prop_of_mvpoly_poly_lem_220 (by rw [mul_one]; exact hj.trans (polynomial_rings_le_lem_384 (by norm_num)))
        (matrix_linear_prop_of_mvpoly_poly_lem_24 mvpoly_poly_supp_eq_lem_20 j)
    rw [← it]
    refine (h_step_hyp_56674 E (G^[11] g) Unit).1 (fun _ => x) _ (fun _ => hx' 11)
      ⟨X () ^ j, 1, hb, ?_, by simp, by simp⟩
    simpa using mvpoly_poly_eq_lem_2534 (σ := Unit) (g := G^[11] g) 1 (by simp [Nat.one_le_two_pow])
  have h_lin_indep_not_hyp : ∀ z : E.K, AlgOfSize (G^[12] g) E.y z →
      IsIntegral (Algebra.adjoin (gen (Empty.elim : Empty → E.K)) (Set.range t)) z →
      AlgOfSize (G^[13] g) t z := fun z hz hzi => by
    rw [← it]
    refine h_step_hyp_33998 E (G^[12] g) (Option (Fin r)) (fun o => o.elim z t) ⟨(h_step_hyp_20930 12).1, ?_, ?_⟩
      (artin_galois_eq_lem_3494 hzi)
    · simpa using CoreArithmeticNs3170.log_le_lem_14 hG (hr.trans (core_arithmetic_le_lem_1050 11)) (pos 10)
    · rintro (_ | k)
      · exact hz
      · exact (h_step_hyp_20930 12).2.2 k
  let E' : ArtinGaloisNs758 := { K := E.K, τ := Fin r, y := t, indep := ht }
  have h_card_le_hyp_404 : Fintype.card E'.τ ≤ G^[13] g := by
    simp only [E', Fintype.card_fin]; exact hr.trans (core_arithmetic_le_lem_1050 13)
  have h_step_hyp_57100 : E'.ConvexMeasureNs1988 (G^[13] g) E'.y :=
    ⟨h_card_le_hyp_404, h_card_le_hyp_404, fun k => artin_galois_prop_lem_3028 (pos 12) (mvpoly_poly_ne_lem_8 t k)⟩
  have h_step_hyp_12960 : E'.ConvexMeasureNs1988 (G^[13] g) fun j : Fin M.natDegree => x ^ (j : ℕ) :=
    ⟨h_step_hyp_57100.1, by simpa using hm.trans (polynomial_rings_le_lem_384 (i := 10) (j := 13) (by norm_num)), fun j =>
      h_lin_indep_not_hyp _ (deriv_coeff_nat_deg_le_lem_6 j (by have := j.2; omega)) (hxi.pow _)⟩
  have h_step_hyp_480 : M.eval₂ (aeval t).toRingHom x = 0 := (hM M).2 dvd_rfl
  have hmem : ∀ z ∈ IntermediateField.adjoin (gen t) {x},
      z ∈ Submodule.span (gen t) (Set.range fun j : Fin M.natDegree => x ^ (j : ℕ)) :=
    fun z hz => submodule_nat_deg_mem_of_mvpoly_poly_lem t M h_step_hyp_27176 x h_step_hyp_480 1 one_ne_zero x (by simp) z hz
  obtain ⟨a, p, q, hxa, h_step_hyp_3610⟩ := convex_measure_eq_of_zmod_lem_86 hG h_step_hyp_60506 h_step_hyp_23118 E' (G^[13] g) M.natDegree x
    (x ^ M.natDegree) h_step_hyp_12960 h_step_hyp_57100 (h_lin_indep_not_hyp _ (deriv_coeff_nat_deg_le_lem_6 M.natDegree hm) (hxi.pow _))
    (hmem _ (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _))
  have ha : ∀ j, a j = -aeval t (M.coeff j) := by
    have h0 := artin_galois_eq_zero_of_mvpoly_poly_lem_30 t M h_step_hyp_27176 x hM (fun j => a j + aeval t (M.coeff j))
      (fun j => p j + q j * M.coeff j) q (fun j => (h_step_hyp_3610 j).2.2.2.1)
      (fun j => by
        have h := (h_step_hyp_3610 j).2.2.2.2
        change aeval t (q j) * a j = aeval t (p j) at h
        rw [map_add, map_mul, ← h]; ring) (by
        simp only [add_mul, Finset.sum_add_distrib]
        rw [← hxa, coeff_nat_deg_prop_of_mvpoly_poly_lem t M h_step_hyp_27176 x h_step_hyp_480]
        ring)
    exact fun j => eq_neg_of_add_eq_zero_left (h0 j)
  have h_ne_zero_hyp_806 : ∀ j : Fin M.natDegree, Bounded2 (G^[16] g) (M.coeff j) := fun j => by
    have h1 : AlgOfSize (G^[15] g) E'.y (-a j) := by
      rw [← it]; exact (h_mem_hyp_2498 E' (G^[14] g) (a j) (a j) (by rw [← it]; exact (h_step_hyp_3610 j).1)
        (by rw [← it]; exact (h_step_hyp_3610 j).1)).2.2.1
    rw [← it]
    refine h_step_hyp_36616 E' (G^[15] g) (M.coeff j) (h_card_le_hyp_404.trans (polynomial_rings_le_lem_384 (by norm_num))) ?_
    simpa [E', ha] using h1
  refine ⟨hm.trans (polynomial_rings_le_lem_384 (by norm_num)), fun k => ?_⟩
  rcases lt_trichotomy k M.natDegree with hk | hk | hk
  · exact polynomial_rings_prop_of_mvpoly_poly_lem_220 (polynomial_rings_le_lem_384 (by norm_num)) (h_ne_zero_hyp_806 ⟨k, hk⟩)
  · rw [hk, h_step_hyp_27176.coeff_natDegree]
    exact mvpoly_poly_eq_lem_2534 1 (Nat.one_le_two_pow)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    exact ⟨by simp, by simp⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
