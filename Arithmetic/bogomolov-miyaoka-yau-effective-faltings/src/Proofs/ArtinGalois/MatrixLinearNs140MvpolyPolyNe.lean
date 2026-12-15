import Proofs.PolynomialRings.MatrixLinearNs140MvpolyPoly372

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140

open Arithmetic2.CoreArithmeticNs3662

private theorem mvpoly_poly_ne_lem_24 {i lt artin_galois_le_lem_820 : Fin 2} (coeff_ne_zero_of_val_lem : lt ≠ artin_galois_le_lem_820) (hi : i ≠ artin_galois_le_lem_820) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases artin_galois_le_lem_820 <;> simp_all

private theorem mvpoly_poly_eq_lem_1648 {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt artin_galois_le_lem_820 : Fin 2}
    (coeff_ne_zero_of_val_lem : lt ≠ artin_galois_le_lem_820) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w artin_galois_le_lem_820) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polyMvpolyPolyDef_10, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polyMvpolyPolyDef_10, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polyMvpolyPolyDef_10, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = artin_galois_le_lem_820
    · subst hi
      simp
    · have artin_galois_eq_lem_4524 := mvpoly_poly_ne_lem_24 coeff_ne_zero_of_val_lem hi
      subst artin_galois_eq_lem_4524
      simp [hi]

private theorem mvpoly_poly_deriv_eq_lem_172 {k : Type} [Field k] (artin_galois_le_lem_820 : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g) = polyMvpolyPolyDef_10 artin_galois_le_lem_820 (MvPolynomial.pderiv artin_galois_le_lem_820 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [polyMvpolyPolyDef_10, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [polyMvpolyPolyDef_10, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [polyMvpolyPolyDef_10, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = artin_galois_le_lem_820
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem mvpoly_poly_mem_lem_304 {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K]
    (hL : LinearRecurrenceNs64) (P : Place k K) {x : K} (hx : P.suppSumProdDef 0 x) (q : Polynomial k) :
    P.suppSumProdDef 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.artin_galois_eq_lem_1500 hL.val_fld_270 c, P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.artin_galois_mem_lem_22 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.artinGaloisDef_482 k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 ih.1 hx, ih.2]
    exact ⟨by simpa using P.matrix_linear_le_lem_176 hL.val_eq_lem_308 ih.1 hx, rfl⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_130 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    (hL : LinearRecurrenceNs64) (lt artin_galois_le_lem_820 : Fin 2) (coeff_ne_zero_of_val_lem : lt ≠ artin_galois_le_lem_820) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (h_step_hyp_18768 : (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).Monic)
    (IsPolyCoeffNatDegLePred6 : ((polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).natDegree : ℤ) = (core_arithmetic_eq_lem_300 k (v lt)).artinGaloisDef_748)
    (hgen : IntermediateField.adjoin k {v lt, v artin_galois_le_lem_820} = ⊤)
    (hreg : ∀ Q : Place k F, Q.suppSumProdDef 0 (v lt) → Q.suppSumProdDef 0 (v artin_galois_le_lem_820))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : Place k F, ∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : Place k F, (∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : Place k F, (∀ i, Q'.suppSumProdDef 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv artin_galois_le_lem_820 g) = 0 →
      Q.suppSumProdDef 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨h_step_hyp_52484, h_step_hyp_31564⟩ := hL.val_fld_4124 k F _ hF0
  obtain ⟨-, hpd⟩ := hL.artinGaloisDef_748 k F (v lt) hnc
  set artinGaloisDef_144 : IntermediateField k F := IntermediateField.adjoin k {v lt} with h_step_hyp_678
  have := h_step_hyp_52484
  have := h_step_hyp_31564
  obtain ⟨t0, matrix_linear_exists_lem_1318⟩ : ∃ t0 : artinGaloisDef_144, algebraMap artinGaloisDef_144 F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).natDegree = Module.finrank artinGaloisDef_144 F := by exact_mod_cast IsPolyCoeffNatDegLePred6.trans hpd
  obtain ⟨H, h_step_hyp_47006⟩ : ∃ H : Polynomial artinGaloisDef_144, H = (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, h_step_hyp_40048⟩ :
      ∃ h0 : Polynomial k, h0 = (polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have h_step_hyp_22460 : H.Monic := h_step_hyp_47006 ▸ h_step_hyp_18768.map _
  have h_tot_deg_hyp_2 : H.natDegree = Module.finrank artinGaloisDef_144 F := by rw [h_step_hyp_47006, h_step_hyp_18768.natDegree_map, hn]
  have hcomp : (algebraMap artinGaloisDef_144 F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← matrix_linear_exists_lem_1318]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k artinGaloisDef_144 F) t0 q).symm
  have hHs : Polynomial.aeval (v artin_galois_le_lem_820) H = 0 := by
    rw [h_step_hyp_47006, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, mvpoly_poly_eq_lem_1648 coeff_ne_zero_of_val_lem v g, hg]
  have h_step_hyp_23690 : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have h_step_hyp_31572 : h0.eval (p artin_galois_le_lem_820) = 0 := by
    rw [h_step_hyp_40048, Polynomial.eval_map, mvpoly_poly_eq_lem_1648 coeff_ne_zero_of_val_lem p g, h_step_hyp_23690, hp]
  have h_mvpoly_poly_hyp_110 : MvPolynomial.eval p (MvPolynomial.pderiv artin_galois_le_lem_820 g) = 0 →
      (Polynomial.derivative h0).eval (p artin_galois_le_lem_820) = 0 := by
    intro hd
    rw [h_step_hyp_40048, Polynomial.derivative_map, mvpoly_poly_deriv_eq_lem_172, Polynomial.eval_map,
      mvpoly_poly_eq_lem_1648 coeff_ne_zero_of_val_lem p, h_step_hyp_23690, hd]
  have hint : IsIntegral artinGaloisDef_144 (v artin_galois_le_lem_820) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin artinGaloisDef_144 {v artin_galois_le_lem_820} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v artin_galois_le_lem_820} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have artin_galois_exists_of_submodule_matrix_lem : (minpoly artinGaloisDef_144 (v artin_galois_le_lem_820)).natDegree = Module.finrank artinGaloisDef_144 F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have h_step_hyp_27686 : H = minpoly artinGaloisDef_144 (v artin_galois_le_lem_820) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_hyp_22460
      (minpoly.dvd artinGaloisDef_144 _ hHs) (by rw [h_tot_deg_hyp_2, artin_galois_exists_of_submodule_matrix_lem])
  have hχs : Polynomial.aeval (v artin_galois_le_lem_820) (LinearMap.mulLeft artinGaloisDef_144 (v artin_galois_le_lem_820)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft artinGaloisDef_144 (v artin_galois_le_lem_820))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul artinGaloisDef_144 F) (v artin_galois_le_lem_820)
      (LinearMap.mulLeft artinGaloisDef_144 (v artin_galois_le_lem_820)).charpoly
    have h3 := congrArg (fun f : Module.End artinGaloisDef_144 F => f 1) (h2.symm.trans h1)
    simpa using h3
  have h_eq_hyp_2908 : (LinearMap.mulLeft artinGaloisDef_144 (v artin_galois_le_lem_820)).charpoly = H := by
    rw [h_step_hyp_27686]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd artinGaloisDef_144 _ hχs)
      (by rw [LinearMap.charpoly_natDegree, artin_galois_exists_of_submodule_matrix_lem])
  obtain ⟨u0, h_step_hyp_5278⟩ : ∃ u0 : artinGaloisDef_144, u0 = t0 - algebraMap k artinGaloisDef_144 (p lt) := ⟨_, rfl⟩
  have h_step_hyp_34016 : algebraMap artinGaloisDef_144 F u0 = v lt - algebraMap k F (p lt) := by
    rw [h_step_hyp_5278, map_sub, matrix_linear_exists_lem_1318, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_hyp_34016
    exact hu h_step_hyp_34016.symm
  have h_ne_zero_hyp_76 : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at matrix_linear_exists_lem_1318
    exact hnc 0 (by rw [map_zero, matrix_linear_exists_lem_1318])
  have h_step_hyp_8128 : ∀ Q : Place k F, Q.suppSumProdDef 1 (v lt - algebraMap k F (p lt)) → (Q.IsPolynomialRingsLePred artinGaloisDef_144).suppSumProdDef 1 u0 := by
    intro Q hQ
    have h1 := (Q.matrix_linear_iff_lem_570 hu).mp hQ
    rw [← h_step_hyp_34016, hL.val_fld_3882 k artinGaloisDef_144 F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.IsPolynomialRingsLePred artinGaloisDef_144).nat_deg_exists_lem u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144) : (0 : ℤ) ≤ _)]
  have mvpoly_poly_ideal_exists_lem_42 : ∀ Q : Place k F, (Q.IsPolynomialRingsLePred artinGaloisDef_144).suppSumProdDef 1 u0 → Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 ≠ 0 →
      Q.suppSumProdDef 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← h_step_hyp_34016, hL.val_fld_3882 k artinGaloisDef_144 F Q u0 hu0]
    have h1 := ((Q.IsPolynomialRingsLePred artinGaloisDef_144).matrix_linear_iff_lem_570 hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : Place k artinGaloisDef_144, P0.suppSumProdDef 1 u0 → P0.suppSumProdDef 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [h_step_hyp_5278] at h
    refine ⟨?_, P0.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 h⟩
    have e : t0 = (t0 - algebraMap k artinGaloisDef_144 (p lt)) + algebraMap k artinGaloisDef_144 (p lt) := by ring
    rw [e]
    exact hL.artinGaloisDef_482 k artinGaloisDef_144 P0 0 _ _ (P0.sum_mem_lem_1812 (by norm_num) h) (P0.artin_galois_eq_lem_1500 hL.val_fld_270 _)
  have h_step_hyp_6936 : ∀ Q : Place k F, (Q.IsPolynomialRingsLePred artinGaloisDef_144).suppSumProdDef 1 u0 → Q.suppSumProdDef 0 (v artin_galois_le_lem_820) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.IsPolynomialRingsLePred artinGaloisDef_144).matrix_linear_iff_lem_570 h_ne_zero_hyp_76).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← matrix_linear_exists_lem_1318, hL.val_fld_3882 k artinGaloisDef_144 F Q t0 h_ne_zero_hyp_76]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : Place k artinGaloisDef_144, P0.suppSumProdDef 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨IsSumExistsPred28, zmodDef_48⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (mvpoly_poly_mem_lem_304 hL P0 IsSumExistsPred28 ((polyMvpolyPolyDef_10 artin_galois_le_lem_820 g).coeff i)).2
      rw [zmodDef_48] at h1
      rw [h_step_hyp_47006, h_step_hyp_40048, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [h_step_hyp_40048, h_step_hyp_47006, h_step_hyp_18768.natDegree_map, h_step_hyp_18768.natDegree_map]
    omega
  have h_eq_hyp_3546 : ∀ Q : Place k F, Q.suppSumProdDef 1 (v lt - algebraMap k F (p lt)) →
      Q.suppSumProdDef 1 (v artin_galois_le_lem_820 - algebraMap k F (p artin_galois_le_lem_820)) → ∀ i, Q.suppSumProdDef 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = artin_galois_le_lem_820
    · subst hi
      exact h2
    · rw [mvpoly_poly_ne_lem_24 coeff_ne_zero_of_val_lem hi]
      exact h1
  have h_le_hyp_9768 : ∀ P0 : Place k artinGaloisDef_144, P0.suppSumProdDef 1 u0 → ∃ S : Finset (Place k F),
      (∀ Q, Q.IsPolynomialRingsLePred artinGaloisDef_144 = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v artin_galois_le_lem_820))) ^ Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 := by
    intro P0 hP
    obtain ⟨S, hS, -, mvpoly_poly_tot_deg_le_lem_206⟩ := hL.val_fld_3166 k artinGaloisDef_144 F P0 (v artin_galois_le_lem_820)
      (fun Q hQ => h_step_hyp_6936 Q (by rw [hQ]; exact hP))
    rw [h_eq_hyp_2908, hLHS P0 hP] at mvpoly_poly_tot_deg_le_lem_206
    exact ⟨S, hS, mvpoly_poly_tot_deg_le_lem_206⟩
  refine ⟨?_, ?_⟩
  ·
    have witt_subspace_eq_zero_lem_174 : ∃ Q : Place k F, Q.suppSumProdDef 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : Place k F, Q.nat_deg_exists_lem (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [Place.suppSumProdDef, not_or, not_le] at h
        omega
      have h_step_hyp_59630 : ∃ Q : Place k F, Q.nat_deg_exists_lem (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.val_fld_4084 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨CoreArithmeticNs3418, h_ne_zero_hyp_604⟩ := h_step_hyp_59630
      have h_step_hyp_53686 := hL.val_fld_6542 k F _ hu
      simp only [SchemesCurvesNs8.deg_ne_lem, Finsupp.sum] at h_step_hyp_53686
      have hmem : CoreArithmeticNs3418 ∈ (core_arithmetic_eq_lem_300 k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, supp_eq_lem hL.val_fld_6160 hu CoreArithmeticNs3418]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, supp_eq_lem hL.val_fld_6160 hu CoreArithmeticNs3418] at h_step_hyp_53686
      have h_prod_mem_hyp_4 : ∑ x ∈ (core_arithmetic_eq_lem_300 k (v lt - algebraMap k F (p lt))).support.erase CoreArithmeticNs3418,
          (core_arithmetic_eq_lem_300 k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [supp_eq_lem hL.val_fld_6160 hu Q]; exact hle Q
      omega
    obtain ⟨CoreArithmeticNs1878, h_step_hyp_9322⟩ := witt_subspace_eq_zero_lem_174
    have hP := h_step_hyp_8128 CoreArithmeticNs1878 h_step_hyp_9322
    obtain ⟨S, hS, mvpoly_poly_tot_deg_le_lem_206⟩ := h_le_hyp_9768 _ hP
    have h := congrArg (Polynomial.eval (p artin_galois_le_lem_820)) mvpoly_poly_tot_deg_le_lem_206
    rw [h_step_hyp_31572, Polynomial.eval_prod] at h
    obtain ⟨Q, h_lt_hyp_898, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have core_arithmetic_eq_lem_15176 : Q.val (v artin_galois_le_lem_820) = p artin_galois_le_lem_820 := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.IsPolynomialRingsLePred artinGaloisDef_144).suppSumProdDef 1 u0 := by rw [(hS Q).mpr h_lt_hyp_898]; exact hP
    refine ⟨Q, h_eq_hyp_3546 Q (mvpoly_poly_ideal_exists_lem_42 Q hPQ hr) ?_⟩
    have h2 := Q.matrix_linear_prop_lem_254 hL.val_fld_4816 (h_step_hyp_6936 Q hPQ)
    rwa [core_arithmetic_eq_lem_15176] at h2
  ·
    intro Q hQ huniq diff_deriv_eq_lem_12
    have hP := h_step_hyp_8128 Q (hQ lt)
    obtain ⟨S, hS, mvpoly_poly_tot_deg_le_lem_206⟩ := h_le_hyp_9768 _ hP
    have h_lt_hyp_898 : Q ∈ S := (hS Q).mp rfl
    have h_step_hyp_46874 : Q.val (v artin_galois_le_lem_820) = p artin_galois_le_lem_820 :=
      Q.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (hQ artin_galois_le_lem_820)
    rw [← Finset.mul_prod_erase S _ h_lt_hyp_898, h_step_hyp_46874] at mvpoly_poly_tot_deg_le_lem_206
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v artin_galois_le_lem_820))) ^ Q'.matrix_linear_ne_zero_lem_412 artinGaloisDef_144).eval (p artin_galois_le_lem_820) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro core_arithmetic_eq_lem_15176
      have hv' : Q'.val (v artin_galois_le_lem_820) = p artin_galois_le_lem_820 := (sub_eq_zero.mp core_arithmetic_eq_lem_15176).symm
      obtain ⟨hne', h_mem_hyp_2936⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.IsPolynomialRingsLePred artinGaloisDef_144).suppSumProdDef 1 u0 := by rw [(hS Q').mpr h_mem_hyp_2936]; exact hP
      have h2 := Q'.matrix_linear_prop_lem_254 hL.val_fld_4816 (h_step_hyp_6936 Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (h_eq_hyp_3546 Q' (mvpoly_poly_ideal_exists_lem_42 Q' hPQ hr) h2))
    have norm_le_lem_480 : 2 ≤ Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 := by
      by_contra hlt
      have h_mem_hyp_3830 : Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 = 0 ∨ Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 = 1 := by omega
      rcases h_mem_hyp_3830 with h | h
      · rw [h, pow_zero, one_mul] at mvpoly_poly_tot_deg_le_lem_206
        rw [mvpoly_poly_tot_deg_le_lem_206] at h_step_hyp_31572
        exact hR h_step_hyp_31572
      · have hd := h_mvpoly_poly_hyp_110 diff_deriv_eq_lem_12
        rw [mvpoly_poly_tot_deg_le_lem_206, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← h_step_hyp_34016, hL.val_fld_3882 k artinGaloisDef_144 F Q u0 hu0]
    have h1 := ((Q.IsPolynomialRingsLePred artinGaloisDef_144).matrix_linear_iff_lem_570 hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.matrix_linear_ne_zero_lem_412 artinGaloisDef_144 := by exact_mod_cast norm_le_lem_480
    nlinarith

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.MatrixLinearNs140
