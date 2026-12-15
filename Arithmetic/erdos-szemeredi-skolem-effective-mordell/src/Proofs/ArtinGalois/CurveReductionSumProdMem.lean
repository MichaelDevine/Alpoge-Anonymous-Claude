module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisExistsPart5
public import Proofs.ArtinGalois.CurveReductionDegLe

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open ArtinGaloisNs1868.V ArtinGaloisNs2170 IntermediateField Module Polynomial

namespace MatrixLinearNs112

variable {k L coreArithmeticDef_352 MatrixLinearNs380 : Type} [Field k] [Field L] [Algebra k L] [Field coreArithmeticDef_352] [Field MatrixLinearNs380] [Algebra coreArithmeticDef_352 MatrixLinearNs380]
  {R : MatrixLinearNs112 k L coreArithmeticDef_352 MatrixLinearNs380}
variable [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380]

variable {sp : CoreArithmeticNs226 k L → CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380}

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
private theorem sum_prod_mem_lem_178 {ι : Type} (s : Finset ι) (x : ι → ℤ) :
    ∏ i ∈ s, WithZero.exp (x i) = WithZero.exp (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, WithZero.exp_add]

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
private theorem artin_galois_le_lem_1816 {P : CoreArithmeticNs226 k L} {a : L} (ha : P.1 a < 1) (n : ℕ) :
    P.1 (a ^ n) ≤ WithZero.exp (-(n : ℤ)) := by
  rw [map_pow, show -(n : ℤ) = n • (-1 : ℤ) by simp, WithZero.exp_nsmul]
  exact pow_le_pow_left₀ zero_le (MatrixLinearNs398.val_lt_of_irred_lem.1 ha) n

omit [IsAlgClosed k] [CoreArithmeticNs2252 k L] [IsAlgClosed coreArithmeticDef_352] [CoreArithmeticNs2252 coreArithmeticDef_352 MatrixLinearNs380] in
private theorem supp_sum_mem_lem_6 (D : CoreArithmeticNs1746 k L) (Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380) [DecidableEq (CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380)] :
    D.mapDomain sp Q = ∑ P ∈ D.support, if sp P = Q then D P else 0 := by
  simp [Finsupp.mapDomain, Finsupp.single_apply, Finsupp.sum]

theorem artin_galois_mem_lem_926 (hg : genus k L = genus coreArithmeticDef_352 MatrixLinearNs380) (mvpoly_poly_submodule_exists_lem_6 : ∀ Q : CoreArithmeticNs226 coreArithmeticDef_352 MatrixLinearNs380, ∃ t : L,
      R.ArtinGaloisNs1984 t ∧ Q.1 (R.combinatoricsGraphDef_30 t) ≤ 1 ∧ ∀ P, R.MatrixLinearExpansionNs t P Q → sp P = Q)
    {D : CoreArithmeticNs1746 k L} (hD : 0 ≤ D) {f : L} (hf : f ∈ matrixDef_200 D) : R.combinatoricsGraphDef_30 f ∈ matrixDef_200 (D.mapDomain sp) := by
  classical
  by_cases h_mem_hyp_3396 : f ∈ R.W
  swap
  · rw [artin_galois_eq_zero_lem_152 h_mem_hyp_3396]
    exact zero_mem _
  refine artin_galois_iff_lem_392.2 fun Q => ?_
  obtain ⟨t, ht, hQ, h_step_hyp_47996⟩ := mvpoly_poly_submodule_exists_lem_6 Q
  set S := D.support.filter fun P => P.1 t ≤ 1 with hS
  have hloc : ∀ P ∈ S, ∃ a ∈ artinGaloisDef_962 k t, a ∈ R.W ∧ P.1 a < 1 ∧ R.combinatoricsGraphDef_30 a ≠ 0 ∧
      Q.nat_deg_exists_lem (R.combinatoricsGraphDef_30 a) = if R.MatrixLinearExpansionNs t P Q then 1 else 0 := fun P hP =>
    ht.artin_galois_exists_lem_602 hg (Finset.mem_filter.1 hP).2 hQ
  choose! a h_le_hyp_12114 h_step_hyp_27878 h_supp_mem_hyp_66 ha0 h_le_hyp_7376 using hloc
  have log_height_abs_le_lem : ∀ P, ((D P).toNat : ℤ) = D P := fun P => Int.toNat_of_nonneg (hD P)
  have hgA : f * ∏ P ∈ S, a P ^ (D P).toNat ∈ artinGaloisDef_962 k t := by
    refine artin_galois_le_lem_1960.2 fun P' hP' => ?_
    rw [map_mul, map_prod]
    by_cases h_mem_hyp_178 : P' ∈ S
    · rw [← Finset.mul_prod_erase S _ h_mem_hyp_178]
      have h2 : P'.1 (a P' ^ (D P').toNat) ≤ WithZero.exp (-(D P')) := by
        simpa [log_height_abs_le_lem] using artin_galois_le_lem_1816 (h_supp_mem_hyp_66 P' h_mem_hyp_178) (D P').toNat
      have h3 : ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat) ≤ 1 := Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (artin_galois_le_lem_1960.1 (h_le_hyp_12114 P (Finset.mem_of_mem_erase hP)) P' hP') _
      calc P'.1 f * (P'.1 (a P' ^ (D P').toNat) * ∏ P ∈ S.erase P', P'.1 (a P ^ (D P).toNat))
          ≤ WithZero.exp (D P') * (WithZero.exp (-(D P')) * 1) :=
            mul_le_mul' (artin_galois_iff_lem_392.1 hf P') (mul_le_mul' h2 h3)
        _ = 1 := by rw [mul_one, ← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    · have h_eq_hyp_7458 : D P' = 0 := by
        by_contra h
        exact h_mem_hyp_178 (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h, hP'⟩)
      have h1 : P'.1 f ≤ 1 := by simpa [h_eq_hyp_7458] using artin_galois_iff_lem_392.1 hf P'
      exact mul_le_one' h1 (Finset.prod_le_one fun P hP => by
        rw [map_pow]
        exact pow_le_one' (artin_galois_le_lem_1960.1 (h_le_hyp_12114 P hP) P' hP') _)
  have hpW : ∀ P ∈ S, a P ^ (D P).toNat ∈ R.W := fun P hP => pow_mem (h_step_hyp_27878 P hP) _
  have h_eq_hyp_8364 := artin_galois_le_lem_1960.1 (ht.artin_galois_mem_lem_1358 hgA) Q hQ
  rw [polynomial_rings_eq_lem_2366 h_mem_hyp_3396 (prod_mem hpW), prod_mem_lem_6 hpW, map_mul, map_prod] at h_eq_hyp_8364
  let c : CoreArithmeticNs226 k L → ℤ := fun P => if R.MatrixLinearExpansionNs t P Q then D P else 0
  have hfac : ∀ P ∈ S, Q.1 (R.combinatoricsGraphDef_30 (a P ^ (D P).toNat)) = WithZero.exp (-c P) := by
    intro P hP
    rw [abs_ne_zero_lem_310, map_pow, Q.sum_eq_zero_lem_206 (ha0 P hP), h_le_hyp_7376 P hP, ← WithZero.exp_nsmul]
    congr 1
    by_cases hN : R.MatrixLinearExpansionNs t P Q
    · simp [c, hN, log_height_abs_le_lem]
    · simp [c, hN]
  rw [Finset.prod_congr rfl hfac, sum_prod_mem_lem_178, Finset.sum_neg_distrib] at h_eq_hyp_8364
  have hc : ∑ P ∈ S, c P ≤ D.mapDomain sp Q := by
    rw [supp_sum_mem_lem_6]
    calc ∑ P ∈ S, c P ≤ ∑ P ∈ S, if sp P = Q then D P else 0 := Finset.sum_le_sum fun P _ => by
          by_cases hN : R.MatrixLinearExpansionNs t P Q
          · simp [c, hN, h_step_hyp_47996 P hN]
          · simp only [c, hN, ite_false]
            split_ifs
            · exact hD P
            · exact le_rfl
      _ ≤ ∑ P ∈ D.support, if sp P = Q then D P else 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ => by
            split_ifs
            · exact hD P
            · exact le_rfl
  calc Q.1 (R.combinatoricsGraphDef_30 f)
      = Q.1 (R.combinatoricsGraphDef_30 f) * WithZero.exp (-∑ P ∈ S, c P) * WithZero.exp (∑ P ∈ S, c P) := by
        rw [mul_assoc, ← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
    _ ≤ 1 * WithZero.exp (∑ P ∈ S, c P) := mul_le_mul' h_eq_hyp_8364 le_rfl
    _ ≤ WithZero.exp (D.mapDomain sp Q) := by rw [one_mul]; exact WithZero.exp_le_exp.2 hc

theorem ArtinGaloisNs20.artin_galois_prop_lem_806 (h : R.ArtinGaloisNs20)
    (mvpoly_poly_submodule_exists_lem_6 : ∀ D : CoreArithmeticNs1746 k L, 0 ≤ D → ∀ f ∈ matrixDef_200 D, R.combinatoricsGraphDef_30 f ∈ matrixDef_200 (D.mapDomain sp)) : R.ArtinGaloisNs1092 sp := by
  intro D f hf
  by_cases h_mem_hyp_3396 : f ∈ R.W
  swap
  · rw [artin_galois_eq_zero_lem_152 h_mem_hyp_3396]
    exact zero_mem _
  obtain ⟨t, ht⟩ := h.prop_fld_1206
  obtain ⟨P₀⟩ := (inferInstance : Nonempty (CoreArithmeticNs226 k L))
  set E : CoreArithmeticNs1746 k L := D⁻ + (2 * genus k L) • IsConvexMeasureExistsPred2 P₀ with hE
  have matrix_linear_exists_lem_288 : 0 ≤ (2 * genus k L) • IsConvexMeasureExistsPred2 P₀ := nsmul_nonneg (Finsupp.single_nonneg.2 zero_le_one) _
  have h_step_hyp_4904 : 0 ≤ E := add_nonneg (negPart_nonneg D) matrix_linear_exists_lem_288
  have h_finrank_le_hyp_124 : 2 * (genus k L : ℤ) ≤ E.degree := by
    have := MatrixLinearNs398.witt_subspace_le_lem_98 (negPart_nonneg D)
    rw [hE, map_add, map_nsmul, Finsupp.degree_single, nsmul_eq_mul, mul_one]
    push_cast
    omega
  have hDE : 0 ≤ D + E := by
    rw [hE, ← add_assoc]
    refine add_nonneg ?_ matrix_linear_exists_lem_288
    have := neg_le_negPart D
    rwa [neg_le_iff_add_nonneg, add_comm] at this
  have h_deg_eq_hyp_2 : (E.mapDomain sp).degree = E.degree := deg_le_lem sp E
  have hres : R.submoduleSubmoduleDef_6 (matrixDef_200 E) = matrixDef_200 (E.mapDomain sp) := by
    refine ht.artin_galois_eq_of_finrank_submodule_lem (mvpoly_poly_submodule_exists_lem_6 E h_step_hyp_4904) ?_
    have h1 := deg_eq_lem_80 (k := k) (L := L) (D := E) (by omega)
    have h2 := deg_eq_lem_80 (k := coreArithmeticDef_352) (L := MatrixLinearNs380) (D := E.mapDomain sp) (by rw [h_deg_eq_hyp_2, ← h.finrank_mem_lem_8]; omega)
    rw [← h.finrank_mem_lem_8, h_deg_eq_hyp_2] at h2
    unfold tensorLiouvilleDef_12 at h1 h2
    omega
  refine artin_galois_iff_lem_392.2 fun Q => ?_
  obtain ⟨ub, combinatoricsGraphDef_132, h_ne_zero_hyp_412, h_step_hyp_13744⟩ := artin_galois_exists_of_deg_lem_2 (k := coreArithmeticDef_352) (L := MatrixLinearNs380) (D := E.mapDomain sp)
    (by rw [h_deg_eq_hyp_2, ← h.finrank_mem_lem_8]; exact h_finrank_le_hyp_124) {Q}
  obtain ⟨u, h_mem_hyp_1296, h_mem_hyp_3224, rfl⟩ := artin_galois_iff_of_submodule_lem_6.1 (hres ▸ combinatoricsGraphDef_132)
  have hfu := mvpoly_poly_submodule_exists_lem_6 (D + E) hDE (f * u) (artin_galois_mem_lem_690 hf h_mem_hyp_1296)
  rw [polynomial_rings_eq_lem_2366 h_mem_hyp_3396 h_mem_hyp_3224, Finsupp.mapDomain_add] at hfu
  have hQ := artin_galois_iff_lem_392.1 hfu Q
  rw [map_mul, Finsupp.add_apply, WithZero.exp_add, Q.sum_eq_zero_lem_206 h_ne_zero_hyp_412, h_step_hyp_13744 Q (Finset.mem_singleton_self Q),
    neg_neg] at hQ
  exact (mul_le_mul_iff_left₀ (zero_lt_iff.2 WithZero.exp_ne_zero)).1 hQ

theorem ArtinGaloisNs20.artin_galois_exists_lem_100 (h : R.ArtinGaloisNs20) : ∃ sp, R.ArtinGaloisNs1092 sp := by
  obtain ⟨sp, mvpoly_poly_submodule_exists_lem_6⟩ := h.artin_galois_le_lem_824
  exact ⟨sp, h.artin_galois_prop_lem_806 fun _ hD _ hf => artin_galois_mem_lem_926 h.finrank_mem_lem_8 mvpoly_poly_submodule_exists_lem_6 hD hf⟩

end MatrixLinearNs112

end Arithmetic2.CurveReduction
