import Proofs.MvPolynomial.MvpolyPolyAlgHom24

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486

open aux_sym_5167.AuxNs6291

private theorem aux_eq_lem_11334 {i lt aux_sym_2767 : Fin 2} (aux_sym_8036 : lt ≠ aux_sym_2767) (hi : i ≠ aux_sym_2767) : i = lt := by
  fin_cases i <;> fin_cases lt <;> fin_cases aux_sym_2767 <;> simp_all

private theorem mvpoly_poly_eq_lem_60 {k A : Type} [Field k] [CommRing A] [Algebra k A] {lt aux_sym_2767 : Fin 2}
    (aux_sym_8036 : lt ≠ aux_sym_2767) (w : Fin 2 → A) (g : MvPolynomial (Fin 2) k) :
    (mvpolyPolyAevalDef_13 aux_sym_2767 g).eval₂ (Polynomial.aeval (w lt)).toRingHom (w aux_sym_2767) = MvPolynomial.aeval w g := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyAevalDef_13, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [mvpolyPolyAevalDef_13, map_add, Polynomial.eval₂_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [mvpolyPolyAevalDef_13, map_mul, Polynomial.eval₂_mul, MvPolynomial.aeval_X] at *
    rw [ih]
    congr 1
    by_cases hi : i = aux_sym_2767
    · subst hi
      simp
    · have aux_sym_5033 := aux_eq_lem_11334 aux_sym_8036 hi
      subst aux_sym_5033
      simp [hi]

private theorem mvpoly_poly_eq_lem_53 {k : Type} [Field k] (aux_sym_2767 : Fin 2) (g : MvPolynomial (Fin 2) k) :
    Polynomial.derivative (mvpolyPolyAevalDef_13 aux_sym_2767 g) = mvpolyPolyAevalDef_13 aux_sym_2767 (MvPolynomial.pderiv aux_sym_2767 g) := by
  induction g using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyAevalDef_13, Polynomial.algebraMap_apply]
  | add f g hf hg =>
    simp only [mvpolyPolyAevalDef_13, map_add] at *
    rw [hf, hg]
  | mul_X f i ih =>
    simp only [mvpolyPolyAevalDef_13, map_mul, Polynomial.derivative_mul, MvPolynomial.pderiv_mul, map_add,
      MvPolynomial.aeval_X] at *
    rw [ih]
    by_cases hi : i = aux_sym_2767
    · subst hi
      simp
    · simp [hi, MvPolynomial.pderiv_X]

private theorem aux_sym_10227 {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]
    (hL : AuxNs2638) (P : aux_sym_9762 k K) {x : K} (hx : P.aux_decl_218 0 x) (q : Polynomial k) :
    P.aux_decl_218 0 (Polynomial.aeval x q) ∧ P.val (Polynomial.aeval x q) = q.eval (P.val x) := by
  induction q using Polynomial.induction_on with
  | C c =>
    rw [Polynomial.aeval_C, Polynomial.eval_C]
    exact ⟨P.aux_sym_1816 hL.fld_124 c, P.alg_hom_eq_lem_71 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 c⟩
  | add p q hp hq =>
    rw [map_add, Polynomial.eval_add,
      P.aux_lem_530 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 hp.1 hq.1, hp.2, hq.2]
    exact ⟨hL.aux_sym_3120 k K P 0 _ _ hp.1 hq.1, rfl⟩
  | monomial n c ih =>
    have e : Polynomial.C c * Polynomial.X ^ (n + 1) =
        Polynomial.C c * Polynomial.X ^ n * Polynomial.X := by ring
    rw [e, map_mul, Polynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      P.aux_lem_585 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 ih.1 hx, ih.2]
    exact ⟨by simpa using P.aux_sym_1014 hL.aux_sym_7194 ih.1 hx, rfl⟩

theorem mvpoly_alg_hom_eq_zero_of_intermediate_field_lem {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
    (hL : AuxNs2638) (lt aux_sym_2767 : Fin 2) (aux_sym_8036 : lt ≠ aux_sym_2767) (v : Fin 2 → F)
    (g : MvPolynomial (Fin 2) k) (hg : MvPolynomial.aeval v g = 0) (h_step_16576 : (mvpolyPolyAevalDef_13 aux_sym_2767 g).Monic)
    (aux_sym_8921 : ((mvpolyPolyAevalDef_13 aux_sym_2767 g).natDegree : ℤ) = (aux_decl_448 k (v lt)).aux_sym_5160)
    (hgen : IntermediateField.adjoin k {v lt, v aux_sym_2767} = ⊤)
    (hreg : ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 0 (v lt) → Q.aux_decl_218 0 (v aux_sym_2767))
    (hnc : ∀ c : k, v lt ≠ algebraMap k F c) (p : Fin 2 → k) (hp : MvPolynomial.eval p g = 0) :
    (∃ Q : aux_sym_9762 k F, ∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) ∧
    ∀ Q : aux_sym_9762 k F, (∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i))) →
      (∀ Q' : aux_sym_9762 k F, (∀ i, Q'.aux_decl_218 1 (v i - algebraMap k F (p i))) → Q' = Q) →
      MvPolynomial.eval p (MvPolynomial.pderiv aux_sym_2767 g) = 0 →
      Q.aux_decl_218 2 (v lt - algebraMap k F (p lt)) := by
  classical
  have hF0 : IntermediateField.adjoin k {v lt} ≠ ⊥ := by
    intro h
    have hmem : v lt ∈ IntermediateField.adjoin k {v lt} :=
      IntermediateField.mem_adjoin_simple_self k (v lt)
    rw [h, IntermediateField.mem_bot] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hnc c hc.symm
  obtain ⟨h_step_46461, h_step_27840⟩ := hL.fld_1821 k F _ hF0
  obtain ⟨-, hpd⟩ := hL.aux_sym_5160 k F (v lt) hnc
  set aux_sym_849 : IntermediateField k F := IntermediateField.adjoin k {v lt} with h_step_552
  have := h_step_46461
  have := h_step_27840
  obtain ⟨t0, aux_sym_9449⟩ : ∃ t0 : aux_sym_849, algebraMap aux_sym_849 F t0 = v lt :=
    ⟨_, IntermediateField.AdjoinSimple.algebraMap_gen k (v lt)⟩
  have hn : (mvpolyPolyAevalDef_13 aux_sym_2767 g).natDegree = Module.finrank aux_sym_849 F := by exact_mod_cast aux_sym_8921.trans hpd
  obtain ⟨H, h_step_41540⟩ : ∃ H : Polynomial aux_sym_849, H = (mvpolyPolyAevalDef_13 aux_sym_2767 g).map (Polynomial.aeval (R := k) t0).toRingHom :=
    ⟨_, rfl⟩
  obtain ⟨h0, h_step_35335⟩ :
      ∃ h0 : Polynomial k, h0 = (mvpolyPolyAevalDef_13 aux_sym_2767 g).map (Polynomial.aeval (p lt)).toRingHom := ⟨_, rfl⟩
  have h_step_19854 : H.Monic := h_step_41540 ▸ h_step_16576.map _
  have h_step_22732 : H.natDegree = Module.finrank aux_sym_849 F := by rw [h_step_41540, h_step_16576.natDegree_map, hn]
  have hcomp : (algebraMap aux_sym_849 F).comp (Polynomial.aeval (R := k) t0).toRingHom =
      (Polynomial.aeval (v lt)).toRingHom := by
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← aux_sym_9449]
    exact (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k aux_sym_849 F) t0 q).symm
  have hHs : Polynomial.aeval (v aux_sym_2767) H = 0 := by
    rw [h_step_41540, Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, mvpoly_poly_eq_lem_60 aux_sym_8036 v g, hg]
  have h_step_20985 : ∀ f : MvPolynomial (Fin 2) k, MvPolynomial.aeval p f = MvPolynomial.eval p f := by
    intro f
    rw [MvPolynomial.aeval_def, Algebra.algebraMap_self]
    rfl
  have h_step_27845 : h0.eval (p aux_sym_2767) = 0 := by
    rw [h_step_35335, Polynomial.eval_map, mvpoly_poly_eq_lem_60 aux_sym_8036 p g, h_step_20985, hp]
  have h_step_39675 : MvPolynomial.eval p (MvPolynomial.pderiv aux_sym_2767 g) = 0 →
      (Polynomial.derivative h0).eval (p aux_sym_2767) = 0 := by
    intro hd
    rw [h_step_35335, Polynomial.derivative_map, mvpoly_poly_eq_lem_53, Polynomial.eval_map,
      mvpoly_poly_eq_lem_60 aux_sym_8036 p, h_step_20985, hd]
  have hint : IsIntegral aux_sym_849 (v aux_sym_2767) := Algebra.IsIntegral.isIntegral _
  have htop : IntermediateField.adjoin aux_sym_849 {v aux_sym_2767} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin k {v lt, v aux_sym_2767} := by rw [hgen]; trivial
    rw [← IntermediateField.adjoin_simple_adjoin_simple] at hx
    exact hx
  have aux_sym_2099 : (minpoly aux_sym_849 (v aux_sym_2767)).natDegree = Module.finrank aux_sym_849 F := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  have h_step_24479 : H = minpoly aux_sym_849 (v aux_sym_2767) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) h_step_19854
      (minpoly.dvd aux_sym_849 _ hHs) (by rw [h_step_22732, aux_sym_2099])
  have hχs : Polynomial.aeval (v aux_sym_2767) (LinearMap.mulLeft aux_sym_849 (v aux_sym_2767)).charpoly = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft aux_sym_849 (v aux_sym_2767))
    have h2 := Polynomial.aeval_algHom_apply (Algebra.lmul aux_sym_849 F) (v aux_sym_2767)
      (LinearMap.mulLeft aux_sym_849 (v aux_sym_2767)).charpoly
    have h3 := congrArg (fun f : Module.End aux_sym_849 F => f 1) (h2.symm.trans h1)
    simpa using h3
  have h_step_16747 : (LinearMap.mulLeft aux_sym_849 (v aux_sym_2767)).charpoly = H := by
    rw [h_step_24479]
    exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (LinearMap.charpoly_monic _) (minpoly.dvd aux_sym_849 _ hχs)
      (by rw [LinearMap.charpoly_natDegree, aux_sym_2099])
  obtain ⟨u0, h_step_4638⟩ : ∃ u0 : aux_sym_849, u0 = t0 - algebraMap k aux_sym_849 (p lt) := ⟨_, rfl⟩
  have h_step_29971 : algebraMap aux_sym_849 F u0 = v lt - algebraMap k F (p lt) := by
    rw [h_step_4638, map_sub, aux_sym_9449, ← IsScalarTower.algebraMap_apply]
  have hu : v lt - algebraMap k F (p lt) ≠ 0 := by
    intro h
    exact hnc (p lt) (sub_eq_zero.mp h)
  have hu0 : u0 ≠ 0 := by
    intro h
    rw [h, map_zero] at h_step_29971
    exact hu h_step_29971.symm
  have h_step_2201 : t0 ≠ 0 := by
    intro h
    rw [h, map_zero] at aux_sym_9449
    exact hnc 0 (by rw [map_zero, aux_sym_9449])
  have h_step_7145 : ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 1 (v lt - algebraMap k F (p lt)) → (Q.aux_sym_277 aux_sym_849).aux_decl_218 1 u0 := by
    intro Q hQ
    have h1 := (Q.aux_iff_lem_967 hu).mp hQ
    rw [← h_step_29971, hL.fld_1711 k aux_sym_849 F Q u0 hu0] at h1
    refine Or.inr ?_
    by_contra hlt
    have ho : (Q.aux_sym_277 aux_sym_849).aux_sym_61 u0 ≤ 0 := by omega
    nlinarith [(Nat.cast_nonneg (Q.aux_sym_5212 aux_sym_849) : (0 : ℤ) ≤ _)]
  have aux_sym_10764 : ∀ Q : aux_sym_9762 k F, (Q.aux_sym_277 aux_sym_849).aux_decl_218 1 u0 → Q.aux_sym_5212 aux_sym_849 ≠ 0 →
      Q.aux_decl_218 1 (v lt - algebraMap k F (p lt)) := by
    intro Q hP hr
    refine Or.inr ?_
    rw [← h_step_29971, hL.fld_1711 k aux_sym_849 F Q u0 hu0]
    have h1 := ((Q.aux_sym_277 aux_sym_849).aux_iff_lem_967 hu0).mp hP
    have h2 : (1 : ℤ) ≤ Q.aux_sym_5212 aux_sym_849 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hr
    nlinarith
  have hP0 : ∀ P0 : aux_sym_9762 k aux_sym_849, P0.aux_decl_218 1 u0 → P0.aux_decl_218 0 t0 ∧ P0.val t0 = p lt := by
    intro P0 h
    rw [h_step_4638] at h
    refine ⟨?_, P0.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 h⟩
    have e : t0 = (t0 - algebraMap k aux_sym_849 (p lt)) + algebraMap k aux_sym_849 (p lt) := by ring
    rw [e]
    exact hL.aux_sym_3120 k aux_sym_849 P0 0 _ _ (P0.aux_lem_27824 (by norm_num) h) (P0.aux_sym_1816 hL.fld_124 _)
  have h_step_6056 : ∀ Q : aux_sym_9762 k F, (Q.aux_sym_277 aux_sym_849).aux_decl_218 1 u0 → Q.aux_decl_218 0 (v aux_sym_2767) := by
    intro Q hP
    apply hreg
    have h1 := (((Q.aux_sym_277 aux_sym_849).aux_iff_lem_967 h_step_2201).mp (hP0 _ hP).1)
    refine Or.inr ?_
    rw [← aux_sym_9449, hL.fld_1711 k aux_sym_849 F Q t0 h_step_2201]
    exact mul_nonneg (Nat.cast_nonneg _) h1
  have hLHS : ∀ P0 : aux_sym_9762 k aux_sym_849, P0.aux_decl_218 1 u0 →
      ∑ i ∈ Finset.range (H.natDegree + 1),
        Polynomial.C (P0.val (H.coeff i)) * Polynomial.X ^ i = h0 := by
    intro P0 hP
    obtain ⟨aux_sym_1561, aux_sym_1515⟩ := hP0 P0 hP
    have hc : ∀ i, P0.val (H.coeff i) = h0.coeff i := by
      intro i
      have h1 := (aux_sym_10227 hL P0 aux_sym_1561 ((mvpolyPolyAevalDef_13 aux_sym_2767 g).coeff i)).2
      rw [aux_sym_1515] at h1
      rw [h_step_41540, h_step_35335, Polynomial.coeff_map, Polynomial.coeff_map]
      simpa [Polynomial.coe_aeval_eq_eval] using h1
    simp_rw [hc, Polynomial.C_mul_X_pow_eq_monomial]
    refine (Polynomial.as_sum_range' h0 _ ?_).symm
    have : h0.natDegree ≤ H.natDegree := by
      rw [h_step_35335, h_step_41540, h_step_16576.natDegree_map, h_step_16576.natDegree_map]
    omega
  have h_step_20175 : ∀ Q : aux_sym_9762 k F, Q.aux_decl_218 1 (v lt - algebraMap k F (p lt)) →
      Q.aux_decl_218 1 (v aux_sym_2767 - algebraMap k F (p aux_sym_2767)) → ∀ i, Q.aux_decl_218 1 (v i - algebraMap k F (p i)) := by
    intro Q h1 h2 i
    by_cases hi : i = aux_sym_2767
    · subst hi
      exact h2
    · rw [aux_eq_lem_11334 aux_sym_8036 hi]
      exact h1
  have h_step_34820 : ∀ P0 : aux_sym_9762 k aux_sym_849, P0.aux_decl_218 1 u0 → ∃ S : Finset (aux_sym_9762 k F),
      (∀ Q, Q.aux_sym_277 aux_sym_849 = P0 ↔ Q ∈ S) ∧
      h0 = ∏ Q ∈ S, (Polynomial.X - Polynomial.C (Q.val (v aux_sym_2767))) ^ Q.aux_sym_5212 aux_sym_849 := by
    intro P0 hP
    obtain ⟨S, hS, -, aux_sym_8200⟩ := hL.fld_1410 k aux_sym_849 F P0 (v aux_sym_2767)
      (fun Q hQ => h_step_6056 Q (by rw [hQ]; exact hP))
    rw [h_step_16747, hLHS P0 hP] at aux_sym_8200
    exact ⟨S, hS, aux_sym_8200⟩
  refine ⟨?_, ?_⟩
  ·
    have aux_sym_6647 : ∃ Q : aux_sym_9762 k F, Q.aux_decl_218 1 (v lt - algebraMap k F (p lt)) := by
      by_contra hno
      push Not at hno
      have hle : ∀ Q : aux_sym_9762 k F, Q.aux_sym_61 (v lt - algebraMap k F (p lt)) ≤ 0 := by
        intro Q
        have h := hno Q
        simp only [aux_sym_9762.aux_decl_218, not_or, not_le] at h
        omega
      have h_step_52772 : ∃ Q : aux_sym_9762 k F, Q.aux_sym_61 (v lt - algebraMap k F (p lt)) < 0 := by
        by_contra h
        push Not at h
        obtain ⟨c, hc⟩ := hL.fld_1799 k F _ (fun Q => Or.inr (h Q))
        exact hnc (c + p lt) (by rw [map_add, ← hc]; ring)
      obtain ⟨aux_sym_9284, h_step_17208⟩ := h_step_52772
      have h_step_47511 := hL.fld_2902 k F _ hu
      simp only [AuxNs84.aux_sym_377, Finsupp.sum] at h_step_47511
      have hmem : aux_sym_9284 ∈ (aux_decl_448 k (v lt - algebraMap k F (p lt))).support := by
        rw [Finsupp.mem_support_iff, aux_sym_171 hL.fld_2726 hu aux_sym_9284]
        omega
      rw [← Finset.add_sum_erase _ _ hmem, aux_sym_171 hL.fld_2726 hu aux_sym_9284] at h_step_47511
      have h_step_12352 : ∑ x ∈ (aux_decl_448 k (v lt - algebraMap k F (p lt))).support.erase aux_sym_9284,
          (aux_decl_448 k (v lt - algebraMap k F (p lt))) x ≤ 0 :=
        Finset.sum_nonpos fun Q _ => by rw [aux_sym_171 hL.fld_2726 hu Q]; exact hle Q
      omega
    obtain ⟨aux_sym_4884, h_step_8187⟩ := aux_sym_6647
    have hP := h_step_7145 aux_sym_4884 h_step_8187
    obtain ⟨S, hS, aux_sym_8200⟩ := h_step_34820 _ hP
    have h := congrArg (Polynomial.eval (p aux_sym_2767)) aux_sym_8200
    rw [h_step_27845, Polynomial.eval_prod] at h
    obtain ⟨Q, h_step_22712, hQ⟩ := Finset.prod_eq_zero_iff.mp h.symm
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hQ
    have hr : Q.aux_sym_5212 aux_sym_849 ≠ 0 := by
      intro h'
      rw [h', pow_zero] at hQ
      exact one_ne_zero hQ
    have aux_sym_6589 : Q.val (v aux_sym_2767) = p aux_sym_2767 := (sub_eq_zero.mp ((pow_eq_zero_iff hr).mp hQ)).symm
    have hPQ : (Q.aux_sym_277 aux_sym_849).aux_decl_218 1 u0 := by rw [(hS Q).mpr h_step_22712]; exact hP
    refine ⟨Q, h_step_20175 Q (aux_sym_10764 Q hPQ hr) ?_⟩
    have h2 := Q.aux_sym_1310 hL.aux_sym_7926 (h_step_6056 Q hPQ)
    rwa [aux_sym_6589] at h2
  ·
    intro Q hQ huniq aux_sym_2511
    have hP := h_step_7145 Q (hQ lt)
    obtain ⟨S, hS, aux_sym_8200⟩ := h_step_34820 _ hP
    have h_step_22712 : Q ∈ S := (hS Q).mp rfl
    have h_step_41411 : Q.val (v aux_sym_2767) = p aux_sym_2767 :=
      Q.aux_lem_611 hL.aux_sym_7194 hL.aux_sym_3120 hL.fld_124 hL.aux_sym_7926 (hQ aux_sym_2767)
    rw [← Finset.mul_prod_erase S _ h_step_22712, h_step_41411] at aux_sym_8200
    have hR : (∏ Q' ∈ S.erase Q,
        (Polynomial.X - Polynomial.C (Q'.val (v aux_sym_2767))) ^ Q'.aux_sym_5212 aux_sym_849).eval (p aux_sym_2767) ≠ 0 := by
      rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro Q' hQ'
      rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      by_cases hr : Q'.aux_sym_5212 aux_sym_849 = 0
      · rw [hr, pow_zero]
        exact one_ne_zero
      apply pow_ne_zero
      intro aux_sym_6589
      have hv' : Q'.val (v aux_sym_2767) = p aux_sym_2767 := (sub_eq_zero.mp aux_sym_6589).symm
      obtain ⟨hne', h_step_38079⟩ := Finset.mem_erase.mp hQ'
      have hPQ : (Q'.aux_sym_277 aux_sym_849).aux_decl_218 1 u0 := by rw [(hS Q').mpr h_step_38079]; exact hP
      have h2 := Q'.aux_sym_1310 hL.aux_sym_7926 (h_step_6056 Q' hPQ)
      rw [hv'] at h2
      exact hne' (huniq Q' (h_step_20175 Q' (aux_sym_10764 Q' hPQ hr) h2))
    have aux_sym_4352 : 2 ≤ Q.aux_sym_5212 aux_sym_849 := by
      by_contra hlt
      have h_step_49023 : Q.aux_sym_5212 aux_sym_849 = 0 ∨ Q.aux_sym_5212 aux_sym_849 = 1 := by omega
      rcases h_step_49023 with h | h
      · rw [h, pow_zero, one_mul] at aux_sym_8200
        rw [aux_sym_8200] at h_step_27845
        exact hR h_step_27845
      · have hd := h_step_39675 aux_sym_2511
        rw [aux_sym_8200, h, pow_one] at hd
        simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
          Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul,
          add_zero] at hd
        exact hR hd
    refine Or.inr ?_
    rw [← h_step_29971, hL.fld_1711 k aux_sym_849 F Q u0 hu0]
    have h1 := ((Q.aux_sym_277 aux_sym_849).aux_iff_lem_967 hu0).mp hP
    have h2 : (2 : ℤ) ≤ Q.aux_sym_5212 aux_sym_849 := by exact_mod_cast aux_sym_4352
    nlinarith

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs486
