module

public import Proofs.ArtinGalois.ArtinGaloisValuesNs8ValuesPolynomialRingsEq

@[expose] public section

noncomputable section

namespace Arithmetic2.V.SchemeSetting

open MvPolynomial Encodable Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting.ArtinGaloisValuesNs8

private lemma convex_measure_exists_lem_112 (hL : IsMvpolyPolyDerivIffPred) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : PolynomialRingsNs1598)
    (hC : C.combinatoricsGraphDef a (a + n) = true) (polynomial_rings_eq_lem_148 : ∀ q ∈ C.polynomialRingsDef_1160, SearchProcedure.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : SchemesCurvesNs632 y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.complex_analytic_eq_lem_98, A.x i = x' t) ∧
      (∀ i, Bounded2 E (A.ρ i)) ∧ Bounded2 (IsArtinGaloisLePred28 E) A.inv := by
  classical
  obtain ⟨U, V, R, ConvexMeasureGenNs, T⟩ := C
  have h_coeff_eq_hyp_48 := hC
  simp only [PolynomialRingsNs1598.combinatoricsGraphDef, PolynomialRingsNs1598.complex_analytic_eq_lem_98, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at h_coeff_eq_hyp_48
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, h_step_hyp_9172⟩, hT⟩, h_ideal_mem_hyp_38⟩, h_step_hyp_18228⟩, h_step_hyp_56194⟩, h_step_hyp_8726⟩ := h_coeff_eq_hyp_48
  have h_ideal_norm_ideal_hyp_2 : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (h_ideal_mem_hyp_38 t ht).2
  let ind : Fin n ⊕ Fin V.length → ℕ := Sum.elim (fun p => (p : ℕ)) (fun q => n + q)
  let e : Fin a ⊕ Fin n ⊕ Fin V.length → ℕ :=
    Sum.elim (fun i => (i : ℕ)) (fun t => (U ++ V).getD (ind t) 0)
  have hind : ∀ t, ind t < (U ++ V).length := by
    rintro (p | q)
    · simp only [ind, Sum.elim_inl, List.length_append]; have := p.isLt; omega
    · simp only [ind, Sum.elim_inr, List.length_append]; have := q.isLt; omega
  have hgen : ∀ t, e (.inr t) ∈ U ++ V := fun t => by
    simp only [e, Sum.elim_inr]
    rw [List.getD_eq_getElem _ _ (hind t)]
    exact List.getElem_mem _
  have he : Function.Injective e := by
    rintro (i | t) (i' | t') h
    · simp only [e, Sum.elim_inl] at h
      exact congrArg _ (Fin.ext h)
    · exfalso
      have h1 := (h_ideal_mem_hyp_38 _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (h_ideal_mem_hyp_38 _ (hgen t)).1
      rw [h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i'.isLt
      omega
    · simp only [e, Sum.elim_inr] at h
      rw [List.getD_eq_getElem _ _ (hind t), List.getD_eq_getElem _ _ (hind t')] at h
      have h2 := (hnd.getElem_inj_iff).1 h
      congr 1
      rcases t with p | q <;> rcases t' with p' | q' <;>
        simp only [ind, Sum.elim_inl, Sum.elim_inr] at h2
      · exact congrArg _ (Fin.ext h2)
      · have := p.isLt; omega
      · have := p'.isLt; omega
      · exact congrArg _ (Fin.ext (by omega))
  have h_step_hyp_53530 : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with matrix_linear_eq_lem_14132 | matrix_linear_eq_lem_14132
      · exact ⟨.inr (.inl ⟨k, matrix_linear_eq_lem_14132⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have h_exp_eq_hyp_4 : ∀ p : SearchProcedure, p.IsAbsLtPred28 a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => h_step_hyp_53530 i (artin_galois_iff_lem_470.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have h_step_hyp_38376 : encode V ≤ E :=
    (artin_galois_le_lem_2532 (V, R, ConvexMeasureGenNs, T)).trans ((artin_galois_le_lem_1780 (U, V, R, ConvexMeasureGenNs, T)).trans hE)
  have hRE : encode R ≤ E := (artin_galois_le_lem_2532 (R, ConvexMeasureGenNs, T)).trans ((artin_galois_le_lem_1780 (V, R, ConvexMeasureGenNs, T)).trans
    ((artin_galois_le_lem_1780 (U, V, R, ConvexMeasureGenNs, T)).trans hE))
  have h_le_hyp_10310 : encode ConvexMeasureGenNs ≤ E := (artin_galois_le_lem_2532 (ConvexMeasureGenNs, T)).trans ((artin_galois_le_lem_1780 (R, ConvexMeasureGenNs, T)).trans
    ((artin_galois_le_lem_1780 (V, R, ConvexMeasureGenNs, T)).trans ((artin_galois_le_lem_1780 (U, V, R, ConvexMeasureGenNs, T)).trans hE)))
  have h_mem_hyp_2030 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((ConvexMeasureGenNs.getD c []).getD l []).IsAbsLtPred28 a (U ++ V) = true ∧
      encode ((ConvexMeasureGenNs.getD c []).getD l []) ≤ E := by
    intro c l
    rcases abs_eq_zero_lem_104 ConvexMeasureGenNs [] c with hc | hc
    · rcases abs_eq_zero_lem_104 (ConvexMeasureGenNs.getD c []) [] l with hl | hl
      · exact ⟨h_step_hyp_56194 _ hc _ hl, (artin_galois_le_of_abs_lem_6 hl).trans ((artin_galois_le_of_abs_lem_6 hc).trans h_le_hyp_10310)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    SearchProcedure.val (IsMvpolyPolyExistsPred226 e) (R.getD r [])
  let MatrixLinearNs898 : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => SearchProcedure.val (IsMvpolyPolyExistsPred226 e) ((ConvexMeasureGenNs.getD c []).getD l [])
  have diff_deriv_eq_lem_12 : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : SearchProcedure), p.IsAbsLtPred28 a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (SearchProcedure.val (IsMvpolyPolyExistsPred226 e) p)) =
        SearchProcedure.val x' (p.tendsto_exists_lem (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      artin_galois_eq_lem_2026 e p (h_exp_eq_hyp_4 p hp), mvpoly_poly_deriv_eq_lem_174 hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, h_ideal_norm_ideal_hyp_2]
  have h_step_hyp_7114 : (Matrix.of fun r l : Fin V.length =>
        SearchProcedure.val x' ((R.getD r []).tendsto_exists_lem ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => SearchProcedure.val x' ((ConvexMeasureGenNs.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < ConvexMeasureGenNs.length := by have := c.isLt; omega
    have hm : (SearchProcedure.sum_eq_lem_42 (V.map fun l => R[r].tendsto_exists_lem l) ConvexMeasureGenNs[c]).core_arithmetic_prop_lem_12
        (if (r : ℕ) = c then [(false, [])] else []) ∈ PolynomialRingsNs1598.polynomialRingsDef_1160 (U, V, R, ConvexMeasureGenNs, T) := by
      simp only [PolynomialRingsNs1598.polynomialRingsDef_1160, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), artin_galois_mem_lem_406 hr, (ConvexMeasureGenNs[c], c), artin_galois_mem_lem_406 hc, rfl⟩)
    have h := polynomial_rings_eq_lem_148 _ hm
    rw [artin_galois_mem_lem_14 hL, sub_eq_zero, artin_galois_eq_of_abs_sum_lem hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : SearchProcedure.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [SearchProcedure.val]
      · have h_le_hyp_2100 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, h_le_hyp_2100, polynomial_rings_eq_zero_lem_332]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].tendsto_exists_lem l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, MatrixLinearNs898.det, ?_, ?_, ?_, ?_⟩ : SchemesCurvesNs632 y n),
    (length_le_encode V).trans h_step_hyp_38376, fun i => ⟨_, hgen i, rfl⟩,
    fun r => artin_galois_prop_lem_1846 e ((artin_galois_le_of_abs_lem_6 (h_mem_hyp_2030 r)).trans hRE), ?_⟩
  · intro t h0
    have := artin_galois_eq_lem_4602 (U, V, R, ConvexMeasureGenNs, T) polynomial_rings_eq_lem_148 (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (artin_galois_eq_lem_5172 e _ (h_exp_eq_hyp_4 _ (h_step_hyp_18228 _ (h_mem_hyp_2030 r))) x').trans
      (polynomial_rings_eq_lem_148 _ (by
        simp only [PolynomialRingsNs1598.polynomialRingsDef_1160, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (h_mem_hyp_2030 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix MatrixLinearNs898 =
        Matrix.of fun l c : Fin V.length => SearchProcedure.val x' ((ConvexMeasureGenNs.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MatrixLinearNs898]
      exact artin_galois_eq_lem_5172 e _ (h_exp_eq_hyp_4 _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          SearchProcedure.val x' ((R.getD r []).tendsto_exists_lem ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact diff_deriv_eq_lem_12 _ _ (h_step_hyp_18228 _ (h_mem_hyp_2030 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, h_step_hyp_7114, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := h_step_hyp_8726 _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        PolynomialRingsNs1598.polynomialRingsDef_1160 (U, V, R, ConvexMeasureGenNs, T) := by
      simp only [PolynomialRingsNs1598.polynomialRingsDef_1160, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), artin_galois_mem_lem_406 ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [SearchProcedure.val] using polynomial_rings_eq_lem_148 _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := h_step_hyp_53530 j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have coeff_ne_zero_of_val_lem : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := artin_galois_eq_lem_4602 (U, V, R, ConvexMeasureGenNs, T) polynomial_rings_eq_lem_148 h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff coeff_ne_zero_of_val_lem]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := det_nat_deg_le_of_matrix_lem MatrixLinearNs898 (D := E) (B := E)
      (fun l c => (tot_deg_le_lem_4 e (hM c l).2).1)
      (fun l c => (tot_deg_le_lem_4 e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := artin_galois_le_lem_3426 ((length_le_encode V).trans h_step_hyp_38376)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma artin_galois_le_lem_3656 (hL : IsMvpolyPolyDerivIffPred) {a n : ℕ} (P : PolynomialRingsNs1712) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : SearchProcedure.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ IsArtinGaloisLePred28 (encode P), ∃ A : Fin J → SchemesCurvesNs632 (fun i : Fin a => x i) n,
      IsArtinGaloisExistsPred A ∧ ∀ j, (A j).s ≤ IsArtinGaloisLePred28 (encode P) ∧
        (∀ i, QuotOfSize (IsArtinGaloisLePred28 (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, Bounded2 (IsArtinGaloisLePred28 (encode P)) ((A j).ρ i)) ∧
        Bounded2 (IsArtinGaloisLePred28 (encode P)) (A j).inv := by
  classical
  have h_coeff_eq_hyp_48 := hP
  simp only [PolynomialRingsNs1712.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h_coeff_eq_hyp_48
  obtain ⟨⟨⟨⟨⟨⟨h_le_hyp_8298, hD⟩, h_le_hyp_9776⟩, hlen⟩, h_step_hyp_40454⟩, h_step_hyp_21736⟩, hQ⟩ := h_coeff_eq_hyp_48
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => SearchProcedure.val x d.2 / SearchProcedure.val x d.1).getD 0
  have h_le_hyp_14334 : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have h_finrank_ne_zero_hyp_2 : ∀ d ∈ P.2.1, SearchProcedure.val x d.1 ≠ 0 := fun d hd =>
    polynomial_rings_ne_zero_lem_4 hL hx (artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 (hD d hd).1).1) (artin_galois_iff_lem_826.1 (hD d hd).1).2
  have h_integral_hyp_50 : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → SearchProcedure.val x' p = SearchProcedure.val x p :=
    fun p hp => combinatorics_graph_eq_lem_1748 fun m hm i hi => h_le_hyp_14334 i (by have := hp m hm i hi; omega)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, SearchProcedure.val x' q = 0 := by
    intro q hq
    simp only [PolynomialRingsNs1712.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [h_integral_hyp_50 _ (artin_galois_lt_lem_288 h_le_hyp_8298)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = SearchProcedure.val x d.2 / SearchProcedure.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have core_arithmetic_eq_lem_15176 : SearchProcedure.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [SearchProcedure.val]
      rw [artin_galois_mem_lem_14 hL, artin_galois_mem_lem_24 hL, core_arithmetic_eq_lem_15176, hxi, h_integral_hyp_50 _ (artin_galois_lt_lem_288 (hD d hdm).2),
        h_integral_hyp_50 _ (polynomial_rings_le_of_mvpoly_poly_lem_152 _ (artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (h_finrank_ne_zero_hyp_2 d hdm), sub_self]
  have polynomial_rings_eq_lem_148 : ∀ q ∈ P.polynomialRingsDef_1160, SearchProcedure.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := artin_galois_exists_lem_410 h_step_hyp_21736 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := artin_galois_eq_zero_lem_378 hL x' hz
    rw [artin_galois_mem_lem_14 hL, artin_galois_mem_lem_24 hL, artin_galois_eq_zero_lem_108 hL x' _ _ heq, sub_zero] at h1
    have coeff_ne_zero_of_val_lem : SearchProcedure.val x' r.1 ≠ 0 := by
      rw [h_integral_hyp_50 _ (polynomial_rings_le_of_mvpoly_poly_lem_152 _ (artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 hs).1))]
      exact polynomial_rings_ne_zero_lem_4 hL hx (artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 hs).1) (artin_galois_iff_lem_826.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left coeff_ne_zero_of_val_lem
  have h_mem_hyp_1046 : ∀ C ∈ P.2.2.1, ∀ q ∈ C.polynomialRingsDef_1160, SearchProcedure.val x' q = 0 := fun C hC q hq =>
    polynomial_rings_eq_lem_148 q (by
      simp only [PolynomialRingsNs1712.polynomialRingsDef_1160, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have h_mem_hyp_2526 : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => h_le_hyp_14334 i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have h_le_hyp_1806 : encode P.2.2.1 ≤ E :=
    (artin_galois_le_lem_2532 _).trans ((artin_galois_le_lem_1780 _).trans (artin_galois_le_lem_1780 P))
  have h_le_hyp_9832 : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (artin_galois_le_of_abs_lem_6 hC).trans h_le_hyp_1806
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.complex_analytic_eq_lem_98, N < t := fun C hC t ht => by
    have h := h_le_hyp_9776 C hC
    simp only [PolynomialRingsNs1598.combinatoricsGraphDef, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → QuotOfSize E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => SearchProcedure.val x d.2 / SearchProcedure.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have h_finrank_lt_hyp_2 : encode d ≤ E :=
        (artin_galois_le_of_abs_lem_6 hdm).trans ((artin_galois_le_lem_2532 _).trans (artin_galois_le_lem_1780 P))
      have hr : ∀ p : SearchProcedure, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152 _ (artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 (hD d hdm).1).1)
      have h2 := artin_galois_lt_lem_288 (hD d hdm).2
      refine ⟨SearchProcedure.val (IsMvpolyPolyExistsPred226 Fin.val) d.2, SearchProcedure.val (IsMvpolyPolyExistsPred226 Fin.val) d.1,
        artin_galois_prop_lem_1846 _ ((artin_galois_le_lem_1780 d).trans h_finrank_lt_hyp_2),
        artin_galois_prop_lem_1846 _ ((artin_galois_le_lem_2532 d).trans h_finrank_lt_hyp_2), ?_, ?_⟩
      · rw [artin_galois_eq_lem_5172 _ _ (hr _ h1) x]
        exact h_finrank_ne_zero_hyp_2 d hdm
      · rw [artin_galois_eq_lem_5172 _ _ (hr _ h1) x, artin_galois_eq_lem_5172 _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (h_finrank_ne_zero_hyp_2 d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : SchemesCurvesNs632 (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).complex_analytic_eq_lem_98, A.x i = x' t) ∧ (∀ i, Bounded2 E (A.ρ i)) ∧
      Bounded2 (IsArtinGaloisLePred28 E) A.inv := fun j =>
    convex_measure_exists_lem_112 hL x' _ (fun i => h_le_hyp_14334 i (by have := i.isLt; omega)) _
      (h_le_hyp_9776 _ (List.getElem_mem _)) (h_mem_hyp_1046 _ (List.getElem_mem _)) h_mem_hyp_2526
      (h_le_hyp_9832 _ (List.getElem_mem _))
  choose A hAs hAx h_le_hyp_9232 h_step_hyp_12548 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (h_le_hyp_1806.trans (artin_galois_le_lem_68 E)), A, ?_,
    fun j => ⟨(hAs j).trans (artin_galois_le_lem_68 E), fun i => ?_,
      fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (artin_galois_le_lem_68 E) (h_le_hyp_9232 j i), h_step_hyp_12548 j⟩⟩
  · intro O hO
    by_contra hno
    have h_val_hyp_210 : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have h_step_hyp_23802 : ∀ l ∈ P.2.2.1.map (fun C => C.complex_analytic_eq_lem_98.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := h_val_hyp_210 ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        artin_galois_eq_lem_4602 _ (h_mem_hyp_1046 _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, h_ideal_norm_ideal_lt_hyp⟩ := artin_galois_eq_of_abs_lem_12 _ _ h_step_hyp_23802
    obtain ⟨IsNormLePred22, h_exp_le_hyp_16⟩ := artin_galois_exists_lem_410 hlen hch
    obtain ⟨⟨mvpoly_poly_supp_mem_lem_114, hus⟩, h_step_hyp_18768⟩ := h_step_hyp_40454 _ h_exp_le_hyp_16
    have h_mem_hyp_2024 : IsNormLePred22 ∈ P.2.2.2.1 := (List.of_mem_zip h_exp_le_hyp_16).1
    have zmodDef_48 : SearchProcedure.val x' IsNormLePred22.1 = SearchProcedure.val x' IsNormLePred22.2 := by
      rw [← sub_eq_zero, ← artin_galois_mem_lem_14 hL]
      exact polynomial_rings_eq_lem_148 _ (by
        simp only [PolynomialRingsNs1712.polynomialRingsDef_1160, List.mem_append, List.mem_map]
        exact Or.inr ⟨IsNormLePred22, h_mem_hyp_2024, rfl⟩)
    have h_step_hyp_47216 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [h_le_hyp_14334 i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (SearchProcedure.val x' IsNormLePred22.2) < 1 := by
      refine val_eq_of_abs_lem O x' IsNormLePred22.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases artin_galois_iff_lem_470.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (h_step_hyp_47216 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_ideal_norm_ideal_lt_hyp i h
          exact (val_lt_lem_232 O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := h_step_hyp_18768 m hm
        refine ⟨i, hi, ?_⟩
        rcases artin_galois_iff_lem_470.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_ideal_norm_ideal_lt_hyp i h
          exact val_lt_lem_232 O hu1 hu2
    have h_ne_zero_hyp_400 : ∀ m ∈ IsNormLePred22.1, ∀ i ∈ m.2, i < a := artin_galois_lt_lem_288 (artin_galois_iff_lem_826.1 mvpoly_poly_supp_mem_lem_114).1
    have hS : SearchProcedure.val x' IsNormLePred22.1 ∈ gen (fun i : Fin a => x i) := artin_galois_mem_lem_720 _ fun m hm i hi => by
      rw [h_le_hyp_14334 i (by have := h_ne_zero_hyp_400 m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, h_ne_zero_hyp_400 m hm i hi⟩, rfl⟩
    have coeff_ne_zero_of_val_lem : SearchProcedure.val x' IsNormLePred22.1 ≠ 0 := by
      have hN' : ∀ m ∈ IsNormLePred22.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := h_ne_zero_hyp_400 m hm i hi; omega
      rw [h_integral_hyp_50 _ (polynomial_rings_le_of_mvpoly_poly_lem_152 _ hN')]
      exact polynomial_rings_ne_zero_lem_4 hL hx hN' (artin_galois_iff_lem_826.1 mvpoly_poly_supp_mem_lem_114).2
    have hinv : O.valuation (SearchProcedure.val x' IsNormLePred22.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (SearchProcedure.val x' IsNormLePred22.1 * (SearchProcedure.val x' IsNormLePred22.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (SearchProcedure.val x' IsNormLePred22.1) * O.valuation (SearchProcedure.val x' IsNormLePred22.1)⁻¹
          ≤ O.valuation (SearchProcedure.val x' IsNormLePred22.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, zmodDef_48]; exact hlt
    rw [mul_inv_cancel₀ coeff_ne_zero_of_val_lem, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact core_arithmetic_le_lem_5596 (artin_galois_le_lem_68 E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem artin_galois_eq_lem_544 : IsArtinGaloisEqPred1596 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [polynomialRingsDef_118, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨mvpoly_poly_tot_deg_le_lem_206, core_arithmetic_eq_lem_7230⟩ := hc
  have h0 := artin_galois_eq_zero_lem_378 hL x mvpoly_poly_tot_deg_le_lem_206
  rw [artin_galois_mem_lem_14 hL, hw, zero_sub, neg_eq_zero, artin_galois_eq_lem_9428 hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, matrix_eq_zero_lem_168, A, hA, h_coeff_ne_zero_hyp_6⟩ := artin_galois_le_lem_3656 hL P (core_arithmetic_eq_lem_7230 P hPc) x hx hP0 htop
  have hg : IsArtinGaloisLePred28 (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, h_eq_hyp_6070⟩, hlift⟩ := hG
    have ideal_mem_lem_130 : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (h_eq_hyp_6070 b))
    have core_arithmetic_le_of_exp_norm_lem : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (ideal_mem_lem_130 _)
    have hP : encode P ≤ encode c := artin_galois_le_of_abs_lem_6 hPc
    refine le_trans ?_ ((core_arithmetic_le_of_exp_norm_lem 97).trans (hlift _))
    change IsArtinGaloisLePred28 (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc IsArtinGaloisLePred28 (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (h_eq_hyp_6070 _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := h_eq_hyp_6070 _
  intro g
  exact ⟨J, matrix_eq_zero_lem_168.trans hg, A, hA, fun j => ⟨(h_coeff_ne_zero_hyp_6 j).1.trans hg, fun i => core_arithmetic_le_lem_5596 hg ((h_coeff_ne_zero_hyp_6 j).2.1 i),
    fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 hg ((h_coeff_ne_zero_hyp_6 j).2.2.1 i), witt_subspace_prop_of_mvpoly_poly_lem_190 hg (h_coeff_ne_zero_hyp_6 j).2.2.2⟩⟩

end Arithmetic2.V.SchemeSetting
