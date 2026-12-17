module

public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_956

open MvPolynomial Encodable aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956.IntermediateFieldValuationNs61

private lemma aux_lem_7012 (hL : mvpolyCoeffMultisetDef) {a n E : ℕ} {K : Type} [Field K] [CharZero K]
    (x' : ℕ → K) (y : Fin a → K) (hy : ∀ i : Fin a, x' i = y i) (C : AuxNs4737)
    (hC : C.aux_sym_16 a (a + n) = true) (aux_sym_446 : ∀ q ∈ C.listDef_88, AuxNs44.val x' q = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x' i) = ⊤) (hE : encode C ≤ E) :
    ∃ A : AuxNs4495 y n, A.s ≤ E ∧ (∀ i, ∃ t ∈ C.aux_sym_1281, A.x i = x' t) ∧
      (∀ i, aux_sym_388 E (A.ρ i)) ∧ aux_sym_388 (auxDef_2935 E) A.inv := by
  classical
  obtain ⟨U, V, R, aux_sym_995, T⟩ := C
  have h_step_45126 := hC
  simp only [AuxNs4737.aux_sym_16, AuxNs4737.aux_sym_1281, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.elem_eq_mem] at h_step_45126
  obtain ⟨⟨⟨⟨⟨⟨⟨hU, hR⟩, h_step_8071⟩, hT⟩, h_step_27057⟩, h_step_16104⟩, h_step_49746⟩, h_step_7668⟩ := h_step_45126
  have h_step_20974 : U.length = n := by omega
  have hnd : (U ++ V).Nodup := List.nodup_iff_count_eq_one.2 fun t ht => (h_step_27057 t ht).2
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
      have h1 := (h_step_27057 _ (hgen t')).1
      rw [← h] at h1
      simp only [e, Sum.elim_inl] at h1
      have := i.isLt
      omega
    · exfalso
      have h1 := (h_step_27057 _ (hgen t)).1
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
  have h_step_47391 : ∀ j, j < a ∨ j ∈ U ++ V → ∃ t, e t = j := by
    rintro j (hj | hj)
    · exact ⟨.inl ⟨j, hj⟩, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      rcases lt_or_ge k n with aux_sym_11025 | aux_sym_11025
      · exact ⟨.inr (.inl ⟨k, aux_sym_11025⟩), by simp [e, ind, List.getElem?_eq_getElem hk]⟩
      · have hk' : k - n < V.length := by
          simp only [List.length_append] at hk; omega
        exact ⟨.inr (.inr ⟨k - n, hk'⟩), by
          simp [e, ind, show n + (k - n) = k by omega, List.getElem?_eq_getElem hk]⟩
  have h_step_10939 : ∀ p : AuxNs44, p.listDef_72 a (U ++ V) = true → ∀ m ∈ p, ∀ i ∈ m.2, ∃ t, e t = i :=
    fun p hp m hm i hi => h_step_47391 i (aux_sym_6240.1 hp m hm i hi)
  let xC : Fin n ⊕ Fin V.length → K := fun t => x' (e (.inr t))
  have hz : Sum.elim y xC = fun t => x' (e t) := by
    funext t
    rcases t with i | t
    · simp [e, hy]
    · rfl
  have h_step_33882 : encode V ≤ E :=
    (le_of_computable_lem_4 (V, R, aux_sym_995, T)).trans ((le_of_computable_lem_2 (U, V, R, aux_sym_995, T)).trans hE)
  have hRE : encode R ≤ E := (le_of_computable_lem_4 (R, aux_sym_995, T)).trans ((le_of_computable_lem_2 (V, R, aux_sym_995, T)).trans
    ((le_of_computable_lem_2 (U, V, R, aux_sym_995, T)).trans hE))
  have h_step_36748 : encode aux_sym_995 ≤ E := (le_of_computable_lem_4 (aux_sym_995, T)).trans ((le_of_computable_lem_2 (R, aux_sym_995, T)).trans
    ((le_of_computable_lem_2 (V, R, aux_sym_995, T)).trans ((le_of_computable_lem_2 (U, V, R, aux_sym_995, T)).trans hE)))
  have h_step_26250 : ∀ r : Fin V.length, R.getD r [] ∈ R := fun r => by
    rw [List.getD_eq_getElem _ _ (by have := r.isLt; omega)]
    exact List.getElem_mem _
  have hM : ∀ c l : ℕ, ((aux_sym_995.getD c []).getD l []).listDef_72 a (U ++ V) = true ∧
      encode ((aux_sym_995.getD c []).getD l []) ≤ E := by
    intro c l
    rcases aux_sym_2946 aux_sym_995 [] c with hc | hc
    · rcases aux_sym_2946 (aux_sym_995.getD c []) [] l with hl | hl
      · exact ⟨h_step_49746 _ hc _ hl, (list_le_of_computable_lem hl).trans ((list_le_of_computable_lem hc).trans h_step_36748)⟩
      · rw [hl]; exact ⟨rfl, by simp⟩
    · rw [hc, List.getD_nil]; exact ⟨rfl, by simp⟩
  let ρ : Fin V.length → MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ := fun r =>
    AuxNs44.val (mvpolyDef_242 e) (R.getD r [])
  let aux_sym_3340 : Matrix (Fin V.length) (Fin V.length) (MvPolynomial (Fin a ⊕ Fin n ⊕ Fin V.length) ℤ) :=
    Matrix.of fun l c => AuxNs44.val (mvpolyDef_242 e) ((aux_sym_995.getD c []).getD l [])
  have aux_sym_2511 : ∀ (k : Fin a ⊕ Fin n ⊕ Fin V.length) (p : AuxNs44), p.listDef_72 a (U ++ V) = true →
      aeval (fun t => x' (e t)) (pderiv k (AuxNs44.val (mvpolyDef_242 e) p)) =
        AuxNs44.val x' (p.aux_decl_81 (e k)) := by
    intro k p hp
    rw [show (fun t => x' (e t)) = x' ∘ e from rfl, ← aeval_rename, ← pderiv_rename he,
      aux_eq_lem_3382 e p (h_step_10939 p hp), mvpoly_eq_lem_141 hL]
  have hVl : ∀ l : Fin V.length, (U ++ V).getD (n + l) 0 = V.getD l 0 := fun l => by
    simp [List.getD_eq_getElem?_getD, h_step_20974]
  have h_step_6228 : (Matrix.of fun r l : Fin V.length =>
        AuxNs44.val x' ((R.getD r []).aux_decl_81 ((U ++ V).getD (n + l) 0))) *
      (Matrix.of fun l c : Fin V.length => AuxNs44.val x' ((aux_sym_995.getD c []).getD l [])) = 1 := by
    ext r c
    have hr : (r : ℕ) < R.length := by have := r.isLt; omega
    have hc : (c : ℕ) < aux_sym_995.length := by have := c.isLt; omega
    have hm : (AuxNs44.aux_decl_262 (V.map fun l => R[r].aux_decl_81 l) aux_sym_995[c]).aux_sym_60
        (if (r : ℕ) = c then [(false, [])] else []) ∈ AuxNs4737.listDef_88 (U, V, R, aux_sym_995, T) := by
      simp only [AuxNs4737.listDef_88, List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨(R[r], r), mem_of_list_lem_24 hr, (aux_sym_995[c], c), mem_of_list_lem_24 hc, rfl⟩)
    have h := aux_sym_446 _ hm
    rw [aux_lem_432 hL, sub_eq_zero, finset_list_eq_lem_9 hL, List.length_map, ← Fin.sum_univ_eq_sum_range] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h' : AuxNs44.val x' (if (r : ℕ) = c then [(false, [])] else []) = if r = c then 1 else 0 := by
      by_cases hrc : r = c
      · subst hrc; simp [AuxNs44.val]
      · have h_step_7709 : (r : ℕ) ≠ c := fun h => hrc (Fin.ext h)
        simp [hrc, h_step_7709, aux_eq_zero_lem_1364]
    rw [← h', ← h]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hl : (l : ℕ) < V.length := l.isLt
    simp only [Matrix.of_apply]
    have hl' : (l : ℕ) < (V.map fun l => R[r].aux_decl_81 l).length := by simp
    simp only [hVl, List.getD_eq_getElem _ _ hl, List.getD_eq_getElem _ _ hr,
      List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hl', List.getElem_map]
    rfl
  refine ⟨(⟨V.length, xC, ρ, aux_sym_3340.det, ?_, ?_, ?_, ?_⟩ : AuxNs4495 y n),
    (length_le_encode V).trans h_step_33882, fun i => ⟨_, hgen i, rfl⟩,
    fun r => aux_lem_19621 e ((list_le_of_computable_lem (h_step_26250 r)).trans hRE), ?_⟩
  · intro t h0
    have := aux_eq_lem_7397 (U, V, R, aux_sym_995, T) aux_sym_446 (hgen t)
    simp only [xC] at h0
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  · intro r
    rw [hz]
    exact (aeval_eq_lem_83 e _ (h_step_10939 _ (h_step_16104 _ (h_step_26250 r))) x').trans
      (aux_sym_446 _ (by
        simp only [AuxNs4737.listDef_88, List.mem_append]
        exact Or.inl (Or.inl (Or.inr (h_step_26250 r)))))
  · rw [hz, map_mul, AlgHom.map_det, AlgHom.map_det]
    have h1 : (aeval fun t => x' (e t)).mapMatrix aux_sym_3340 =
        Matrix.of fun l c : Fin V.length => AuxNs44.val x' ((aux_sym_995.getD c []).getD l []) := by
      ext l c
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aux_sym_3340]
      exact aeval_eq_lem_83 e _ (h_step_10939 _ (hM c l).1) x'
    have h2 : (aeval fun t => x' (e t)).mapMatrix
        (Matrix.of fun i j : Fin V.length => pderiv (Sum.inr (Sum.inr j)) (ρ i)) =
        Matrix.of fun r l : Fin V.length =>
          AuxNs44.val x' ((R.getD r []).aux_decl_81 ((U ++ V).getD (n + l) 0)) := by
      ext r l
      simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, ρ]
      exact aux_sym_2511 _ _ (h_step_16104 _ (h_step_26250 r))
    rw [h1, h2, mul_comm, ← Matrix.det_mul, h_step_6228, Matrix.det_one]
  · rw [hz, eq_top_iff, ← htop]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨t, rfl⟩
    have ht : (t : ℕ) < T.length := by have := t.isLt; omega
    obtain ⟨⟨h1, h2⟩, h3⟩ := h_step_7668 _ (List.getElem_mem ht)
    have hm : [(false, [T[(t : ℕ)].2.1, (t : ℕ)]), (true, [T[(t : ℕ)].1]),
        (false, [T[(t : ℕ)].2.2])] ∈
        AuxNs4737.listDef_88 (U, V, R, aux_sym_995, T) := by
      simp only [AuxNs4737.listDef_88, List.mem_append, List.mem_map]
      exact Or.inr ⟨(T[(t : ℕ)], (t : ℕ)), mem_of_list_lem_24 ht, rfl⟩
    have h : x' T[(t : ℕ)].2.1 * x' t + (-x' T[(t : ℕ)].1 + x' T[(t : ℕ)].2.2) = 0 := by
      simpa [AuxNs44.val] using aux_sym_446 _ hm
    have hmem : ∀ j ∈ U ++ V, x' j ∈ IntermediateField.adjoin ℚ (Set.range fun t => x' (e t)) :=
      fun j hj => by
        obtain ⟨τ, hτ⟩ := h_step_47391 j (Or.inr hj)
        exact IntermediateField.subset_adjoin _ _ ⟨τ, congrArg x' hτ⟩
    have aux_sym_8036 : x' T[(t : ℕ)].2.1 ≠ 0 := fun h0 => by
      have := aux_eq_lem_7397 (U, V, R, aux_sym_995, T) aux_sym_446 h2
      rw [h0, zero_mul] at this
      exact zero_ne_one this
    have hxt : x' t = (x' T[(t : ℕ)].1 - x' T[(t : ℕ)].2.2) / x' T[(t : ℕ)].2.1 := by
      rw [eq_div_iff aux_sym_8036]
      linear_combination h
    change x' t ∈ _
    rw [hxt]
    exact div_mem (sub_mem (hmem _ h1) (hmem _ h3)) (hmem _ h2)
  · obtain ⟨hd, hl⟩ := aux_le_lem_4056 aux_sym_3340 (D := E) (B := E)
      (fun l c => (mvpoly_le_lem_13 e (hM c l).2).1)
      (fun l c => (mvpoly_le_lem_13 e (hM c l).2).2)
    obtain ⟨h1, h2⟩ := aux_le_lem_9755 ((length_le_encode V).trans h_step_33882)
    exact ⟨hd.trans h1, hl.trans h2⟩

private lemma aux_le_lem_10367 (hL : mvpolyCoeffMultisetDef) {a n : ℕ} (P : AuxNs5049) (hP : P.check a (a + n) = true)
    {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : AlgebraicIndependent ℚ fun i : Fin (a + n) => x i) (hW : AuxNs44.val x P.1 = 0)
    (htop : (gen fun i : Fin (a + n + 1) => x i) = ⊤) :
    ∃ J ≤ auxDef_2935 (encode P), ∃ A : Fin J → AuxNs4495 (fun i : Fin a => x i) n,
      auxDef_10 A ∧ ∀ j, (A j).s ≤ auxDef_2935 (encode P) ∧
        (∀ i, AuxNs6360 (auxDef_2935 (encode P)) (fun i : Fin (a + n + 1) => x i) ((A j).x i)) ∧
        (∀ i, aux_sym_388 (auxDef_2935 (encode P)) ((A j).ρ i)) ∧
        aux_sym_388 (auxDef_2935 (encode P)) (A j).inv := by
  classical
  have h_step_45126 := hP
  simp only [AuxNs5049.check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq,
    List.any_eq_true] at h_step_45126
  obtain ⟨⟨⟨⟨⟨⟨h_step_29740, hD⟩, h_step_34840⟩, hlen⟩, h_step_35719⟩, h_step_19236⟩, hQ⟩ := h_step_45126
  set N := a + n with hN
  set E := encode P with hE
  let x' : ℕ → K := fun j => if j ≤ N then x j else
    ((P.2.1[j - (N + 1)]?).map fun d => AuxNs44.val x d.2 / AuxNs44.val x d.1).getD 0
  have h_step_51814 : ∀ j ≤ N, x' j = x j := fun j hj => ite_eq_left hj
  have h_step_31870 : ∀ d ∈ P.2.1, AuxNs44.val x d.1 ≠ 0 := fun d hd =>
    aux_lem_253 hL hx (aux_lt_lem_447 (aux_iff_lem_1970.1 (hD d hd).1).1) (aux_iff_lem_1970.1 (hD d hd).1).2
  have h_step_54194 : ∀ p : AuxNs44, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) → AuxNs44.val x' p = AuxNs44.val x p :=
    fun p hp => aux_eq_lem_4963 fun m hm i hi => h_step_51814 i (by have := hp m hm i hi; omega)
  have aux_sym_8976 : ∀ p : AuxNs44, (∀ m ∈ p, ∀ i ∈ m.2, i < N) → ∀ m ∈ p, ∀ i ∈ m.2, i < N + 1 :=
    fun p hp m hm i hi => by have := hp m hm i hi; omega
  have heq : ∀ q ∈ P.equations N, AuxNs44.val x' q = 0 := by
    intro q hq
    simp only [AuxNs5049.equations, List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨⟨d, i⟩, hdi, rfl⟩
    · rw [h_step_54194 _ (aux_lt_lem_447 h_step_29740)]
      exact hW
    · have h1 := List.mem_zipIdx_iff_getElem?.1 hdi
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? h1
      have hxi : x' (N + 1 + i) = AuxNs44.val x d.2 / AuxNs44.val x d.1 := by
        simp only [x']
        rw [ite_eq_right (by omega), show N + 1 + i - (N + 1) = i by omega, h1]
        rfl
      have aux_sym_6589 : AuxNs44.val x' [(false, [N + 1 + i])] = x' (N + 1 + i) := by simp [AuxNs44.val]
      rw [aux_lem_432 hL, aux_lem_585 hL, aux_sym_6589, hxi, h_step_54194 _ (aux_lt_lem_447 (hD d hdm).2),
        h_step_54194 _ (aux_sym_8976 _ (aux_lt_lem_447 (aux_iff_lem_1970.1 (hD d hdm).1).1)), mul_div_assoc',
        mul_div_cancel_left₀ _ (h_step_31870 d hdm), sub_self]
  have aux_sym_446 : ∀ q ∈ P.listDef_88, AuxNs44.val x' q = 0 := by
    intro q hq
    obtain ⟨r, hr⟩ := mem_of_list_lem_29 h_step_19236 hq
    obtain ⟨hs, hz⟩ := hQ _ hr
    have h1 := aux_eq_zero_lem_863 hL x' hz
    rw [aux_lem_432 hL, aux_lem_585 hL, eq_zero_of_list_lem_5 hL x' _ _ heq, sub_zero] at h1
    have aux_sym_8036 : AuxNs44.val x' r.1 ≠ 0 := by
      rw [h_step_54194 _ (aux_sym_8976 _ (aux_lt_lem_447 (aux_iff_lem_1970.1 hs).1))]
      exact aux_lem_253 hL hx (aux_lt_lem_447 (aux_iff_lem_1970.1 hs).1) (aux_iff_lem_1970.1 hs).2
    exact (mul_eq_zero.1 h1).resolve_left aux_sym_8036
  have h_step_12994 : ∀ C ∈ P.2.2.1, ∀ q ∈ C.listDef_88, AuxNs44.val x' q = 0 := fun C hC q hq =>
    aux_sym_446 q (by
      simp only [AuxNs5049.listDef_88, List.mem_append, List.mem_flatMap]
      exact Or.inl ⟨C, hC, hq⟩)
  have h_step_32622 : (gen fun i : Fin (N + 1) => x' i) = ⊤ := by
    have h : (fun i : Fin (N + 1) => x' i) = fun i : Fin (N + 1) => x i :=
      funext fun i => h_step_51814 i (by have := i.isLt; omega)
    rw [h]
    exact htop
  have h_step_6710 : encode P.2.2.1 ≤ E :=
    (le_of_computable_lem_4 _).trans ((le_of_computable_lem_2 _).trans (le_of_computable_lem_2 P))
  have h_step_35049 : ∀ C ∈ P.2.2.1, encode C ≤ E := fun C hC => (list_le_of_computable_lem hC).trans h_step_6710
  have hgt : ∀ C ∈ P.2.2.1, ∀ t ∈ C.aux_sym_1281, N < t := fun C hC t ht => by
    have h := h_step_34840 C hC
    simp only [AuxNs4737.aux_sym_16, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    exact (h.1.1.1.2 t ht).1
  have hquot : ∀ t, N < t → AuxNs6360 E (fun i : Fin (N + 1) => x i) (x' t) := by
    intro t ht
    have hxt : x' t =
        ((P.2.1[t - (N + 1)]?).map fun d => AuxNs44.val x d.2 / AuxNs44.val x d.1).getD 0 :=
      ite_eq_right (by omega)
    rcases hd : P.2.1[t - (N + 1)]? with _ | d
    · rw [hxt, hd]
      exact ⟨0, 1, ⟨by simp, by simp⟩, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp⟩
    · rw [hxt, hd]
      have hdm : d ∈ P.2.1 := List.mem_of_getElem? hd
      have h_step_9963 : encode d ≤ E :=
        (list_le_of_computable_lem hdm).trans ((le_of_computable_lem_4 _).trans (le_of_computable_lem_2 P))
      have hr : ∀ p : AuxNs44, (∀ m ∈ p, ∀ i ∈ m.2, i < N + 1) →
          ∀ m ∈ p, ∀ i ∈ m.2, ∃ s : Fin (N + 1), (s : ℕ) = i :=
        fun p hp m hm i hi => ⟨⟨i, hp m hm i hi⟩, rfl⟩
      have h1 := aux_sym_8976 _ (aux_lt_lem_447 (aux_iff_lem_1970.1 (hD d hdm).1).1)
      have h2 := aux_lt_lem_447 (hD d hdm).2
      refine ⟨AuxNs44.val (mvpolyDef_242 Fin.val) d.2, AuxNs44.val (mvpolyDef_242 Fin.val) d.1,
        aux_lem_19621 _ ((le_of_computable_lem_2 d).trans h_step_9963),
        aux_lem_19621 _ ((le_of_computable_lem_4 d).trans h_step_9963), ?_, ?_⟩
      · rw [aeval_eq_lem_83 _ _ (hr _ h1) x]
        exact h_step_31870 d hdm
      · rw [aeval_eq_lem_83 _ _ (hr _ h1) x, aeval_eq_lem_83 _ _ (hr _ h2) x]
        simp only [Option.map_some, Option.getD_some]
        rw [mul_div_assoc', mul_div_cancel_left₀ _ (h_step_31870 d hdm)]
  have hch : ∀ j : Fin P.2.2.1.length, ∃ A : AuxNs4495 (fun i : Fin a => x i) n, A.s ≤ E ∧
      (∀ i, ∃ t ∈ (P.2.2.1[j]).aux_sym_1281, A.x i = x' t) ∧ (∀ i, aux_sym_388 E (A.ρ i)) ∧
      aux_sym_388 (auxDef_2935 E) A.inv := fun j =>
    aux_lem_7012 hL x' _ (fun i => h_step_51814 i (by have := i.isLt; omega)) _
      (h_step_34840 _ (List.getElem_mem _)) (h_step_12994 _ (List.getElem_mem _)) h_step_32622
      (h_step_35049 _ (List.getElem_mem _))
  choose A hAs hAx h_step_32906 h_step_11079 using hch
  refine ⟨P.2.2.1.length, (length_le_encode _).trans (h_step_6710.trans (aux_le_lem_249 E)), A, ?_,
    fun j => ⟨(hAs j).trans (aux_le_lem_249 E), fun i => ?_,
      fun i => aux_sym_6714 (aux_le_lem_249 E) (h_step_32906 j i), h_step_11079 j⟩⟩
  · intro O hO
    by_contra hno
    have h_step_37749 : ∀ j, ∃ i, (A j).x i ∉ O := fun j => by
      by_contra h
      exact hno ⟨j, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have h_step_21078 : ∀ l ∈ P.2.2.1.map (fun C => C.aux_sym_1281.map (· + 1)),
        ∃ t ∈ l, ∃ u, t = u + 1 ∧ x' u * x' (u + 1) = 1 ∧ x' u ∉ O := by
      intro l hl
      obtain ⟨C, hC, rfl⟩ := List.mem_map.1 hl
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
      obtain ⟨i, hi⟩ := h_step_37749 ⟨j, hj⟩
      obtain ⟨t, ht, hxt⟩ := hAx ⟨j, hj⟩ i
      exact ⟨t + 1, List.mem_map.2 ⟨t, ht, rfl⟩, t, rfl,
        aux_eq_lem_7397 _ (h_step_12994 _ (List.getElem_mem _)) ht, hxt ▸ hi⟩
    obtain ⟨ch, hch, h_step_12357⟩ := list_mem_lem_5 _ _ h_step_21078
    obtain ⟨aux_sym_3836, h_step_8070⟩ := mem_of_list_lem_29 hlen hch
    obtain ⟨⟨aux_sym_9897, hus⟩, h_step_16576⟩ := h_step_35719 _ h_step_8070
    have h_step_26157 : aux_sym_3836 ∈ P.2.2.2.1 := (List.of_mem_zip h_step_8070).1
    have aux_sym_1515 : AuxNs44.val x' aux_sym_3836.1 = AuxNs44.val x' aux_sym_3836.2 := by
      rw [← sub_eq_zero, ← aux_lem_432 hL]
      exact aux_sym_446 _ (by
        simp only [AuxNs5049.listDef_88, List.mem_append, List.mem_map]
        exact Or.inr ⟨aux_sym_3836, h_step_26157, rfl⟩)
    have h_step_41736 : ∀ i < a, x' i ∈ O := fun i hi => by
      rw [h_step_51814 i (by omega)]
      exact hO _ (IntermediateField.subset_adjoin _ _ ⟨⟨i, hi⟩, rfl⟩)
    have hlt : O.valuation (AuxNs44.val x' aux_sym_3836.2) < 1 := by
      refine valuation_list_le_lem O x' aux_sym_3836.2 fun m hm => ⟨fun i hi => ?_, ?_⟩
      · rcases aux_sym_6240.1 hus m hm i hi with h | h
        · exact (O.valuation_le_one_iff _).2 (h_step_41736 i h)
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_step_12357 i h
          exact (aux_lt_lem_1046 O hu1 hu2).le
      · obtain ⟨i, hi, hai⟩ := h_step_16576 m hm
        refine ⟨i, hi, ?_⟩
        rcases aux_sym_6240.1 hus m hm i hi with h | h
        · omega
        · obtain ⟨u, rfl, hu1, hu2⟩ := h_step_12357 i h
          exact aux_lt_lem_1046 O hu1 hu2
    have h_step_11800 : ∀ m ∈ aux_sym_3836.1, ∀ i ∈ m.2, i < a := aux_lt_lem_447 (aux_iff_lem_1970.1 aux_sym_9897).1
    have hS : AuxNs44.val x' aux_sym_3836.1 ∈ gen (fun i : Fin a => x i) := aux_mem_lem_1421 _ fun m hm i hi => by
      rw [h_step_51814 i (by have := h_step_11800 m hm i hi; omega)]
      exact IntermediateField.subset_adjoin _ _ ⟨⟨i, h_step_11800 m hm i hi⟩, rfl⟩
    have aux_sym_8036 : AuxNs44.val x' aux_sym_3836.1 ≠ 0 := by
      have hN' : ∀ m ∈ aux_sym_3836.1, ∀ i ∈ m.2, i < N := fun m hm i hi => by
        have := h_step_11800 m hm i hi; omega
      rw [h_step_54194 _ (aux_sym_8976 _ hN')]
      exact aux_lem_253 hL hx hN' (aux_iff_lem_1970.1 aux_sym_9897).2
    have hinv : O.valuation (AuxNs44.val x' aux_sym_3836.1)⁻¹ ≤ 1 :=
      (O.valuation_le_one_iff _).2 (hO _ (inv_mem hS))
    have h1 : O.valuation (AuxNs44.val x' aux_sym_3836.1 * (AuxNs44.val x' aux_sym_3836.1)⁻¹) < 1 := by
      rw [map_mul]
      calc O.valuation (AuxNs44.val x' aux_sym_3836.1) * O.valuation (AuxNs44.val x' aux_sym_3836.1)⁻¹
          ≤ O.valuation (AuxNs44.val x' aux_sym_3836.1) * 1 := mul_le_mul_right hinv _
        _ < 1 := by rw [mul_one, aux_sym_1515]; exact hlt
    rw [mul_inv_cancel₀ aux_sym_8036, map_one] at h1
    exact lt_irrefl _ h1
  · obtain ⟨t, ht, hxt⟩ := hAx j i
    rw [hxt]
    exact aux_lem_27346 (aux_le_lem_249 E) (hquot t (hgt _ (List.getElem_mem _) t ht))

theorem aux_lem_1822 : auxDef_10229 := by
  intro hL G G' hG a n w c hc K _ _ x hx hw htop
  simp only [listDef_16, Bool.and_eq_true, List.all_eq_true] at hc
  obtain ⟨aux_sym_8200, aux_sym_3246⟩ := hc
  have h0 := aux_eq_zero_lem_863 hL x aux_sym_8200
  rw [aux_lem_432 hL, hw, zero_sub, neg_eq_zero, prod_of_list_lem_7 hL] at h0
  obtain ⟨P, hPc, hP0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
  obtain ⟨J, aux_sym_5952, A, hA, h_step_7165⟩ := aux_le_lem_10367 hL P (aux_sym_3246 P hPc) x hx hP0 htop
  have hg : auxDef_2935 (encode P) ≤ G' (encode c) := by
    obtain ⟨⟨_, h_step_34892⟩, hlift⟩ := hG
    have aux_sym_6294 : ∀ b, b ≤ G b := fun b =>
      (show b ≤ b + 2 by omega).trans ((Nat.le_self_pow (by omega) _).trans (h_step_34892 b))
    have aux_sym_6565 : ∀ m, G^[2] (encode c) ≤ G^[m + 2] (encode c) := by
      intro m
      induction m with
      | zero => exact le_rfl
      | succ m ih =>
        have h5 := Function.iterate_succ_apply' G (m + 2) (encode c)
        rw [show m + 1 + 2 = (m + 2).succ by omega, h5]
        exact ih.trans (aux_sym_6294 _)
    have hP : encode P ≤ encode c := list_le_of_computable_lem hPc
    refine le_trans ?_ ((aux_sym_6565 97).trans (hlift _))
    change auxDef_2935 (encode P) ≤ G (G (encode c))
    have h4 : (encode P + 2) ^ (encode P + 2) ≤ (encode c + 2) ^ (encode c + 2) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc auxDef_2935 (encode P) ≤ ((encode c + 2) ^ (encode c + 2)) ^ 2 := Nat.pow_le_pow_left h4 2
      _ ≤ (G (encode c)) ^ 2 := Nat.pow_le_pow_left (h_step_34892 _) 2
      _ ≤ (G (encode c) + 2) ^ (G (encode c) + 2) :=
        (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ G (G (encode c)) := h_step_34892 _
  intro g
  exact ⟨J, aux_sym_5952.trans hg, A, hA, fun j => ⟨(h_step_7165 j).1.trans hg, fun i => aux_lem_27346 hg ((h_step_7165 j).2.1 i),
    fun i => aux_sym_6714 hg ((h_step_7165 j).2.2.1 i), aux_sym_6714 hg (h_step_7165 j).2.2.2⟩⟩

end aux_sym_5167.V.aux_sym_956
