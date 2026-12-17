import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq54

noncomputable section

namespace aux_sym_5167.AuxNs5782

open MvPolynomial V.aux_sym_956

namespace AuxNs483

theorem list_eq_lem_33 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : j < k) :
    (List.ofFn F).getD j d = F ⟨j, h⟩ := by
  simp [List.getD_eq_getElem?_getD, h]

theorem list_eq_lem_32 {α : Type} {k : ℕ} (F : Fin k → α) (d : α) {j : ℕ} (h : k ≤ j) :
    (List.ofFn F).getD j d = d := by
  simp [List.getD_eq_getElem?_getD, not_lt.mpr h]

variable {N : ℕ} {η : ℕ → ℂ} {T : List ℕ}

theorem list_eq_lem_12 : (fun l => (List.ofFn (aux_sym_10772 N η T)).getD l 0) = aux_sym_10779 N η T := by
  funext l
  rcases lt_or_ge l T.length with h | h
  · rw [list_eq_lem_33 _ _ h, aux_eq_lem_8867 N η T h]
  · rw [list_eq_lem_32 _ _ h, aux_sym_10779, eq_zero_of_list_lem_11 _ _ h]

theorem aeval_eq_lem_38 {σ : Type} (v : σ → aux_decl_864 N η) (P : MvPolynomial σ ℤ) :
    ((aeval v P : aux_decl_864 N η) : ℂ) = aeval (fun k => (v k : ℂ)) P :=
  aeval_of_mvpoly_lem_11 (aux_decl_864 N η).val.toRingHom v P

end AuxNs483

open AuxNs483 in
theorem aux_lem_22644 : AuxNs483 := by
  intro aux_sym_7773 h_step_35767 aux_sym_3307 N T Q η h_step_9666 hT hgen hQ h_step_41060
  have hB := of_list_lem_33 aux_sym_7773 hT hgen hQ
  obtain ⟨⟨δ, hδ⟩, h_step_52970⟩ := h_step_35767 (aux_decl_864 N η) T.length (aux_sym_10772 N η T) hB
  obtain ⟨M, m, x, f, hx0, hxb, hη, hind, h_step_26873⟩ := aux_sym_3307 (aux_decl_864 N η) T.length N δ
    (fun i : Fin N => intermediateFieldDef_3 N η i) (List.length_pos_iff.mpr h_step_9666) (intermediate_field_eq_lem_32 N η) h_step_41060
  have h_step_46061 : IsTranscendenceBasis ℚ fun i : Fin T.length => f i.succ / f 0 :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge
  have h_step_18873 := (h_step_35767 (aux_decl_864 N η) T.length _ h_step_46061).2
  obtain ⟨D, hD, hP⟩ := aux_lem_6477 aux_sym_7773 hT hQ x
  choose P hP using hP
  obtain ⟨Dc, h_step_3241⟩ := aux_lem_172 aux_sym_7773 D
  choose aux_sym_8100 hPc using fun j => aux_lem_172 aux_sym_7773 (P j)
  choose aux_sym_3322 h_step_7328 using fun j => h_step_52970 (x j)
  simp only [list_eq_lem_12] at h_step_7328
  choose aux_sym_491 h_step_44942 using fun l => h_step_18873 (aux_sym_10772 N η T l)
  have htop : IntermediateField.adjoin ℚ (Set.range x) = ⊤ := by
    rw [eq_top_iff, ← intermediate_field_eq_lem_32 N η, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rcases hη i with h | ⟨j, h⟩
    · rw [h]
      exact zero_mem _
    · rw [h]
      exact IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩
  choose A B hAB using fun i => aux_lem_4793 x (htop ▸ IntermediateField.mem_top (x := f i))
  choose aux_sym_8442 h_step_30459 using fun i => aux_lem_172 aux_sym_7773 (rename Fin.val (A i))
  choose aux_sym_7990 hBc using fun i => aux_lem_172 aux_sym_7773 (rename Fin.val (B i))
  choose e U hU using fun i b => aux_lem_21216 (fun j => x j / x b) _ (h_step_26873 i b)
  choose Uc hUc using fun i b I => aux_lem_172 aux_sym_7773 (rename Fin.val (U i b I))
  obtain ⟨c, hc⟩ : ∃ c : AuxNs5881, c = (Dc, List.ofFn aux_sym_8100, List.ofFn aux_sym_3322, m, List.ofFn (fun i => (aux_sym_8442 i, aux_sym_7990 i)),
      List.ofFn aux_sym_491, List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
        (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ)))) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  have hc1 : c.1 = Dc := by rw [hc]
  have aux_sym_514 : c.2.1 = List.ofFn aux_sym_8100 := by rw [hc]
  have hc3 : c.2.2.1 = List.ofFn aux_sym_3322 := by rw [hc]
  have h_step_8279 : c.2.2.2.1 = m := by rw [hc]
  have h_step_21260 : c.2.2.2.2.1 = List.ofFn (fun i => (aux_sym_8442 i, aux_sym_7990 i)) := by rw [hc]
  have h_step_46974 : c.2.2.2.2.2.1 = List.ofFn aux_sym_491 := by rw [hc]
  have h_step_39693 : c.2.2.2.2.2.2 = List.ofFn fun i => List.ofFn fun b => (e i b, Finset.univ.toList.map fun I =>
      (Uc i b I, List.ofFn fun k => List.ofFn fun a => (I k a : ℕ))) := by rw [hc]
  have h_step_46044 : (fun k => (aux_sym_10779 N η T k : ℂ)) = aux_sym_357 T η := funext (complex_eq_lem_624 N η T hT)
  have h_step_41106 : c.1.val (aux_sym_357 T η) = (aeval (aux_sym_10779 N η T) D : ℂ) := by
    rw [hc1, h_step_3241, aeval_eq_lem_38, h_step_46044]
  have h_step_30420 : aux_decl_83 (1 / c.1.val (aux_sym_357 T η)) (aux_sym_357 (List.range N) η) =
      fun k => ((aux_decl_83 (aeval (aux_sym_10779 N η T) D)⁻¹ (intermediateFieldDef_3 N η) k : aux_decl_864 N η) : ℂ) := by
    funext k
    cases k with
    | zero => simp [h_step_41106]
    | succ k => exact (congrFun (complex_list_eq_lem N η) k).symm
  have h_step_40667 : ∀ j : Fin (M + 1), c.aux_sym_271 N T η j = x j := by
    intro j
    rw [AuxNs5881.aux_sym_271, h_step_30420, aux_sym_514, list_eq_lem_33 _ _ j.2, hPc, ← aeval_eq_lem_38, hP]
  have h_step_21480 : ∀ j : Fin (M + 1),
      aux_decl_83 (c.aux_sym_271 N T η j) (aux_sym_357 T η) = fun k => ((aux_decl_83 (x j) (aux_sym_10779 N η T) k : aux_decl_864 N η) : ℂ) := by
    intro j
    funext k
    cases k with
    | zero => exact h_step_40667 j
    | succ k => exact (complex_eq_lem_624 N η T hT k).symm
  have h_step_44231 : ∀ (l : Fin T.length) (j : Fin (M + 1)), c.AuxNs336 N T η l j = (δ l (x j) : ℂ) := by
    intro l j
    have h0 : aeval (aux_decl_83 (x j) (aux_sym_10779 N η T)) ((aux_sym_3322 j).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 := by
      rw [← (aux_sym_7773 (aux_sym_3322 j) []).2.2.2.2.2.1]
      exact (h_step_7328 j).1
    have h1 : aeval (aux_decl_83 (x j) (aux_sym_10779 N η T)) (pderiv 0 ((aux_sym_3322 j).val (X : ℕ → MvPolynomial ℕ ℤ))) ≠ 0 := by
      rw [← mvpoly_eq_lem_141 aux_sym_7773]
      exact (h_step_7328 j).2
    have aux_sym_2511 := mvpoly_aeval_of_derivation_lem (δ l) (aux_sym_10779 N η T) T.length l l.2
      (fun k hk => by rw [aux_sym_10779, eq_zero_of_list_lem_11 _ _ hk])
      (fun k hk => by rw [aux_eq_lem_8867 N η T hk, hδ]; simp [Fin.ext_iff]) _ (x j) h0
    have aux_sym_1515 : δ l (x j) = -aeval (aux_decl_83 (x j) (aux_sym_10779 N η T)) (pderiv ((l : ℕ) + 1) ((aux_sym_3322 j).val (X : ℕ → MvPolynomial ℕ ℤ))) /
        aeval (aux_decl_83 (x j) (aux_sym_10779 N η T)) (pderiv 0 ((aux_sym_3322 j).val (X : ℕ → MvPolynomial ℕ ℤ))) := by
      field_simp
      linear_combination aux_sym_2511
    rw [AuxNs5881.AuxNs336, hc3, list_eq_lem_33 _ _ j.2, h_step_21480 j, ← aux_eq_lem_218, ← aux_eq_lem_218, mvpoly_eq_lem_141 aux_sym_7773,
      mvpoly_eq_lem_141 aux_sym_7773, aux_sym_1515]
    push_cast
    ring
  have h_step_19501 : ∀ (b : Fin (M + 1)) (I : Fin T.length → Fin (M + 1)),
      c.aux_sym_14 N T η b (List.ofFn fun a => (I a : ℕ)) = ((aux_sym_343 ⇑δ fun a => x (I a) / x b : aux_decl_864 N η) : ℂ) := by
    intro b I
    rw [AuxNs5881.aux_sym_14, aux_sym_343]
    refine Eq.trans ?_ (RingHom.map_det (aux_decl_864 N η).val.toRingHom _).symm
    congr 1
    ext a l
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    rw [list_eq_lem_33 _ _ a.2, h_step_44231 l (I a), h_step_44231 l b, h_step_40667 (I a), h_step_40667 b, Derivation.leibniz_div]
    have hb : (x b : ℂ) ≠ 0 := by exact_mod_cast hxb b
    simp only [smul_eq_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, IntermediateField.coe_val]
    push_cast
    field_simp
  have aux_sym_4336 : ∀ i : Fin (T.length + 1), c.aux_sym_198 N T η i = f i := by
    intro i
    rw [AuxNs5881.aux_sym_198, h_step_21260, list_eq_lem_33 _ _ i.2]
    dsimp only
    rw [h_step_30459, hBc, aeval_rename, aeval_rename,
      show c.aux_sym_271 N T η ∘ Fin.val = fun j : Fin (M + 1) => (x j : ℂ) from funext h_step_40667,
      ← aeval_eq_lem_38, ← aeval_eq_lem_38, hAB i]
    norm_cast
  unfold AuxNs5881.AuxNs91
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h_step_41106]
    exact_mod_cast hD
  · have := h_step_40667 0
    simp only [Fin.val_zero] at this
    rw [this, hx0]
    rfl
  · rw [aux_sym_514, hc3, List.length_ofFn, List.length_ofFn]
  · intro j hj
    rw [aux_sym_514, List.length_ofFn] at hj
    refine ⟨?_, ?_⟩
    · rw [h_step_40667 ⟨j, hj⟩]
      exact_mod_cast hxb ⟨j, hj⟩
    · unfold AuxNs1551
      rw [hc3, list_eq_lem_33 _ _ hj, h_step_21480 ⟨j, hj⟩, ← aux_eq_lem_218, ← aux_eq_lem_218]
      exact ⟨by exact_mod_cast (h_step_7328 _).1, by exact_mod_cast (h_step_7328 _).2⟩
  · intro i hi
    rcases hη ⟨i, hi⟩ with h | ⟨j, h⟩
    · left
      rw [← complex_eq_lem_564 N η hi, h]
      rfl
    · right
      refine ⟨j, by rw [aux_sym_514, List.length_ofFn]; exact j.2, ?_⟩
      rw [h_step_40667 j, ← complex_eq_lem_564 N η hi, h]
  · intro l hl
    unfold AuxNs1551
    have key : aux_decl_83 (aux_sym_357 T η l) (aux_sym_357 (List.range T.length) fun i => c.aux_sym_198 N T η (i + 1) / c.aux_sym_198 N T η 0) =
        fun k => ((aux_decl_83 (aux_sym_10772 N η T ⟨l, hl⟩) (fun k => (List.ofFn fun i : Fin T.length => f i.succ / f 0).getD k 0) k :
          aux_decl_864 N η) : ℂ) := by
      funext k
      cases k with
      | zero =>
        rw [aux_eq_lem_49, aux_eq_lem_49, ← aux_eq_lem_8867 N η T hl, complex_eq_lem_624 N η T hT]
      | succ k =>
        rw [aux_eq_lem_70, aux_eq_lem_70]
        rcases lt_or_ge k T.length with hk | hk
        · have h0 : c.aux_sym_198 N T η 0 = f 0 := aux_sym_4336 0
          rw [list_lem_14 _ _ hk, list_eq_lem_33 _ _ hk, aux_sym_4336 ⟨k + 1, by omega⟩, h0]
          push_cast
          rfl
        · rw [eq_zero_of_list_lem_11 _ _ (by simpa using hk), list_eq_lem_32 _ _ (by simpa using hk)]
          rfl
    rw [h_step_46974, list_eq_lem_33 _ _ hl, key, ← aux_eq_lem_218, ← aux_eq_lem_218]
    exact ⟨by exact_mod_cast (h_step_44942 _).1, by exact_mod_cast (h_step_44942 _).2⟩
  · intro i hi b hb
    rw [aux_sym_514, List.length_ofFn] at hb
    dsimp only
    rw [h_step_39693, list_eq_lem_33 _ _ hi, list_eq_lem_33 _ _ hb]
    dsimp only
    rw [h_step_8279, List.map_map, Finset.sum_map_toList, aux_sym_4336 ⟨i, hi⟩]
    have hU' := congrArg (fun z : aux_decl_864 N η => (z : ℂ)) (hU ⟨i, hi⟩ ⟨b, hb⟩)
    push_cast at hU'
    rw [hU']
    refine Finset.sum_congr rfl fun I _ => ?_
    have h_step_28292 : (fun j => c.aux_sym_271 N T η j / c.aux_sym_271 N T η b) ∘ Fin.val =
        fun j : Fin (M + 1) => ((x j / x ⟨b, hb⟩ : aux_decl_864 N η) : ℂ) := by
      funext j
      simp only [Function.comp_apply]
      rw [h_step_40667 j, h_step_40667 ⟨b, hb⟩]
      push_cast
      rfl
    simp only [Function.comp_apply]
    rw [hUc, aeval_rename, h_step_28292, ← aeval_eq_lem_38, list_prod_eq_lem_4]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [list_eq_lem_33 _ _ k.2, h_step_19501 ⟨b, hb⟩]

end aux_sym_5167.AuxNs5782
