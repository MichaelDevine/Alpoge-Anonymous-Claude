module
public import Proofs.MvPolynomial.MvpolyIdealPrime

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial AuxNs2550

namespace AuxNs6066

variable (aux_sym_493 : AuxNs6066)
include aux_sym_493

private lemma aux_eq_lem_7614 (n : ℕ) (p q : AuxNs2550) :
    (add p q).aux_sym_131 n = p.aux_sym_131 n + q.aux_sym_131 n := aux_sym_493.1 n p q

private lemma aux_eq_lem_2790 (n : ℕ) (p q : AuxNs2550) :
    (aux_sym_60 p q).aux_sym_131 n = p.aux_sym_131 n - q.aux_sym_131 n := aux_sym_493.2.1 n p q

private lemma aux_eq_lem_16608 (n : ℕ) (p q : AuxNs2550) :
    (mul p q).aux_sym_131 n = p.aux_sym_131 n * q.aux_sym_131 n := aux_sym_493.2.2.1 n p q

private lemma aux_eq_lem_7799 (n : ℕ) (p : AuxNs2550) (k : ℕ) :
    (pow p k).aux_sym_131 n = p.aux_sym_131 n ^ k := aux_sym_493.2.2.2.1 n p k

private lemma aux_eq_lem_2340 (n i : ℕ) (hi : i < n) : (aux_sym_353 i).aux_sym_131 n = X ⟨i, hi⟩ :=
  aux_sym_493.2.2.2.2.2.1 n i hi

private lemma mvpoly_eq_lem_208 (n i : ℕ) (hi : i < n) (p : AuxNs2550) :
    (AuxNs2550.aux_decl_121 i p).aux_sym_131 n = MvPolynomial.pderiv ⟨i, hi⟩ (p.aux_sym_131 n) :=
  aux_sym_493.2.2.2.2.2.2.1 n i hi p

private lemma aeval_sum_of_list_lem (n : ℕ) (lam : List ℤ) (p : AuxNs2550) (h : lam.length = n) :
    (listDef_36 n lam p).aux_sym_131 n =
      aeval (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X) (p.aux_sym_131 (n + 1)) :=
  aux_sym_493.2.2.2.2.2.2.2.1 n lam p h

private lemma aux_eq_lem_5143 (n : ℕ) (p : AuxNs2550) :
    (trunc n p).aux_sym_131 (n + 1) = rename Fin.castSucc (p.aux_sym_131 n) := aux_sym_493.2.2.2.2.2.2.2.2.1 n p

private lemma sum_eq_of_list_lem_10 (n : ℕ) (l : List (AuxNs2550 × AuxNs2550)) :
    (aux_decl_468 l).aux_sym_131 n = (l.map fun x => x.1.aux_sym_131 n * x.2.aux_sym_131 n).sum :=
  aux_sym_493.2.2.2.2.2.2.2.2.2.1 n l

private lemma aux_iff_lem_1732 (n : ℕ) (p q : AuxNs2550) : auxDef_6451 n p q = true ↔ p.aux_sym_131 n = q.aux_sym_131 n :=
  aux_sym_493.2.2.2.2.2.2.2.2.2.2.1 n p q

private lemma aux_eq_lem_12844 (n : ℕ) (ok : ℕ → Bool) (p : AuxNs2550) (h : listDef_14 n ok p = true)
    (v : Fin n) (aux_sym_6589 : v ∈ (p.aux_sym_131 n).vars) : ok v = true :=
  aux_sym_493.2.2.2.2.2.2.2.2.2.2.2.1 n ok p h v aux_sym_6589

private lemma aeval_eq_zero_of_list_lem_2 {K : Type} [CommRing K] {n : ℕ} (x : Fin n → K)
    (l : List (AuxNs2550 × AuxNs2550)) (h : ∀ p ∈ l, aeval x (p.2.aux_sym_131 n) = 0) :
    aeval x ((aux_decl_468 l).aux_sym_131 n) = 0 := by
  rw [aux_sym_493.sum_eq_of_list_lem_10, map_list_sum, List.map_map]
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  simp [h p hp]

private lemma aeval_sum_of_list_lem_2 {K : Type} [CommRing K] {n : ℕ} {lam : List ℤ}
    (aux_sym_6910 : lam.length = n) (x : Fin n → K) (p : AuxNs2550) :
    aeval x ((listDef_36 n lam p).aux_sym_131 n) =
      aeval (Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x) (p.aux_sym_131 (n + 1)) := by
  rw [aux_sym_493.aeval_sum_of_list_lem n lam p aux_sym_6910, ← AlgHom.comp_apply, comp_aeval]
  have hf : (fun i => aeval x (Fin.lastCases (∑ l : Fin n, C (lam.getD l 0) * X l) X i)) =
      Fin.lastCases (∑ l : Fin n, (lam.getD l 0 : K) * x l) x := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [map_sum]
    · simp
  rw [hf]

end AuxNs6066

namespace AuxNs2933

private structure ListStruct (n : ℕ) (s : AuxNs2933) (ρ aux_sym_5141 : List AuxNs2550) : Prop where
  fld_170 : s.aux_sym_2463.length = n
  fld_882 : s.others.Nodup
  fld_2220 : ∀ x ∈ s.others, x < n
  degree_pos : 0 < s.degree
  fld_2363 : s.aux_sym_7772.length = s.others.length
  fld_2819 : listDef_14 (n + 1) (s.aux_decl_1012 n) s.leading = true
  fld_2840 : listDef_14 (n + 1) (fun i => s.aux_decl_1012 n i || i == n) s.remainder = true
  remainder_lt : ∀ t ∈ s.remainder, t.1.getD n 0 < s.degree
  fld_1132 : listDef_14 (n + 1) (s.aux_decl_1012 n) s.denominator = true
  h_step_7025 :
    ∀ h ∈ s.aux_sym_7772, listDef_14 (n + 1) (fun i => s.aux_decl_1012 n i || i == n) h = true
  fld_2941 : listDef_14 (n + 1) (s.aux_decl_1012 n) s.discriminant = true
  aux_sym_1393 : auxDef_6451 (n + 1) (add (mul s.aux_sym_1393.1 (s.auxDef_5703 n))
    (mul s.aux_sym_1393.2 (AuxNs2550.aux_decl_121 n (s.auxDef_5703 n)))) s.discriminant = true
  fld_1279 : auxDef_6451 (n + 1) (mul s.leading s.aux_sym_394.1) s.delta = true
  aux_sym_880 : auxDef_6451 (n + 1) (mul s.denominator s.aux_sym_394.2.1) s.delta = true
  fld_120 : auxDef_6451 (n + 1) (mul s.discriminant s.aux_sym_394.2.2.1) s.delta = true
  aux_sym_2584 : auxDef_6451 (n + 1) (mul (mul (AuxNs2550.aux_decl_121 n (s.auxDef_5703 n))
    (pow s.denominator s.others.length)) s.aux_sym_394.2.2.2) s.delta = true
  fld_333 : s.membership.length = ρ.length
  membership : ∀ x ∈ (ρ.map (trunc n)).zip s.membership, x.2.length = (s.equations n).length ∧
    auxDef_6451 (n + 1) (mul s.delta x.1) (aux_decl_468 (x.2.zip (s.equations n))) = true
  fld_708 : s.cover.length = (s.equations n).length
  cover : ∀ x ∈ (s.equations n).zip s.cover, x.2.1.length = ρ.length ∧
    x.2.2.length = aux_sym_5141.length ∧
    auxDef_6451 n (mul (pow (listDef_36 n s.aux_sym_2463 s.delta) s.fld_619)
      (pow (listDef_36 n s.aux_sym_2463 x.1) s.fld_619))
      (add (aux_decl_468 (x.2.1.zip ρ)) (aux_decl_468 (x.2.2.zip aux_sym_5141))) = true

private lemma of_list_lem_10 {n : ℕ} {s : AuxNs2933} {ρ aux_sym_5141 : List AuxNs2550}
    (h : s.check n ρ aux_sym_5141 = true) : s.ListStruct n ρ aux_sym_5141 := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, aux_sym_10106⟩, h7⟩, h_step_21241⟩, h_step_256⟩, h_step_42554⟩, h_step_11541⟩, h12⟩,
    h13⟩, h_step_24143⟩, h_step_8262⟩, h_step_17156⟩, h_step_16774⟩, h_step_36220⟩, h_step_9170⟩, h_step_41701⟩ := h
  exact ⟨h1, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554, h_step_11541, h12, h13, h_step_24143, h_step_8262, h_step_17156, h_step_16774, h_step_36220, h_step_9170,
    fun x hx => ⟨(h_step_41701 x hx).1.1, (h_step_41701 x hx).1.2, (h_step_41701 x hx).2⟩⟩

variable (n : ℕ) (s : AuxNs2933)

private lemma aux_iff_lem_1865 (i : ℕ) : s.aux_decl_1012 n i = false ↔ i = n ∨ i ∈ s.others := by
  by_cases h : i = n <;> simp [aux_decl_1012, h]

private def finsetDef_87 : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => s.aux_decl_1012 n i = false

private lemma aux_sym_6315 (i : Fin (n + 1)) :
    i ∈ s.finsetDef_87 n ↔ (i : ℕ) = n ∨ (i : ℕ) ∈ s.others := by
  simp [finsetDef_87, aux_iff_lem_1865]

private lemma aux_mem_lem_2215 : Fin.last n ∈ s.finsetDef_87 n :=
  (aux_sym_6315 n s _).2 (Or.inl (Fin.val_last n))

private def auxDef_10718 (i : ℕ) : AuxNs2550 :=
  if i = n then s.auxDef_5703 n
  else aux_sym_60 (mul s.denominator (aux_sym_353 i)) (s.aux_sym_7772.getD (s.others.idxOf i) [])

variable {n s} {ρ aux_sym_5141 : List AuxNs2550}

private lemma aux_mem_lem_2446 (hc : s.ListStruct n ρ aux_sym_5141) {i : ℕ} (hi : i ∈ s.others) :
    s.aux_sym_7772.getD (s.others.idxOf i) [] ∈ s.aux_sym_7772 := by
  have hk : s.others.idxOf i < s.aux_sym_7772.length := by
    rw [hc.fld_2363]; exact List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact List.getElem_mem hk

variable (aux_sym_493 : AuxNs6066)
include aux_sym_493

private lemma aux_mem_lem_430 {p : AuxNs2550} (h : listDef_14 (n + 1) (s.aux_decl_1012 n) p = true) :
    ∀ v ∈ (p.aux_sym_131 (n + 1)).vars, v ∉ s.finsetDef_87 n := by
  intro v aux_sym_6589 hmem
  have := aux_sym_493.aux_eq_lem_12844 (n + 1) _ p h v aux_sym_6589
  simp only [finsetDef_87, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  rw [hmem] at this
  exact Bool.false_ne_true this

private lemma aux_sym_8361 {p : AuxNs2550}
    (h : listDef_14 (n + 1) (fun i => s.aux_decl_1012 n i || i == n) p = true) :
    ∀ v ∈ (p.aux_sym_131 (n + 1)).vars, v ∉ s.finsetDef_87 n ∨ v = Fin.last n := by
  intro v aux_sym_6589
  have := aux_sym_493.aux_eq_lem_12844 (n + 1) _ p h v aux_sym_6589
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h' | h'
  · left
    intro hmem
    simp only [finsetDef_87, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rw [hmem] at h'
    exact Bool.false_ne_true h'
  · exact Or.inr (Fin.ext h')

private lemma aux_lem_28102 :
    (s.auxDef_5703 n).aux_sym_131 (n + 1) =
      s.leading.aux_sym_131 (n + 1) * X (Fin.last n) ^ s.degree + s.remainder.aux_sym_131 (n + 1) := by
  rw [auxDef_5703, aux_sym_493.aux_eq_lem_7614, aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_7799,
    aux_sym_493.aux_eq_lem_2340 (n + 1) n (Nat.lt_succ_self n)]
  rfl

private lemma aux_sym_3446 (hc : s.ListStruct n ρ aux_sym_5141) :
    ∀ v ∈ ((s.auxDef_5703 n).aux_sym_131 (n + 1)).vars,
      v ∉ s.finsetDef_87 n ∨ v = Fin.last n := by
  intro v aux_sym_6589
  rw [aux_lem_28102 aux_sym_493] at aux_sym_6589
  rcases Finset.mem_union.1 (vars_add_subset _ _ aux_sym_6589) with h | h
  · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
    · exact Or.inl (aux_mem_lem_430 aux_sym_493 hc.fld_2819 v h)
    · right
      have := vars_pow _ _ h
      rw [vars_X] at this
      exact Finset.mem_singleton.1 this
  · exact aux_sym_8361 aux_sym_493 hc.fld_2840 v h

omit aux_sym_493 in
private lemma aux_lem_19098 :
    (s.auxDef_10718 n (Fin.last n : ℕ)).aux_sym_131 (n + 1) =
      (s.auxDef_5703 n).aux_sym_131 (n + 1) := by
  rw [auxDef_10718]
  simp only [Fin.val_last, ↓reduceIte]

private lemma aux_eq_lem_10745 (i : Fin (n + 1)) (hi : (i : ℕ) ≠ n) :
    (s.auxDef_10718 n i).aux_sym_131 (n + 1) = s.denominator.aux_sym_131 (n + 1) * X i -
      (s.aux_sym_7772.getD (s.others.idxOf (i : ℕ)) []).aux_sym_131 (n + 1) := by
  rw [auxDef_10718]
  simp only [hi, ↓reduceIte]
  rw [aux_sym_493.aux_eq_lem_2790, aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_2340 (n + 1) i i.isLt, Fin.eta]

private lemma aux_sym_9869 (hc : s.ListStruct n ρ aux_sym_5141) (i : Fin (n + 1))
    (hi : i ∈ s.finsetDef_87 n) :
    ∀ v ∈ ((s.auxDef_10718 n i).aux_sym_131 (n + 1)).vars,
      v ∉ s.finsetDef_87 n ∨ v = Fin.last n ∨ v = i := by
  intro v aux_sym_6589
  by_cases aux_sym_7472 : (i : ℕ) = n
  · rw [auxDef_10718] at aux_sym_6589
    simp only [aux_sym_7472, ↓reduceIte] at aux_sym_6589
    rcases aux_sym_3446 aux_sym_493 hc v aux_sym_6589 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hmem : (i : ℕ) ∈ s.others := ((aux_sym_6315 n s i).1 hi).resolve_left aux_sym_7472
    rw [aux_eq_lem_10745 aux_sym_493 i aux_sym_7472] at aux_sym_6589
    rcases Finset.mem_union.1 ((vars_sub_subset ..) aux_sym_6589) with h | h
    · rcases Finset.mem_union.1 (vars_mul _ _ h) with h | h
      · exact Or.inl (aux_mem_lem_430 aux_sym_493 hc.fld_1132 v h)
      · rw [vars_X] at h
        exact Or.inr (Or.inr (Finset.mem_singleton.1 h))
    · rcases aux_sym_8361 aux_sym_493
        (hc.h_step_7025 _ (aux_mem_lem_2446 hc hmem)) v h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

private lemma mvpoly_eq_lem_203 (hc : s.ListStruct n ρ aux_sym_5141) (i : Fin (n + 1))
    (hi : i ∈ s.finsetDef_87 n) (aux_sym_7472 : (i : ℕ) ≠ n) :
    pderiv i ((s.auxDef_10718 n i).aux_sym_131 (n + 1)) = s.denominator.aux_sym_131 (n + 1) := by
  have hmem : (i : ℕ) ∈ s.others := ((aux_sym_6315 n s i).1 hi).resolve_left aux_sym_7472
  have aux_sym_8036 : i ≠ Fin.last n := fun h => aux_sym_7472 (by rw [h, Fin.val_last])
  rw [aux_eq_lem_10745 aux_sym_493 i aux_sym_7472, map_sub, Derivation.leibniz, pderiv_X,
    pderiv_eq_zero_of_notMem_vars (fun h => aux_mem_lem_430 aux_sym_493 hc.fld_1132
      i h hi),
    pderiv_eq_zero_of_notMem_vars (fun h => (aux_sym_8361 aux_sym_493
      (hc.h_step_7025 _ (aux_mem_lem_2446 hc hmem)) i h).elim (· hi) aux_sym_8036)]
  simp

omit aux_sym_493 in
private lemma card_le_lem_120 :
    (s.finsetDef_87 n).card ≤ s.others.length + 1 := by
  calc (s.finsetDef_87 n).card ≤ (n :: s.others).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
          (Fin.val_injective.injOn)
        rcases (aux_sym_6315 n s i).1 hi with h | h <;> simp [h]
    _ ≤ (n :: s.others).length := List.toFinset_card_le _
    _ = s.others.length + 1 := rfl

private lemma det_lem_2 (hc : s.ListStruct n ρ aux_sym_5141) :
    (Matrix.of fun i j : s.finsetDef_87 n =>
      pderiv (j : Fin (n + 1)) ((s.auxDef_10718 n (i : Fin (n + 1))).aux_sym_131 (n + 1))).det ∣
      s.delta.aux_sym_131 (n + 1) := by
  rw [Matrix.det_of_isUpperTriangular]
  · let a : s.finsetDef_87 n := ⟨Fin.last n, aux_mem_lem_2215 n s⟩
    rw [Fintype.prod_eq_mul_prod_compl a]
    have hdiag : ∀ i ∈ ({a}ᶜ : Finset (s.finsetDef_87 n)),
        Matrix.of (fun i j : s.finsetDef_87 n =>
          pderiv (j : Fin (n + 1)) ((s.auxDef_10718 n (i : Fin (n + 1))).aux_sym_131 (n + 1))) i i =
          s.denominator.aux_sym_131 (n + 1) := by
      intro i hi
      have hia : i ≠ a := by simpa using hi
      have aux_sym_7472 : ((i : Fin (n + 1)) : ℕ) ≠ n := fun h => hia (Subtype.ext (Fin.ext h))
      exact mvpoly_eq_lem_203 aux_sym_493 hc i i.2 aux_sym_7472
    rw [Finset.prod_congr rfl hdiag, Finset.prod_const, Finset.card_compl, Finset.card_singleton,
      Fintype.card_coe]
    have aux_sym_2099 := (aux_sym_493.aux_iff_lem_1732 _ _ _).1 hc.aux_sym_2584
    rw [aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_7799,
      aux_sym_493.mvpoly_eq_lem_208 (n + 1) n (Nat.lt_succ_self n)] at aux_sym_2099
    have hG : Matrix.of (fun i j : s.finsetDef_87 n =>
        pderiv (j : Fin (n + 1)) ((s.auxDef_10718 n (i : Fin (n + 1))).aux_sym_131 (n + 1))) a a =
        pderiv (Fin.last n) ((s.auxDef_5703 n).aux_sym_131 (n + 1)) := by
      simp only [Matrix.of_apply, a]
      rw [aux_lem_19098]
    rw [hG]
    refine dvd_trans (mul_dvd_mul_left _ (pow_dvd_pow _ ?_)) (Dvd.intro _ aux_sym_2099)
    have := card_le_lem_120 (n := n) (s := s)
    omega
  · intro i j hji
    simp only [Matrix.of_apply]
    apply pderiv_eq_zero_of_notMem_vars
    intro hj
    have h_step_39409 : (j : Fin (n + 1)) < i := hji
    rcases aux_sym_9869 aux_sym_493 hc i i.2 j hj with h | h | h
    · exact h j.2
    · exact absurd (h ▸ h_step_39409.trans_le (Fin.le_last _)) (lt_irrefl _)
    · exact absurd (h ▸ h_step_39409) (lt_irrefl _)

private def aux_decl_393 (hc : s.ListStruct n ρ aux_sym_5141) : AuxNs426 (Fin (n + 1)) where
  dependent := s.finsetDef_87 n
  eqn i := (s.auxDef_10718 n (i : Fin (n + 1))).aux_sym_131 (n + 1)
  Δ := s.delta.aux_sym_131 (n + 1)
  matrix_fld_6 := det_lem_2 aux_sym_493 hc

private lemma aux_lem_30769 {p q : AuxNs2550} (h : auxDef_6451 (n + 1) (mul p q) s.delta = true) :
    p.aux_sym_131 (n + 1) ∣ s.delta.aux_sym_131 (n + 1) := by
  rw [aux_sym_493.aux_iff_lem_1732, aux_sym_493.aux_eq_lem_16608] at h
  exact Dvd.intro _ h

private lemma aux_eq_lem_6977 (hc : s.ListStruct n ρ aux_sym_5141) :
    (aux_decl_393 aux_sym_493 hc).Δ = s.delta.aux_sym_131 (n + 1) := rfl

private lemma aux_eq_lem_15791 (hc : s.ListStruct n ρ aux_sym_5141)
    (i : (aux_decl_393 aux_sym_493 hc).dependent) :
    (aux_decl_393 aux_sym_493 hc).eqn i = (s.auxDef_10718 n (i : Fin (n + 1))).aux_sym_131 (n + 1) := rfl

private def mvpolyDef_214 (hc : s.ListStruct n ρ aux_sym_5141) :
    (aux_decl_393 aux_sym_493 hc).MvpolyStruct2 where
  aux_sym_8097 := Fin.last n
  aux_sym_714 := aux_mem_lem_2215 n s
  degree := s.degree
  degree_pos := hc.degree_pos
  leading := s.leading.aux_sym_131 (n + 1)
  remainder := s.remainder.aux_sym_131 (n + 1)
  fld_342 := by
    change (s.auxDef_10718 n (Fin.last n : ℕ)).aux_sym_131 (n + 1) = _
    rw [aux_lem_19098, aux_lem_28102 aux_sym_493]
  fld_2325 := aux_sym_493.2.2.2.2.2.2.2.2.2.2.2.2.2 (n + 1) (Fin.last n) s.degree s.remainder
    hc.degree_pos
    (by simpa using hc.remainder_lt)
  aux_sym_3335 := by
    change ∀ v ∈ ((s.auxDef_10718 n (Fin.last n : ℕ)).aux_sym_131 (n + 1)).vars, _
    rw [aux_lem_19098]
    exact aux_sym_3446 aux_sym_493 hc
  fld_100 := aux_mem_lem_430 aux_sym_493 hc.fld_2819
  denominator := s.denominator.aux_sym_131 (n + 1)
  fld_414 := aux_mem_lem_430 aux_sym_493 hc.fld_1132
  aux_sym_4433 x := (s.aux_sym_7772.getD (s.others.idxOf (x : ℕ)) []).aux_sym_131 (n + 1)
  aux_sym_7639 x hx aux_sym_8036 := aux_sym_8361 aux_sym_493 (hc.h_step_7025 _
    (aux_mem_lem_2446 hc (((aux_sym_6315 n s x).1 hx).resolve_left
      fun h => aux_sym_8036 (Fin.ext (by rw [h, Fin.val_last])))))
  fld_1640 x hx := aux_eq_lem_10745 aux_sym_493 x.1
    fun h => hx (Fin.ext (by rw [h, Fin.val_last]))
  discriminant := s.discriminant.aux_sym_131 (n + 1)
  fld_214 := aux_mem_lem_430 aux_sym_493 hc.fld_2941
  aux_sym_5131 := s.aux_sym_1393.1.aux_sym_131 (n + 1)
  aux_sym_6079 := s.aux_sym_1393.2.aux_sym_131 (n + 1)
  aux_sym_1393 := by
    have h := (aux_sym_493.aux_iff_lem_1732 _ _ _).1 hc.aux_sym_1393
    rw [aux_sym_493.aux_eq_lem_7614, aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_16608,
      aux_sym_493.mvpoly_eq_lem_208 (n + 1) n (Nat.lt_succ_self n)] at h
    change _ * (s.auxDef_10718 n (Fin.last n : ℕ)).aux_sym_131 (n + 1) +
      _ * pderiv (Fin.last n) ((s.auxDef_10718 n (Fin.last n : ℕ)).aux_sym_131 (n + 1)) = _
    rw [aux_lem_19098]
    exact h
  fld_1688 := aux_lem_30769 aux_sym_493 hc.fld_1279
  fld_2572 := aux_lem_30769 aux_sym_493 hc.aux_sym_880
  fld_1295 := aux_lem_30769 aux_sym_493 hc.fld_120

omit aux_sym_493 in
private lemma aux_mem_lem_1162 (hc : s.ListStruct n ρ aux_sym_5141) (i : Fin (n + 1))
    (hi : i ∈ s.finsetDef_87 n) : s.auxDef_10718 n i ∈ s.equations n := by
  by_cases aux_sym_7472 : (i : ℕ) = n
  · rw [auxDef_10718]
    simp only [aux_sym_7472, ↓reduceIte]
    exact List.mem_cons.2 (Or.inl rfl)
  · have hmem : (i : ℕ) ∈ s.others := ((aux_sym_6315 n s i).1 hi).resolve_left aux_sym_7472
    have hk : s.others.idxOf (i : ℕ) < s.others.length := List.idxOf_lt_length_of_mem hmem
    have hk' : s.others.idxOf (i : ℕ) < s.aux_sym_7772.length := hc.fld_2363 ▸ hk
    have hz : s.others.idxOf (i : ℕ) < (s.others.zip s.aux_sym_7772).length := by
      rw [List.length_zip]; omega
    rw [auxDef_10718]
    simp only [aux_sym_7472, ↓reduceIte]
    refine List.mem_cons.2 (Or.inr (List.mem_map.2 ⟨_, List.getElem_mem hz, ?_⟩))
    rw [List.getElem_zip]
    simp only [List.getElem_idxOf hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]

omit aux_sym_493 in
private lemma aux_eq_lem_8311 (hc : s.ListStruct n ρ aux_sym_5141) {e : AuxNs2550}
    (he : e ∈ s.equations n) : ∃ i ∈ s.finsetDef_87 n, s.auxDef_10718 n i = e := by
  rcases List.mem_cons.1 he with rfl | he
  · refine ⟨Fin.last n, aux_mem_lem_2215 n s, ?_⟩
    rw [auxDef_10718]
    simp only [Fin.val_last, ↓reduceIte]
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hp
    have aux_sym_6640 : k < s.others.length := by rw [List.length_zip] at hk; omega
    have aux_sym_969 : k < s.aux_sym_7772.length := by rw [List.length_zip] at hk; omega
    have hlt : s.others[k] < n := hc.fld_2220 _ (List.getElem_mem aux_sym_6640)
    refine ⟨⟨s.others[k], by omega⟩,
      (aux_sym_6315 n s _).2 (Or.inr (List.getElem_mem aux_sym_6640)), ?_⟩
    rw [auxDef_10718]
    simp only [Nat.ne_of_lt hlt, ↓reduceIte, List.getElem_zip,
      hc.fld_882.idxOf_getElem k aux_sym_6640]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem aux_sym_969, Option.getD_some]

private lemma ideal_mem_lem_33 (hc : s.ListStruct n ρ aux_sym_5141) (j : Fin ρ.length) :
    (aux_decl_393 aux_sym_493 hc).Δ * rename Fin.castSucc ((ρ.get j).aux_sym_131 n) ∈
      Ideal.span (Set.range (aux_decl_393 aux_sym_493 hc).eqn) := by
  have hj : (j : ℕ) < ((ρ.map (trunc n)).zip s.membership).length := by
    simp [hc.fld_333]
  obtain ⟨-, h⟩ := hc.membership _ (List.getElem_mem hj)
  rw [aux_sym_493.aux_iff_lem_1732] at h
  simp only [List.getElem_zip, List.getElem_map, aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_5143,
    aux_sym_493.sum_eq_of_list_lem_10] at h
  change s.delta.aux_sym_131 (n + 1) * _ ∈ _
  rw [List.get_eq_getElem, h]
  refine list_sum_mem fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  obtain ⟨i, hi, h_step_15621⟩ := aux_eq_lem_8311 hc (List.of_mem_zip (a := x.1) (b := x.2) hx).2
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨i, hi⟩, ?_⟩)
  change (s.auxDef_10718 n i).aux_sym_131 (n + 1) = _
  rw [h_step_15621]

private lemma aux_lem_11985 (hc : s.ListStruct n ρ aux_sym_5141) {b : ℕ} (hb : s.size n ≤ b) :
    (aux_decl_393 aux_sym_493 hc).AuxNs597 b := by
  have hp : ∀ p ∈ s.delta :: s.equations n,
      (p.aux_sym_131 (n + 1)).totalDegree ≤ b ∧ ∀ a, |(p.aux_sym_131 (n + 1)).coeff a| ≤ b := by
    intro p hp
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := AuxNs2550.size (n + 1)) hp)
    have h2 : ((s.delta :: s.equations n).map (AuxNs2550.size (n + 1))).sum ≤ b := by
      unfold AuxNs2933.size at hb; omega
    obtain ⟨hd, h_step_36023⟩ := aux_sym_493.2.2.2.2.2.2.2.2.2.2.2.2.1 (n + 1) p
    refine ⟨by omega, fun a => (h_step_36023 a).trans ?_⟩
    exact_mod_cast h1.trans h2
  refine ⟨?_, fun i => hp _ (List.mem_cons_of_mem _ (aux_mem_lem_1162 hc i i.2)),
    hp _ (List.mem_cons.2 (Or.inl rfl))⟩
  rw [Fintype.card_fin]
  unfold AuxNs2933.size at hb
  omega

omit aux_sym_493 in
private lemma aux_le_lem_2840 {b : ℕ} (hb : s.size n ≤ b) (l : ℕ) :
    |s.aux_sym_2463.getD l 0| ≤ b := by
  have h : (s.aux_sym_2463.getD l 0).natAbs ≤ (s.aux_sym_2463.map Int.natAbs).sum := by
    by_cases hl : l < s.aux_sym_2463.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]
      exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hl))
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      simp
  unfold AuxNs2933.size at hb
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (show (s.aux_sym_2463.getD l 0).natAbs ≤ b by omega)

end AuxNs2933

theorem aux_lem_26376 : auxDef_6294 := by
  classical
  intro aux_sym_493 n ρ c h_step_28877
  simp only [listDef_71, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h_step_28877
  obtain ⟨⟨⟨⟨hN, -⟩, -⟩, aux_sym_8526⟩, aux_sym_3246⟩ := h_step_28877
  have hc : ∀ t : Fin c.1.length,
      (c.1.get t).ListStruct n ρ ((c.1.map (AuxNs2933.auxDef_7038 n)).take t) := by
    intro t
    have h := aux_sym_3246 t t.isLt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem t.isLt, Option.getD_some] at h
    exact AuxNs2933.of_list_lem_10 h
  have hsize : ∀ t : Fin c.1.length, (c.1.get t).size n ≤ auxDef_9285 n c := by
    intro t
    have := List.le_sum_of_mem (List.mem_map_of_mem (f := AuxNs2933.size n) (List.get_mem c.1 t))
    unfold auxDef_9285
    omega
  refine ⟨fun t => AuxNs2933.aux_decl_393 aux_sym_493 (hc t),
    fun t l => (c.1.get t).aux_sym_2463.getD l 0, fun t => ⟨⟨AuxNs2933.mvpolyDef_214 aux_sym_493 (hc t)⟩,
      AuxNs2933.aux_lem_11985 aux_sym_493 (hc t) (hsize t),
      fun l => AuxNs2933.aux_le_lem_2840 (hsize t) l⟩,
    fun t j => AuxNs2933.ideal_mem_lem_33 aux_sym_493 (hc t) j, ?_⟩
  intro K _ _ x hx
  have hρ : ∀ r ∈ ρ, aeval x (r.aux_sym_131 n) = 0 := by
    intro r hr
    obtain ⟨j, rfl⟩ := List.get_of_mem hr
    exact hx j
  have hex : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].auxDef_7038 n).aux_sym_131 n) ≠ 0 := by
    by_contra hno
    push Not at hno
    have h := congrArg (aeval x) ((aux_sym_493.aux_iff_lem_1732 _ _ _).1 aux_sym_8526)
    rw [aux_sym_493.aux_eq_lem_7614, map_add,
      aux_sym_493.aeval_eq_zero_of_list_lem_2 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
      aux_sym_493.aeval_eq_zero_of_list_lem_2 x _ ?_, aux_sym_493.2.2.2.2.1, aeval_C, add_zero] at h
    · have h' := h.symm
      rw [eq_intCast, Int.cast_eq_zero] at h'
      exact hN h'
    · intro p hp
      obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.1 (List.of_mem_zip (a := p.1) hp).2
      rw [← hkp, List.getElem_map]
      exact hno k (by simpa using hk)
  obtain ⟨t, ht, aux_sym_8036, aux_sym_2099⟩ : ∃ t, ∃ ht : t < c.1.length,
      aeval x ((c.1[t].auxDef_7038 n).aux_sym_131 n) ≠ 0 ∧
        ∀ k < t, ∀ hk : k < c.1.length, aeval x ((c.1[k].auxDef_7038 n).aux_sym_131 n) = 0 := by
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun k hk hk' => ?_⟩
    by_contra h
    exact Nat.find_min hex hk ⟨hk', h⟩
  have hct := hc ⟨t, ht⟩
  have hne' : aeval x ((listDef_36 n (c.1.get ⟨t, ht⟩).aux_sym_2463
      (c.1.get ⟨t, ht⟩).delta).aux_sym_131 n) ≠ 0 := by
    rw [List.get_eq_getElem]
    exact aux_sym_8036
  have aux_sym_6910 := hct.fld_170
  have h_step_54242 : ∀ e ∈ (c.1.map (AuxNs2933.auxDef_7038 n)).take t,
      aeval x (e.aux_sym_131 n) = 0 := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
    rw [List.getElem_take, List.getElem_map]
    simp only [List.length_take, List.length_map] at hk
    exact aux_sym_2099 k (by omega) (by omega)
  refine ⟨⟨t, ht⟩, ?_, ?_⟩
  · beta_reduce
    have heq : ∀ e ∈ (c.1.get ⟨t, ht⟩).equations n,
        aeval (Fin.lastCases
          (∑ l : Fin n, ((c.1.get ⟨t, ht⟩).aux_sym_2463.getD (l : ℕ) 0 : K) * x l) x)
          (e.aux_sym_131 (n + 1)) = 0 := by
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 he
      have hz : k < (((c.1.get ⟨t, ht⟩).equations n).zip (c.1.get ⟨t, ht⟩).cover).length := by
        rw [List.length_zip, hct.fld_708]; omega
      obtain ⟨-, -, h⟩ := hct.cover _ (List.getElem_mem hz)
      have h' := congrArg (aeval x) ((aux_sym_493.aux_iff_lem_1732 _ _ _).1 h)
      rw [aux_sym_493.aux_eq_lem_16608, aux_sym_493.aux_eq_lem_7799, aux_sym_493.aux_eq_lem_7799, aux_sym_493.aux_eq_lem_7614, map_mul, map_pow,
        map_pow, map_add,
        aux_sym_493.aeval_eq_zero_of_list_lem_2 x _ (fun p hp => hρ _ (List.of_mem_zip (a := p.1) hp).2),
        aux_sym_493.aeval_eq_zero_of_list_lem_2 x _ (fun p hp => h_step_54242 _ (List.of_mem_zip (a := p.1) hp).2),
        add_zero, ← mul_pow] at h'
      rcases mul_eq_zero.1 (eq_zero_of_pow_eq_zero h') with h'' | h''
      · exact absurd h'' hne'
      · rw [aux_sym_493.aeval_sum_of_list_lem_2 aux_sym_6910, List.getElem_zip] at h''
        exact h''
    intro i
    rw [AuxNs2933.aux_eq_lem_15791]
    exact heq _ (AuxNs2933.aux_mem_lem_1162 hct i i.2)
  · beta_reduce
    rw [AuxNs2933.aux_eq_lem_6977, ← aux_sym_493.aeval_sum_of_list_lem_2 aux_sym_6910]
    exact hne'

end aux_sym_5167.aux_sym_6953
