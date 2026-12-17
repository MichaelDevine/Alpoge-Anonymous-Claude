import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation8
import Proofs.MvPolynomial.MvpolyFinsetCoeffEq6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.E

open MvPolynomial aux_sym_8266.G

namespace AuxNs6361

variable {n : ℕ}

theorem aux_lem_13722 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (aux_sym_4519 j c i).IsHomogeneous 1 := by
  unfold aux_sym_4519
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem aux_lem_3058 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (auxDef_696 j c i).IsHomogeneous 1 := by
  unfold auxDef_696
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem aux_eq_lem_2334 (i : Fin n) : aux_sym_1060 (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, AuxNs4928.aux_eq_lem_10134]; rfl

theorem mvpoly_finsupp_eq_lem_6 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem aux_le_lem_6558 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    aux_sym_1060 (aux_sym_4519 j c i) ≤ b + 1 := by
  unfold aux_sym_4519
  split_ifs
  · calc aux_sym_1060 (X i + C (c i : ℤ) * X j)
        ≤ aux_sym_1060 (X i : MvPolynomial (Fin n) ℤ) + aux_sym_1060 (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          AuxNs4928.aux_le_lem_10031 _ _
      _ ≤ b + 1 := by
          rw [aux_eq_lem_2334, mvpoly_finsupp_eq_lem_6, AuxNs4928.aux_eq_lem_10134, Int.natAbs_natCast]
          have := hc i; omega
  · rw [aux_eq_lem_2334]; omega

theorem aux_le_lem_8416 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    aux_sym_1060 (auxDef_696 j c i) ≤ b + 1 := by
  unfold auxDef_696
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc aux_sym_1060 (X i + C (-(c i : ℤ)) * X j)
        ≤ aux_sym_1060 (X i : MvPolynomial (Fin n) ℤ) +
            aux_sym_1060 (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := AuxNs4928.aux_le_lem_10031 _ _
      _ ≤ b + 1 := by
          rw [aux_eq_lem_2334, mvpoly_finsupp_eq_lem_6, AuxNs4928.aux_eq_lem_10134, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [aux_eq_lem_2334]; omega

theorem eq_of_mvpoly_lem_42 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (aux_sym_4519 j c) (bind₁ (auxDef_696 j c) H) = H := by
  have h : (fun i => bind₁ (aux_sym_4519 j c) (auxDef_696 j c i)) = X := by
    funext i
    unfold auxDef_696
    split_ifs with hi
    · simp [aux_sym_4519, hi]
    · simp [aux_sym_4519, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem eq_of_mvpoly_lem_92 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) H) = H := by
  have h : (fun i => bind₁ (auxDef_696 j c) (aux_sym_4519 j c i)) = X := by
    funext i
    unfold aux_sym_4519
    split_ifs with hi
    · simp [auxDef_696, hi]
    · simp [auxDef_696, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem mvpoly_eq_lem_77 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (aux_sym_4519 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (aux_lem_28126 _ _ H _).2 (fun i => (aux_lem_13722 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (auxDef_696 j c) (bind₁ (aux_sym_4519 j c) H)).totalDegree := by
          rw [eq_of_mvpoly_lem_92]
      _ ≤ _ := (aux_lem_28126 _ _ _ _).2 (fun i => (aux_lem_3058 j c i).totalDegree_le)

theorem mvpoly_eq_lem_130 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (auxDef_696 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (aux_lem_28126 _ _ H _).2 (fun i => (aux_lem_3058 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (aux_sym_4519 j c) (bind₁ (auxDef_696 j c) H)).totalDegree := by
          rw [eq_of_mvpoly_lem_42]
      _ ≤ _ := (aux_lem_28126 _ _ _ _).2 (fun i => (aux_lem_13722 j c i).totalDegree_le)

theorem eq_of_mvpoly_lem_135 (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
    (F : MvPolynomial (Fin n) ℤ) :
    homogeneousComponent D (bind₁ f F) = bind₁ f (homogeneousComponent D F) := by
  conv_lhs => rw [← sum_homogeneousComponent F]
  rw [map_sum, map_sum]
  have hk : ∀ k, homogeneousComponent D (bind₁ f (homogeneousComponent k F)) =
      if D = k then bind₁ f (homogeneousComponent k F) else 0 := by
    intro k
    apply homogeneousComponent_of_mem
    have := (homogeneousComponent_isHomogeneous k F).aeval f hf
    rw [one_mul, aeval_eq_bind₁] at this
    exact (mem_homogeneousSubmodule _ _).mpr this
  simp_rw [hk]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [homogeneousComponent_eq_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at h
    omega

theorem coeff_finsupp_eq_of_mvpoly_lem_30 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have aux_sym_8921 : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra aux_sym_8036
        simp only [not_exists, not_and, not_not] at aux_sym_8036
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), aux_sym_8036 i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact aux_sym_8921
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_finsupp_eq_of_mvpoly_lem_13 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_30 j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem eval_eq_of_mvpoly_lem_32 (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_eval_lem_6 (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (aux_sym_4519 j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (aux_sym_4519 j c i)) (homogeneousComponent D F) := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_13, eq_of_mvpoly_lem_135 _ (aux_lem_13722 j c), eval_eq_of_mvpoly_lem_32]

theorem eval_eq_lem_114 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (aux_sym_4519 j c i)) = Pi.single j' 1 := by
  funext i
  unfold aux_sym_4519
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem aux_sym_5819 (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (aux_sym_4519 j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold aux_sym_4519 at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem of_mvpoly_lem_310 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : mvpolyCoeffFinsuppDef_12 j' H) : mvpolyCoeffFinsuppDef_12 j' (bind₁ (aux_sym_4519 j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (aux_sym_4519 j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases aux_sym_5819 j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [mvpoly_eq_lem_77, coeff_eval_lem_6, eval_eq_lem_114 j j' hj c, ← coeff_finsupp_eq_of_mvpoly_lem_13]
    exact hL.2

theorem mvpoly_eq_lem_136 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (aux_sym_4519 j c) H) = bind₁ (aux_sym_4519 j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (aux_sym_4519 j c k) = bind₁ (aux_sym_4519 j c) (pderiv j' (X k)) := by
      unfold aux_sym_4519
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end AuxNs6361

open AuxNs6361 in
theorem aux_lem_17788 : mvpolyDef_115 := by
  intro n j c b hc H
  exact ⟨mvpoly_eq_lem_77 j c H, mvpoly_eq_lem_130 j c H,
    (aux_lem_28126 _ _ H (aux_sym_4519 j c)).1 (b + 1) (by omega) (aux_le_lem_6558 j c b hc),
    (aux_lem_28126 _ _ H (auxDef_696 j c)).1 (b + 1) (by omega) (aux_le_lem_8416 j c b hc),
    eq_of_mvpoly_lem_42 j c H, eq_of_mvpoly_lem_92 j c H,
    fun j' hj => ⟨of_mvpoly_lem_310 j j' hj c H, mvpoly_eq_lem_136 j j' hj c H⟩⟩


namespace AuxNs6361

variable {n : ℕ}

noncomputable def aux_decl_409 (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def aux_sym_5312 {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def mvpolyFinsetSumDef_14 {L : Type} [Field L] (j : Fin n) (aux_sym_7933 : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C aux_sym_7933 + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem finset_eval_lt_lem {L : Type} [Field L] (j : Fin n) (aux_sym_7933 : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (mvpolyFinsetSumDef_14 j aux_sym_7933 l1) = aux_sym_7933 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [mvpolyFinsetSumDef_14, map_sum]

theorem aux_ne_zero_lem_82 {L : Type} [Field L] (j : Fin n) (aux_sym_7933 : L) (l1 : Fin n → L)
    (hl : aux_sym_7933 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : mvpolyFinsetSumDef_14 j aux_sym_7933 l1 ≠ 0 := by
  have key : ∃ x, eval x (mvpolyFinsetSumDef_14 j aux_sym_7933 l1) ≠ 0 := by
    by_cases h0 : aux_sym_7933 = 0
    · rcases hl with h_step_51736 | ⟨i, hi, hli⟩
      · exact absurd h0 h_step_51736
      · refine ⟨Pi.single i 1, ?_⟩
        rw [finset_eval_lt_lem, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [finset_eval_lt_lem]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem mvpoly_le_lem_108 {L : Type} [Field L] (j : Fin n) (aux_sym_7933 : L) (l1 : Fin n → L) :
    (mvpolyFinsetSumDef_14 j aux_sym_7933 l1).totalDegree ≤ 1 := by
  unfold mvpolyFinsetSumDef_14
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem aux_le_lem_4379 {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem eval_eq_lem_100 {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem eval_of_mvpoly_lem_20 {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ aux_sym_277 j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
    eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
      eval y (map (Int.castRingHom L) (homogeneousComponent D G)) := by
  show eval₂ (RingHom.id L) x _ = eval₂ (RingHom.id L) y _
  apply eval₂_congr
  intro i d hi hd
  apply hxy
  have hd' : G.coeff d ≠ 0 := by
    rw [coeff_map, coeff_homogeneousComponent] at hd
    split_ifs at hd
    · intro h0; apply hd; rw [h0, map_zero]
    · exact absurd (map_zero _) hd
  have aux_sym_6589 : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG aux_sym_6589
  simpa [aux_sym_277] using this

theorem eval_eq_of_mvpoly_lem_2 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have aux_sym_8921 : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem aux_ne_zero_lem_1078 (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, aux_sym_8921⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have h_step_12493 : d.degree = G.totalDegree := by
    unfold totalDegree; rw [aux_sym_8921]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos h_step_12493]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem mvpoly_le_lem_301 (j : Fin n) (i : Fin n) : (aux_decl_409 j i).totalDegree ≤ 1 := by
  unfold aux_decl_409
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem aux_sym_9752 {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (aux_decl_409 j) P)) = eval (aux_sym_5312 j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (aux_decl_409 j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [aux_decl_409, aux_sym_5312]
  split_ifs <;> simp

theorem mvpoly_finset_ne_zero_lem_2 (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (h_step_41509 : G ≠ 0) (hG : G.vars ⊆ aux_sym_277 j)
    (L : Type) [Field L] [CharZero L] (aux_sym_7933 : L) (l1 : Fin n → L)
    (hl : aux_sym_7933 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      aux_sym_7933 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      mvpolyCoeffFinsuppDef_12 j (bind₁ (aux_sym_4519 j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have h_step_13147 : homogeneousComponent D G ≠ 0 := by rw [hD]; exact aux_ne_zero_lem_1078 G h_step_41509
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h_step_17208 : map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have aux_sym_3246 : ∀ x : Fin n → L,
        eval (aux_sym_5312 j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← aux_sym_9752, hQ, map_zero]
    have h_step_40864 : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have aux_sym_9897 : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [aux_sym_9897]
          exact eval_eq_of_mvpoly_lem_2 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, eval_of_mvpoly_lem_20 j G hG D _ (aux_sym_5312 j ((x       j)⁻¹ • x)), aux_sym_3246, mul_zero, mul_zero]
        intro i hi
        simp only [aux_sym_5312]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have h_step_52494 : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp h_step_40864).resolve_left (X_ne_zero j)
    apply h_step_13147
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [h_step_52494, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) * mvpolyFinsetSumDef_14 j aux_sym_7933 l1 ≠ 0 :=
    mul_ne_zero h_step_17208 (aux_ne_zero_lem_82 j aux_sym_7933 l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) *
      mvpolyFinsetSumDef_14 j aux_sym_7933 l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (mvpoly_le_lem_108 j aux_sym_7933 l1))
    refine (aux_le_lem_4379 _).trans ?_
    refine ((aux_lem_28126 _ _ _ _).2 (mvpoly_le_lem_301 j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, h_step_38171⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [h_step_38171, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have aux_sym_2965 := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) *
        mvpolyFinsetSumDef_14 j aux_sym_7933 l1) ≠ 0 := by
    by_contra aux_sym_8036
    simp only [not_exists, not_and, not_not] at aux_sym_8036
    rw [Finset.filter_true_of_mem aux_sym_8036, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at aux_sym_2965
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) *
        mvpolyFinsetSumDef_14 j aux_sym_7933 l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have h_step_10306 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at aux_sym_2965 h_step_10306 ⊢
      rw [div_self h_step_10306] at aux_sym_2965
      exact aux_sym_2965
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (aux_decl_409 j) (homogeneousComponent D G)) *
        mvpolyFinsetSumDef_14 j aux_sym_7933 l1).totalDegree := by exact_mod_cast h1
    omega
  have aux_sym_3593 : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [h_step_38171, Finset.mem_image] at this
    obtain ⟨a, ha, aux_sym_8343⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, aux_sym_8343⟩
  choose c0 hc0 hcf using aux_sym_3593
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨h_step_34161, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [finset_eval_lt_lem] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (aux_sym_4519 j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [aux_sym_277, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases aux_sym_5819 j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [mvpoly_eq_lem_77, ← hD, coeff_eval_lem_6]
      intro hz
      apply h_step_34161
      rw [aux_sym_9752]
      have aux_sym_6589 : aux_sym_5312 j f = fun i => (((fun i => eval (Pi.single j 1)
          (aux_sym_4519 j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [aux_sym_5312, aux_sym_4519]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [aux_sym_6589, ← eval_eq_lem_100, hz, map_zero]

end AuxNs6361

open AuxNs6361 in
theorem aux_lem_26742 : mvpolyDef_53 := by
  intro n j G h_step_41509 hG L _ _ aux_sym_7933 l1 hl
  exact mvpoly_finset_ne_zero_lem_2 j G h_step_41509 hG L aux_sym_7933 l1 hl

end aux_sym_8266.E
