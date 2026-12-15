import Mathlib
import Proofs.PolynomialRings.EPolynomialRingsLe
import Proofs.PolynomialRings.GCoeffSumMem

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.E

open MvPolynomial AbelianHeightsNs446.G

namespace PolynomialRingsNs2138

variable {n : ℕ}

theorem matrix_linear_eq_lem_5782 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) : (wittSubspaceDef_454 j c i).IsHomogeneous 1 := by
  unfold wittSubspaceDef_454
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).add (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem matrix_linear_prop_lem_222 (j : Fin n) (c : Fin n → ℕ) (i : Fin n) :
    (IsMvpolyPolyLtPred6 j c i).IsHomogeneous 1 := by
  unfold IsMvpolyPolyLtPred6
  split_ifs
  · exact (isHomogeneous_X (R := ℤ) i).sub (isHomogeneous_C_mul_X _ _)
  · exact isHomogeneous_X (R := ℤ) i

theorem mvpoly_poly_eq_lem_330 (i : Fin n) : mvpolyPolySuppDef_6 (X i : MvPolynomial (Fin n) ℤ) = 1 := by
  rw [X, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116]; rfl

theorem mvpoly_poly_eq_lem_1532 (a : ℤ) (i : Fin n) :
    (C a * X i : MvPolynomial (Fin n) ℤ) = monomial (Finsupp.single i 1) a := by
  rw [X, C_mul_monomial, mul_one]

theorem matrix_linear_le_lem_1530 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvpolyPolySuppDef_6 (wittSubspaceDef_454 j c i) ≤ b + 1 := by
  unfold wittSubspaceDef_454
  split_ifs
  · calc mvpolyPolySuppDef_6 (X i + C (c i : ℤ) * X j)
        ≤ mvpolyPolySuppDef_6 (X i : MvPolynomial (Fin n) ℤ) + mvpolyPolySuppDef_6 (C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) :=
          ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _
      _ ≤ b + 1 := by
          rw [mvpoly_poly_eq_lem_330, mvpoly_poly_eq_lem_1532, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvpoly_poly_eq_lem_330]; omega

theorem matrix_linear_le_lem_1958 (j : Fin n) (c : Fin n → ℕ) (b : ℕ) (hc : ∀ i, c i ≤ b) (i : Fin n) :
    mvpolyPolySuppDef_6 (IsMvpolyPolyLtPred6 j c i) ≤ b + 1 := by
  unfold IsMvpolyPolyLtPred6
  split_ifs
  · have e : (X i - C (c i : ℤ) * X j : MvPolynomial (Fin n) ℤ) = X i + C (-(c i : ℤ)) * X j := by
      rw [C_neg, neg_mul, sub_eq_add_neg]
    rw [e]
    calc mvpolyPolySuppDef_6 (X i + C (-(c i : ℤ)) * X j)
        ≤ mvpolyPolySuppDef_6 (X i : MvPolynomial (Fin n) ℤ) +
            mvpolyPolySuppDef_6 (C (-(c i : ℤ)) * X j : MvPolynomial (Fin n) ℤ) := ArtinGaloisCoreNs6.polynomial_rings_le_of_mvpoly_poly_lem_184 _ _
      _ ≤ b + 1 := by
          rw [mvpoly_poly_eq_lem_330, mvpoly_poly_eq_lem_1532, ArtinGaloisCoreNs6.mvpoly_poly_supp_le_lem_116, Int.natAbs_neg, Int.natAbs_natCast]
          have := hc i; omega
  · rw [mvpoly_poly_eq_lem_330]; omega

theorem matrix_linear_eq_of_mvpoly_poly_lem_76 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (wittSubspaceDef_454 j c) (bind₁ (IsMvpolyPolyLtPred6 j c) H) = H := by
  have h : (fun i => bind₁ (wittSubspaceDef_454 j c) (IsMvpolyPolyLtPred6 j c i)) = X := by
    funext i
    unfold IsMvpolyPolyLtPred6
    split_ifs with hi
    · simp [wittSubspaceDef_454, hi]
    · simp [wittSubspaceDef_454, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem matrix_linear_eq_of_mvpoly_poly_lem_192 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    bind₁ (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) H) = H := by
  have h : (fun i => bind₁ (IsMvpolyPolyLtPred6 j c) (wittSubspaceDef_454 j c i)) = X := by
    funext i
    unfold wittSubspaceDef_454
    split_ifs with hi
    · simp [IsMvpolyPolyLtPred6, hi]
    · simp [IsMvpolyPolyLtPred6, hi]
  rw [bind₁_bind₁, h, bind₁_X_left, AlgHom.id_apply]

theorem tot_deg_eq_of_mvpoly_poly_lem_18 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (wittSubspaceDef_454 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (supp_coeff_sum_mem_lem_48 _ _ H _).2 (fun i => (matrix_linear_eq_lem_5782 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (IsMvpolyPolyLtPred6 j c) (bind₁ (wittSubspaceDef_454 j c) H)).totalDegree := by
          rw [matrix_linear_eq_of_mvpoly_poly_lem_192]
      _ ≤ _ := (supp_coeff_sum_mem_lem_48 _ _ _ _).2 (fun i => (matrix_linear_prop_lem_222 j c i).totalDegree_le)

theorem tot_deg_eq_of_mvpoly_poly_lem_26 (j : Fin n) (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    (bind₁ (IsMvpolyPolyLtPred6 j c) H).totalDegree = H.totalDegree := by
  apply le_antisymm
  · exact (supp_coeff_sum_mem_lem_48 _ _ H _).2 (fun i => (matrix_linear_prop_lem_222 j c i).totalDegree_le)
  · calc H.totalDegree = (bind₁ (wittSubspaceDef_454 j c) (bind₁ (IsMvpolyPolyLtPred6 j c) H)).totalDegree := by
          rw [matrix_linear_eq_of_mvpoly_poly_lem_76]
      _ ≤ _ := (supp_coeff_sum_mem_lem_48 _ _ _ _).2 (fun i => (matrix_linear_eq_lem_5782 j c i).totalDegree_le)

theorem matrix_linear_eq_of_mvpoly_poly_lem_254 (f : Fin n → MvPolynomial (Fin n) ℤ) (hf : ∀ i, (f i).IsHomogeneous 1) (D : ℕ)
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

theorem coeff_eq_of_mvpoly_poly_lem_274 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (hF : F.IsHomogeneous D) :
    eval (Pi.single j 1) F = F.coeff (Finsupp.single j D) := by
  rw [eval_eq']
  have key : ∀ d ∈ F.support, F.coeff d * ∏ i, (Pi.single j (1 : ℤ) : Fin n → ℤ) i ^ d i =
      if d = Finsupp.single j D then F.coeff d else 0 := by
    intro d hd
    have IsPolyCoeffNatDegLePred6 : ∑ i ∈ d.support, d i = D := (hF.degree_eq_sum_deg_support hd).symm
    split_ifs with h
    · rw [Finset.prod_eq_one, mul_one]
      intro i _
      by_cases hij : i = j
      · rw [hij]; simp
      · simp [Pi.single_apply, hij, h, Finsupp.single_apply, Ne.symm hij]
    · obtain ⟨i, hij, hi⟩ : ∃ i, i ≠ j ∧ d i ≠ 0 := by
        by_contra coeff_ne_zero_of_val_lem
        simp only [not_exists, not_and, not_not] at coeff_ne_zero_of_val_lem
        apply h
        have hd' : d = Finsupp.single j (d j) := by
          ext i
          by_cases hij : i = j
          · rw [hij]; simp
          · rw [Finsupp.single_apply, if_neg (Ne.symm hij), coeff_ne_zero_of_val_lem i hij]
        have h2 : (Finsupp.single j (d j)).degree = D := by
          rw [← hd']; exact IsPolyCoeffNatDegLePred6
        rw [Finsupp.degree_single] at h2
        rw [hd', h2]
      rw [Finset.prod_eq_zero (Finset.mem_univ i), mul_zero]
      simp [Pi.single_apply, hij, hi]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    exact h.symm

theorem coeff_eq_of_mvpoly_poly_lem_178 (j : Fin n) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) :
    F.coeff (Finsupp.single j D) = eval (Pi.single j 1) (homogeneousComponent D F) := by
  rw [coeff_eq_of_mvpoly_poly_lem_274 j D _ (homogeneousComponent_isHomogeneous D F), coeff_homogeneousComponent,
    if_pos (Finsupp.degree_single _ _)]

theorem matrix_linear_eq_of_mvpoly_poly_lem_302 (x : Fin n → ℤ) (f : Fin n → MvPolynomial (Fin n) ℤ) (p : MvPolynomial (Fin n) ℤ) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p :=
  eval₂Hom_bind₁ _ _ _ _

theorem coeff_eq_of_mvpoly_poly_lem_382 (j : Fin n) (c : Fin n → ℕ) (D : ℕ) (F : MvPolynomial (Fin n) ℤ) (j' : Fin n) :
    (bind₁ (wittSubspaceDef_454 j c) F).coeff (Finsupp.single j' D) =
      eval (fun i => eval (Pi.single j' 1) (wittSubspaceDef_454 j c i)) (homogeneousComponent D F) := by
  rw [coeff_eq_of_mvpoly_poly_lem_178, matrix_linear_eq_of_mvpoly_poly_lem_254 _ (matrix_linear_eq_lem_5782 j c), matrix_linear_eq_of_mvpoly_poly_lem_302]

theorem matrix_linear_eq_lem_11668 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) :
    (fun i => eval (Pi.single j' 1) (wittSubspaceDef_454 j c i)) = Pi.single j' 1 := by
  funext i
  unfold wittSubspaceDef_454
  split_ifs with hi
  · simp [Pi.single_apply, (hi.trans hj).ne, hj.ne]
  · simp

theorem matrix_linear_eq_lem_7310 (j : Fin n) (c : Fin n → ℕ) (i k : Fin n) (hk : k ∈ (wittSubspaceDef_454 j c i).vars) :
    k = i ∨ k = j := by
  classical
  unfold wittSubspaceDef_454 at hk
  split_ifs at hk
  · rcases Finset.mem_union.mp (vars_add_subset _ _ hk) with h | h
    · left; simpa [vars_X] using h
    · right
      have := vars_mul _ _ h
      rw [vars_C, Finset.empty_union, vars_X] at this
      simpa using this
  · left; simpa [vars_X] using hk

theorem matrix_linear_prop_of_mvpoly_poly_lem_394 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ)
    (hL : IsMvpolyPolyCoeffNeZeroPred6 j' H) : IsMvpolyPolyCoeffNeZeroPred6 j' (bind₁ (wittSubspaceDef_454 j c) H) := by
  classical
  refine ⟨?_, ?_⟩
  · intro k hk
    have := vars_bind₁ (wittSubspaceDef_454 j c) H hk
    rw [Finset.mem_biUnion] at this
    obtain ⟨i, hi, hk'⟩ := this
    have hi' := hL.1 hi
    simp only [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
    rcases matrix_linear_eq_lem_7310 j c i k hk' with rfl | rfl
    · exact hi'
    · exact hj.le
  · rw [tot_deg_eq_of_mvpoly_poly_lem_18, coeff_eq_of_mvpoly_poly_lem_382, matrix_linear_eq_lem_11668 j j' hj c, ← coeff_eq_of_mvpoly_poly_lem_178]
    exact hL.2

theorem deriv_eq_of_mvpoly_poly_lem_118 (j j' : Fin n) (hj : j < j') (c : Fin n → ℕ) (H : MvPolynomial (Fin n) ℤ) :
    pderiv j' (bind₁ (wittSubspaceDef_454 j c) H) = bind₁ (wittSubspaceDef_454 j c) (pderiv j' H) := by
  classical
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k ih =>
    have hk : pderiv j' (wittSubspaceDef_454 j c k) = bind₁ (wittSubspaceDef_454 j c) (pderiv j' (X k)) := by
      unfold wittSubspaceDef_454
      by_cases hkj : k = j'
      · subst hkj
        have : ¬ k < j := not_lt.mpr hj.le
        simp [pderiv_X, this]
      · split_ifs with hk
        · simp [pderiv_X, Pi.single_apply, hkj, hj.ne]
        · simp [pderiv_X, Pi.single_apply, hkj]
    simp only [map_mul, pderiv_mul, ih, bind₁_X_right, map_add, hk]

end PolynomialRingsNs2138

open PolynomialRingsNs2138 in
theorem polynomial_rings_eq_lem_3948 : IsMvpolyPolyTotDegLePred10 := by
  intro n j c b hc H
  exact ⟨tot_deg_eq_of_mvpoly_poly_lem_18 j c H, tot_deg_eq_of_mvpoly_poly_lem_26 j c H,
    (supp_coeff_sum_mem_lem_48 _ _ H (wittSubspaceDef_454 j c)).1 (b + 1) (by omega) (matrix_linear_le_lem_1530 j c b hc),
    (supp_coeff_sum_mem_lem_48 _ _ H (IsMvpolyPolyLtPred6 j c)).1 (b + 1) (by omega) (matrix_linear_le_lem_1958 j c b hc),
    matrix_linear_eq_of_mvpoly_poly_lem_76 j c H, matrix_linear_eq_of_mvpoly_poly_lem_192 j c H,
    fun j' hj => ⟨matrix_linear_prop_of_mvpoly_poly_lem_394 j j' hj c H, deriv_eq_of_mvpoly_poly_lem_118 j j' hj c H⟩⟩


namespace PolynomialRingsNs2138

variable {n : ℕ}

noncomputable def IsMvpolyPolyLtPred (j : Fin n) : Fin n → MvPolynomial (Fin n) ℤ :=
  fun i => if i < j then X i else if i = j then 1 else 0

def IsMvpolyPolyLtPred22 {L : Type} [Zero L] [One L] (j : Fin n) (x : Fin n → L) : Fin n → L :=
  fun i => if i < j then x i else if i = j then 1 else 0

noncomputable def mvpolyPolyDef_1220 {L : Type} [Field L] (j : Fin n) (convexMeasureDef_642 : L) (l1 : Fin n → L) :
    MvPolynomial (Fin n) L :=
  C convexMeasureDef_642 + ∑ i ∈ Finset.univ.filter (fun i => i < j), C (l1 i) * X i

theorem sum_lt_lem_176 {L : Type} [Field L] (j : Fin n) (convexMeasureDef_642 : L) (l1 : Fin n → L) (x : Fin n → L) :
    eval x (mvpolyPolyDef_1220 j convexMeasureDef_642 l1) = convexMeasureDef_642 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * x i := by
  simp [mvpolyPolyDef_1220, map_sum]

theorem matrix_linear_ne_zero_lem_70 {L : Type} [Field L] (j : Fin n) (convexMeasureDef_642 : L) (l1 : Fin n → L)
    (hl : convexMeasureDef_642 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) : mvpolyPolyDef_1220 j convexMeasureDef_642 l1 ≠ 0 := by
  have key : ∃ x, eval x (mvpolyPolyDef_1220 j convexMeasureDef_642 l1) ≠ 0 := by
    by_cases h0 : convexMeasureDef_642 = 0
    · rcases hl with h_deriv_hyp_28 | ⟨i, hi, hli⟩
      · exact absurd h0 h_deriv_hyp_28
      · refine ⟨Pi.single i 1, ?_⟩
        rw [sum_lt_lem_176, h0, zero_add, Finset.sum_eq_single i]
        · simpa using hli
        · intro k _ hk; simp [Pi.single_apply, hk]
        · intro hni; simp [hi] at hni
    · exact ⟨0, by rw [sum_lt_lem_176]; simpa using h0⟩
  obtain ⟨x, hx⟩ := key
  intro h; apply hx; rw [h, map_zero]

theorem tot_deg_le_lem_54 {L : Type} [Field L] (j : Fin n) (convexMeasureDef_642 : L) (l1 : Fin n → L) :
    (mvpolyPolyDef_1220 j convexMeasureDef_642 l1).totalDegree ≤ 1 := by
  unfold mvpolyPolyDef_1220
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [totalDegree_C]; omega
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
    exact (isHomogeneous_C_mul_X _ _).totalDegree_le

theorem tot_deg_le_of_mvpoly_poly_lem_164 {L : Type} [Field L] (p : MvPolynomial (Fin n) ℤ) :
    (map (Int.castRingHom L) p).totalDegree ≤ p.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset _ _)

theorem matrix_linear_eq_of_mvpoly_poly_lem_434 {L : Type} [CommRing L] (v : Fin n → ℤ) (P : MvPolynomial (Fin n) ℤ) :
    (Int.castRingHom L) (eval v P) = eval (fun i => (v i : L)) (map (Int.castRingHom L) P) := by
  rw [eval_map]
  show (Int.castRingHom L) (eval₂ (RingHom.id ℤ) v P) = _
  rw [eval₂_comp_left, RingHom.comp_id]
  rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_548 {L : Type} [CommRing L] (j : Fin n) (G : MvPolynomial (Fin n) ℤ)
    (hG : G.vars ⊆ IsPolynomialRingsLePred j) (D : ℕ) (x y : Fin n → L) (hxy : ∀ i, i ≤ j → x i = y i) :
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
  have core_arithmetic_eq_lem_15176 : i ∈ G.vars := (mem_vars_iff_mem_support i).mpr ⟨d, mem_support_iff.mpr hd', hi⟩
  have := hG core_arithmetic_eq_lem_15176
  simpa [IsPolynomialRingsLePred] using this

theorem matrix_linear_eq_of_mvpoly_poly_lem_20 {L : Type} [Field L] (F : MvPolynomial (Fin n) L) (D : ℕ)
    (hF : F.IsHomogeneous D) (a : L) (x : Fin n → L) :
    eval (a • x) F = a ^ D * eval x F := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = D := by
    rw [hF.degree_eq_sum_deg_support hd]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi; simpa using hi
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

theorem tot_deg_ne_zero_of_mvpoly_poly_lem_14 (G : MvPolynomial (Fin n) ℤ) (hG : G ≠ 0) :
    homogeneousComponent G.totalDegree G ≠ 0 := by
  obtain ⟨d, hd, IsPolyCoeffNatDegLePred6⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_iff_ne_empty.mpr (fun h => hG (support_eq_empty.mp h)))
    (fun s => s.sum fun _ e => e)
  have h_diff_on_diff_hyp_6 : d.degree = G.totalDegree := by
    unfold totalDegree; rw [IsPolyCoeffNatDegLePred6]; rfl
  intro h0
  have : (homogeneousComponent G.totalDegree G).coeff d = G.coeff d := by
    rw [coeff_homogeneousComponent, if_pos h_diff_on_diff_hyp_6]
  rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
  exact (mem_support_iff.mp hd) this.symm

theorem mvpoly_poly_tot_deg_le_lem_234 (j : Fin n) (i : Fin n) : (IsMvpolyPolyLtPred j i).totalDegree ≤ 1 := by
  unfold IsMvpolyPolyLtPred
  split_ifs
  · rw [totalDegree_X]
  · rw [totalDegree_one]; omega
  · rw [totalDegree_zero]; omega

theorem matrix_linear_eq_of_mvpoly_poly_lem_530 {L : Type} [Field L] (j : Fin n) (P : MvPolynomial (Fin n) ℤ) (x : Fin n → L) :
    eval x (map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) P)) = eval (IsMvpolyPolyLtPred22 j x) (map (Int.castRingHom L) P) := by
  rw [eval_map, eval_map]
  show eval₂Hom (Int.castRingHom L) x (bind₁ (IsMvpolyPolyLtPred j) P) = _
  rw [eval₂Hom_bind₁]
  show eval₂ (Int.castRingHom L) _ P = eval₂ (Int.castRingHom L) _ P
  congr 1
  funext i
  simp only [IsMvpolyPolyLtPred, IsMvpolyPolyLtPred22]
  split_ifs <;> simp

theorem tot_deg_sum_ne_zero_of_mvpoly_poly_lem (j : Fin n) (G : MvPolynomial (Fin n) ℤ) (h_ne_zero_hyp_1506 : G ≠ 0) (hG : G.vars ⊆ IsPolynomialRingsLePred j)
    (L : Type) [Field L] [CharZero L] (convexMeasureDef_642 : L) (l1 : Fin n → L)
    (hl : convexMeasureDef_642 ≠ 0 ∨ ∃ i, i < j ∧ l1 i ≠ 0) :
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ G.totalDegree + 1) ∧ (∀ i, j ≤ i → c i = 0) ∧
      convexMeasureDef_642 + ∑ i ∈ Finset.univ.filter (fun i => i < j), l1 i * (c i : L) ≠ 0 ∧
      IsMvpolyPolyCoeffNeZeroPred6 j (bind₁ (wittSubspaceDef_454 j c) G) := by
  classical
  obtain ⟨D, hD⟩ : ∃ D, D = G.totalDegree := ⟨_, rfl⟩
  rw [← hD]
  have h_ne_zero_hyp_444 : homogeneousComponent D G ≠ 0 := by rw [hD]; exact tot_deg_ne_zero_of_mvpoly_poly_lem_14 G h_ne_zero_hyp_1506
  haveI : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  have h_ne_zero_hyp_604 : map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) ≠ 0 := by
    intro hQ
    have core_arithmetic_eq_lem_7230 : ∀ x : Fin n → L,
        eval (IsMvpolyPolyLtPred22 j x) (map (Int.castRingHom L) (homogeneousComponent D G)) = 0 := by
      intro x; rw [← matrix_linear_eq_of_mvpoly_poly_lem_530, hQ, map_zero]
    have h_mvpoly_poly_hyp_114 : (X j : MvPolynomial (Fin n) L) *
        map (Int.castRingHom L) (homogeneousComponent D G) = 0 := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_X, map_zero]
      by_cases hx : x j = 0
      · rw [hx, zero_mul]
      · have mvpoly_poly_supp_mem_lem_114 : x = (x j) • ((x j)⁻¹ • x) := by rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        have e1 : eval x (map (Int.castRingHom L) (homogeneousComponent D G)) =
            (x j) ^ D * eval ((x j)⁻¹ • x) (map (Int.castRingHom L) (homogeneousComponent D G)) := by
          conv_lhs => rw [mvpoly_poly_supp_mem_lem_114]
          exact matrix_linear_eq_of_mvpoly_poly_lem_20 _ D ((homogeneousComponent_isHomogeneous D G).map _) _ _
        rw [e1, matrix_linear_eq_of_mvpoly_poly_lem_548 j G hG D _ (IsMvpolyPolyLtPred22 j ((x       j)⁻¹ • x)), core_arithmetic_eq_lem_7230, mul_zero, mul_zero]
        intro i hi
        simp only [IsMvpolyPolyLtPred22]
        split_ifs with h1 h2
        · rfl
        · rw [h2]; simp [hx]
        · exact absurd (lt_of_le_of_ne hi h2) h1
    have h_eq_hyp_9156 : map (Int.castRingHom L) (homogeneousComponent D G) = 0 :=
      (mul_eq_zero.mp h_mvpoly_poly_hyp_114).resolve_left (X_ne_zero j)
    apply h_ne_zero_hyp_444
    apply map_injective (Int.castRingHom L) (Int.cast_injective (α := L))
    rw [h_eq_hyp_9156, map_zero]
  have hp0 : map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) * mvpolyPolyDef_1220 j convexMeasureDef_642 l1 ≠ 0 :=
    mul_ne_zero h_ne_zero_hyp_604 (matrix_linear_ne_zero_lem_70 j convexMeasureDef_642 l1 hl)
  have hpdeg : (map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) *
      mvpolyPolyDef_1220 j convexMeasureDef_642 l1).totalDegree ≤ D + 1 := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (tot_deg_le_lem_54 j convexMeasureDef_642 l1))
    refine (tot_deg_le_of_mvpoly_poly_lem_164 _).trans ?_
    refine ((supp_coeff_sum_mem_lem_48 _ _ _ _).2 (mvpoly_poly_tot_deg_le_lem_234 j)).trans ?_
    exact (homogeneousComponent_isHomogeneous D G).totalDegree_le
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : Finset L, S = (Finset.range (D + 2)).image (Nat.cast : ℕ → L) :=
    ⟨_, rfl⟩
  have hS : S.card = D + 2 := by
    rw [h_step_hyp_43226, Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have log_height_finrank_log_le_lem_8 := schwartz_zippel_totalDegree hp0 S
  obtain ⟨f, hf, hfp⟩ : ∃ f ∈ Fintype.piFinset (fun _ : Fin n => S),
      eval f (map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) *
        mvpolyPolyDef_1220 j convexMeasureDef_642 l1) ≠ 0 := by
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_and, not_not] at coeff_ne_zero_of_val_lem
    rw [Finset.filter_true_of_mem coeff_ne_zero_of_val_lem, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, hS] at log_height_finrank_log_le_lem_8
    have hpos : (0 : NNRat) < ((D + 2 : ℕ) : NNRat) := by positivity
    have h1 : (1 : NNRat) ≤ (((map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) *
        mvpolyPolyDef_1220 j convexMeasureDef_642 l1).totalDegree : ℕ) : NNRat) / ((D + 2 : ℕ) : NNRat) := by
      have h_step_hyp_11710 : (((D + 2) ^ n : ℕ) : NNRat) ≠ 0 := by positivity
      push_cast at log_height_finrank_log_le_lem_8 h_step_hyp_11710 ⊢
      rw [div_self h_step_hyp_11710] at log_height_finrank_log_le_lem_8
      exact log_height_finrank_log_le_lem_8
    rw [one_le_div hpos] at h1
    have h2 : D + 2 ≤ (map (Int.castRingHom L) (bind₁ (IsMvpolyPolyLtPred j) (homogeneousComponent D G)) *
        mvpolyPolyDef_1220 j convexMeasureDef_642 l1).totalDegree := by exact_mod_cast h1
    omega
  have artin_galois_exists_lem_314 : ∀ i, ∃ a, a < D + 2 ∧ (a : L) = f i := by
    intro i
    have := Fintype.mem_piFinset.mp hf i
    rw [h_step_hyp_43226, Finset.mem_image] at this
    obtain ⟨a, ha, matrix_eq_lem_2288⟩ := this
    exact ⟨a, Finset.mem_range.mp ha, matrix_eq_lem_2288⟩
  choose c0 hc0 hcf using artin_galois_exists_lem_314
  rw [map_mul, mul_ne_zero_iff] at hfp
  obtain ⟨h_mem_hyp_2654, hfl⟩ := hfp
  refine ⟨fun i => if i < j then c0 i else 0, ?_, ?_, ?_, ?_⟩
  · intro i; dsimp only; split_ifs
    · have := hc0 i; omega
    · omega
  · intro i hi; dsimp only; rw [if_neg (not_lt.mpr hi)]
  · rw [sum_lt_lem_176] at hfl
    convert hfl using 2
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_filter] at hi
    dsimp only
    rw [if_pos hi.2, hcf i]
  · refine ⟨?_, ?_⟩
    · intro k hk
      have := vars_bind₁ (wittSubspaceDef_454 j _) G hk
      rw [Finset.mem_biUnion] at this
      obtain ⟨i, hi, hk'⟩ := this
      have hi' := hG hi
      simp only [IsPolynomialRingsLePred, Finset.mem_filter, Finset.mem_univ, true_and] at hi' ⊢
      rcases matrix_linear_eq_lem_7310 j _ i k hk' with rfl | rfl
      · exact hi'
      · exact le_rfl
    · rw [tot_deg_eq_of_mvpoly_poly_lem_18, ← hD, coeff_eq_of_mvpoly_poly_lem_382]
      intro hz
      apply h_mem_hyp_2654
      rw [matrix_linear_eq_of_mvpoly_poly_lem_530]
      have core_arithmetic_eq_lem_15176 : IsMvpolyPolyLtPred22 j f = fun i => (((fun i => eval (Pi.single j 1)
          (wittSubspaceDef_454 j (fun i => if i < j then c0 i else 0) i)) i : ℤ) : L) := by
        funext i
        simp only [IsMvpolyPolyLtPred22, wittSubspaceDef_454]
        by_cases h1 : i < j
        · simp [h1, Pi.single_apply, h1.ne, hcf i]
        · by_cases h2 : i = j
          · simp [h1, h2, Pi.single_apply]
          · simp [h1, h2, Pi.single_apply]
      rw [core_arithmetic_eq_lem_15176, ← matrix_linear_eq_of_mvpoly_poly_lem_434, hz, map_zero]

end PolynomialRingsNs2138

open PolynomialRingsNs2138 in
theorem mvpoly_poly_mem_lem_248 : IsMvpolyPolyTotDegExistsPred6 := by
  intro n j G h_ne_zero_hyp_1506 hG L _ _ convexMeasureDef_642 l1 hl
  exact tot_deg_sum_ne_zero_of_mvpoly_poly_lem j G h_ne_zero_hyp_1506 hG L convexMeasureDef_642 l1 hl

end AbelianHeightsNs446.E
