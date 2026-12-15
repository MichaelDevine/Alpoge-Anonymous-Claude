module

public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial WittSubspaceNs82

namespace CombinatoricsGraphPointsNs

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F)

private def mvpolyPolyDerivDef_76 : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem deriv_eq_lem_86 : f.mvpolyPolyDerivDef_76.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem combinatorics_graph_eq_lem_4886 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.mvpolyPolyDef_956 β (i + 1)) = aeval (f.abelianHeightsDef_250 x) (f.mvpolyPolyDef_956 β i) := by
  rw [polynomial_rings_eq_lem_3530, polynomial_rings_eq_lem_4498, aeval_bind₁]
  rfl

private theorem deriv_eq_lem_96 (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.abelianHeightsDef_250 x) (f.mvpolyPolyDef_956 β i) = 0) :
    f.abelianHeightsDef_250 x 1 * aeval x (pderiv 0 (f.mvpolyPolyDef_956 β (i + 1))) =
        aeval (f.abelianHeightsDef_250 x) (pderiv 0 (f.mvpolyPolyDef_956 β i)) * aeval x f.mvpolyPolyDerivDef_76 ∧
      f.abelianHeightsDef_250 x 0 * aeval x (pderiv 0 (f.mvpolyPolyDef_956 β (i + 1))) =
        -(aeval (f.abelianHeightsDef_250 x) (pderiv 1 (f.mvpolyPolyDef_956 β i)) * aeval x f.mvpolyPolyDerivDef_76) := by
  have h := deriv_eq_of_mvpoly_poly_lem_22 (Ψ := f.form) (f.polynomial_rings_prop_lem_1546 β i)
    (x := x) (y := f.abelianHeightsDef_250 x) (fun j => rfl) hT
  have hW : f.abelianHeightsDef_250 x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.abelianHeightsDef_250 x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.mvpolyPolyDerivDef_76 := by
    simp [mvpolyPolyDerivDef_76, abelianHeightsDef_250]
  rw [polynomial_rings_eq_lem_3530, polynomial_rings_eq_lem_4498]
  rwa [hW] at h

private theorem combinatorics_graph_ne_zero_lem_134 {i : ℕ} {a : AlgebraicClosure F}
    (h : f.IsDerivNeZeroPred β (i + 1) a) : aeval ![a, 1] f.mvpolyPolyDerivDef_76 ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.abelianHeightsDef_250 ![a, 1] ≠ 0 := by simpa using polynomial_rings_ne_zero_lem_478 f 1 hx
  have hT : aeval (f.abelianHeightsDef_250 ![a, 1]) (f.mvpolyPolyDef_956 β i) = 0 := by
    rw [← combinatorics_graph_eq_lem_4886]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.deriv_eq_lem_96 β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def mvpolyPolyMvpolyDef_352 (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.form 1)).map (algebraMap F _)

private theorem combinatorics_graph_eq_lem_2352 (a δ : AlgebraicClosure F) :
    (f.mvpolyPolyMvpolyDef_352 a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [mvpolyPolyMvpolyDef_352, Polynomial.eval_map_algebraMap, abelian_heights_eq_lem_876]

private theorem poly_deriv_eq_lem_4 (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.mvpolyPolyMvpolyDef_352 a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [mvpolyPolyMvpolyDef_352, Polynomial.derivative_map, poly_deriv_eq_of_mvpoly_lem_2, Polynomial.eval_map_algebraMap,
    abelian_heights_eq_lem_876]

private theorem combinatorics_graph_ne_zero_lem_4 {a δ : AlgebraicClosure F}
    (hδ : (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.abelianHeightsDef_250 ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [combinatorics_graph_eq_lem_2352, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.val_fld_5852 ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [abelianHeightsDef_250, h0, mul_comm]

private theorem combinatorics_graph_eq_lem_5718 {a a' δ : AlgebraicClosure F}
    (h : (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ) (h' : (f.mvpolyPolyMvpolyDef_352 a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.combinatorics_graph_ne_zero_lem_4 h
  obtain ⟨-, hy'⟩ := f.combinatorics_graph_ne_zero_lem_4 h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem combinatorics_graph_prop_lem_910 {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.IsDerivNeZeroPred β i a)
    (hβ : (f.mvpolyPolyMvpolyDef_352 a).eval (algebraMap F _ β) ≠ 0)
    (polynomialRingsDef_1086 : ∀ δ, f.IsPolynomialRingsNeZeroPred32 β (i + 1) δ → aeval ![δ, 1] f.mvpolyPolyDerivDef_76 ≠ 0)
    (hδ : (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ) : f.IsDerivNeZeroPred β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.combinatorics_graph_ne_zero_lem_4 hδ
  have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ s, aeval ![δ, 1] (f.mvpolyPolyDef_956 β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.mvpolyPolyDef_956 β s) := fun s => by
    rw [combinatorics_graph_eq_lem_4886, hy, polynomial_rings_eq_of_mvpoly_poly_lem_662 (f.polynomial_rings_prop_lem_1546 β s)]
  have h_eq_hyp_6100 : f.IsPolynomialRingsNeZeroPred32 β (i + 1) δ := by
    refine ⟨by rw [nat_deg_eq_of_mvpoly_poly_lem_12, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [mvpolyPolyDef_956, mvpolyPolyMvpolyDef_16, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [nat_deg_eq_of_mvpoly_poly_lem_12]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨h_eq_hyp_6100, fun h0 => ?_⟩
  have hT : aeval (f.abelianHeightsDef_250 ![δ, 1]) (f.mvpolyPolyDef_956 β i) = 0 := by
    rw [← combinatorics_graph_eq_lem_4886]
    exact h_eq_hyp_6100.1
  have h1 := (f.deriv_eq_lem_96 β i _ hT).1
  rw [h0, mul_zero, hy,
    polynomial_rings_eq_of_mvpoly_poly_lem_662 ((f.polynomial_rings_prop_lem_1546 β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (polynomialRingsDef_1086 δ h_eq_hyp_6100) h1.symm

private theorem coeff_eq_lem_260 (a : AlgebraicClosure F) :
    (f.mvpolyPolyMvpolyDef_352 a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [mvpolyPolyMvpolyDef_352, coeff_eq_of_mvpoly_poly_lem_112 (f.homogeneous _), h]

private theorem card_eq_of_poly_deriv_lem {a : AlgebraicClosure F}
    (htop : (f.mvpolyPolyMvpolyDef_352 a).coeff d ≠ 0)
    (h_step_hyp_37360 : ∀ δ, (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ →
      (Polynomial.derivative (f.mvpolyPolyMvpolyDef_352 a)).eval δ ≠ 0) :
    (f.mvpolyPolyMvpolyDef_352 a).roots.Nodup ∧ (f.mvpolyPolyMvpolyDef_352 a).roots.card = d := by
  classical
  have hle : (f.mvpolyPolyMvpolyDef_352 a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact nat_deg_le_of_mvpoly_poly_lem_18 (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact nat_deg_le_of_mvpoly_poly_lem_18 (f.homogeneous 1)
  have coeff_ne_zero_of_val_lem : f.mvpolyPolyMvpolyDef_352 a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.mvpolyPolyMvpolyDef_352 a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) coeff_ne_zero_of_val_lem).1 (by omega)
    exact h_step_hyp_37360 δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem poly_deriv_eq_lem_38 {a δ : AlgebraicClosure F}
    (hδ : (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ) :
    aeval ![δ, 1] f.mvpolyPolyDerivDef_76 =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.mvpolyPolyMvpolyDef_352 a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [combinatorics_graph_eq_lem_2352, sub_eq_zero] at this
  rw [poly_deriv_eq_lem_4]
  simp only [mvpolyPolyDerivDef_76, map_sub, map_mul, h0]
  ring

private theorem card_le_of_coeff_lem (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.IsDerivNeZeroPred β i a)
    (hβ : ∀ a ∈ s, (f.mvpolyPolyMvpolyDef_352 a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.mvpolyPolyMvpolyDef_352 a).coeff d ≠ 0)
    (polynomialRingsDef_1086 : ∀ δ, f.IsPolynomialRingsNeZeroPred32 β (i + 1) δ → aeval ![δ, 1] f.mvpolyPolyDerivDef_76 ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.IsDerivNeZeroPred β (i + 1) δ := by
  classical
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ a ∈ s, ∀ δ, (f.mvpolyPolyMvpolyDef_352 a).IsRoot δ → f.IsDerivNeZeroPred β (i + 1) δ :=
    fun a ha δ hδ => f.combinatorics_graph_prop_lem_910 β (hs a ha) (hβ a ha) polynomialRingsDef_1086 hδ
  have hcard : ∀ a ∈ s, (f.mvpolyPolyMvpolyDef_352 a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.card_eq_of_poly_deriv_lem (htop a ha) fun δ hδ h0 =>
      polynomialRingsDef_1086 δ (witt_subspace_prop_of_mvpoly_poly_lem_138 a ha δ hδ).1 (by rw [f.poly_deriv_eq_lem_38 hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.mvpolyPolyMvpolyDef_352 a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ coeff_ne_zero_of_val_lem
      refine Finset.disjoint_left.2 fun δ h h' => coeff_ne_zero_of_val_lem ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.combinatorics_graph_eq_lem_5718 h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact witt_subspace_prop_of_mvpoly_poly_lem_138 a ha δ h.2

private theorem combinatorics_graph_prop_lem_700 {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.IsDerivExistsPred10 β i x) (h_eq_hyp_6100 : ∀ s < i, aeval x (f.mvpolyPolyDef_956 β s) ≠ 0) :
    f.IsDerivNeZeroPred β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.polynomial_rings_prop_lem_1546 β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG] at h0
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG.pderiv] at hk
  have h_deriv_hyp_28 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨h_deriv_hyp_28, fun s hs hz => h_eq_hyp_6100 s hs ?_⟩, fun core_arithmetic_exists_lem_828 => ?_⟩
  · rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 (f.polynomial_rings_prop_lem_1546 β s), hz, mul_zero]
  · have he := deriv_sum_eq_of_mvpoly_poly_lem_152 hG ![x 0 / x 1, 1]
    rw [h_deriv_hyp_28, mul_zero, core_arithmetic_exists_lem_828, mul_zero, zero_add] at he
    have matrix_linear_eq_zero_lem_1192 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvpolyPolyDef_956 β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [core_arithmetic_exists_lem_828])
    · exact hk (by simp [matrix_linear_eq_zero_lem_1192])

private theorem combinatorics_graph_eq_lem_1370 {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.mvpolyPolyDef_956 β i) = 0) (hxs : ∀ s < i, aeval x (f.mvpolyPolyDef_956 β s) ≠ 0)
    (h_step_hyp_59288 : aeval y (f.mvpolyPolyDef_956 β j) = 0) (core_arithmetic_eq_lem_9086 : ∀ s < j, aeval y (f.mvpolyPolyDef_956 β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.mvpolyPolyDef_956 β s) = 0 ↔ aeval x (f.mvpolyPolyDef_956 β s) = 0 := fun s => by
    rw [hyx, polynomial_rings_eq_of_mvpoly_poly_lem_662 (f.polynomial_rings_prop_lem_1546 β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact core_arithmetic_eq_lem_9086 i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 h_step_hyp_59288)

private theorem combinatorics_graph_eq_lem_3728 {v : Fin 2 → AlgebraicClosure F} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => core_arithmetic_eq_lem_15176 (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end CombinatoricsGraphPointsNs

namespace AbelianHeightsNs156

open CombinatoricsGraphPointsNs

theorem combinatorics_graph_eq_zero_lem_594 : IsAbelianHeightsEqPred1102 := by
  classical
  intro h_step_hyp_5918 F _ _ d f β hd h_ncard_lt_hyp
  choose x hx0 hxs hxf using h_step_hyp_5918 F d f β hd h_ncard_lt_hyp
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.combinatorics_graph_eq_lem_1370 β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have h_mem_hyp_1416 : ∀ i, x i 1 ≠ 0 → f.IsDerivNeZeroPred β i (x i 0 / x i 1) := fun i hi =>
    f.combinatorics_graph_prop_lem_700 β hi (hxs i) (hxf i)
  have hV : polynomial_rings_eq_of_mvpoly_poly_lem_1040 f.mvpolyPolyDerivDef_76 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.combinatorics_graph_ne_zero_lem_134 β (h_mem_hyp_1416 _ hj) (by rw [← abelian_heights_eq_lem_876, h, map_zero])
  have coeff_ne_zero_of_val_lem : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.abelianHeightsDef_250 v ≠ 0 := fun v core_arithmetic_eq_lem_15176 => by
    simpa using polynomial_rings_ne_zero_lem_478 f 1 core_arithmetic_eq_lem_15176
  set E : Finset (AlgebraicClosure F) :=
    {f.abelianHeightsDef_250 ![algebraMap F _ β, 1] 0 / f.abelianHeightsDef_250 ![algebraMap F _ β, 1] 1,
      f.abelianHeightsDef_250 ![1, 0] 0 / f.abelianHeightsDef_250 ![1, 0] 1} ∪
      ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 f.mvpolyPolyDerivDef_76).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with h_step_hyp_46612
  clear_value E
  have h_le_hyp_2358 : E.card ≤ 2 * d + 1 := by
    rw [h_step_hyp_46612]
    have IsPolyCoeffNatDegLePred6 := nat_deg_le_of_mvpoly_poly_lem_18 f.deriv_eq_lem_86
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := polynomial_rings_eq_of_mvpoly_poly_lem_1040 f.mvpolyPolyDerivDef_76)))
    have := Finset.card_le_two (a := f.abelianHeightsDef_250 ![algebraMap F _ β, 1] 0 /
      f.abelianHeightsDef_250 ![algebraMap F _ β, 1] 1) (b := f.abelianHeightsDef_250 ![1, 0] 0 / f.abelianHeightsDef_250 ![1, 0] 1)
    omega
  have h_step_hyp_58940 : ∀ a, a ∉ E →
      (f.mvpolyPolyMvpolyDef_352 a).eval (algebraMap F _ β) ≠ 0 ∧ (f.mvpolyPolyMvpolyDef_352 a).coeff d ≠ 0 := by
    intro a h_mem_hyp_4078
    constructor
    · intro h0
      rw [combinatorics_graph_eq_lem_2352] at h0
      have := combinatorics_graph_eq_lem_3728 (coeff_ne_zero_of_val_lem _ fun h => by simpa using congrFun h 1) h0
      exact h_mem_hyp_4078 (h_step_hyp_46612 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [coeff_eq_lem_260] at h0
      have := combinatorics_graph_eq_lem_3728 (coeff_ne_zero_of_val_lem _ fun h => by simpa using congrFun h 0) h0
      exact h_mem_hyp_4078 (h_step_hyp_46612 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have h_step_hyp_7246 : ∀ δ, aeval ![δ, 1] f.mvpolyPolyDerivDef_76 = 0 → δ ∈ E := fun δ h0 =>
    h_step_hyp_46612 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, abelian_heights_eq_lem_876]; exact h0⟩))
  have core_arithmetic_exists_lem_630 : ∀ j, (∀ e ∈ E, ¬ f.IsPolynomialRingsNeZeroPred32 β j e) → (∀ e ∈ E, ¬ f.IsPolynomialRingsNeZeroPred32 β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.IsDerivNeZeroPred β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.IsDerivNeZeroPred β (j + 1) δ := fun j hj hj1 s hs =>
    f.card_le_of_coeff_lem β hd hs
      (fun a ha => (h_step_hyp_58940 a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (h_step_hyp_58940 a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (h_step_hyp_7246 δ h0) hδ)
  set schemes_curves_prop_lem_1272 := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.IsPolynomialRingsNeZeroPred32 β j e with h_step_hyp_23802
  clear_value schemes_curves_prop_lem_1272
  have h_card_le_hyp_256 : schemes_curves_prop_lem_1272.card ≤ 2 * d + 2 := by
    have hsub : schemes_curves_prop_lem_1272 ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.IsPolynomialRingsNeZeroPred32 β j e := by
      intro j hj
      obtain ⟨h_le_hyp_10940, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (h_step_hyp_23802 ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_le_hyp_10940, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨h_le_hyp_10940, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.IsPolynomialRingsNeZeroPred32 β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.IsPolynomialRingsNeZeroPred32 β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.polynomial_rings_eq_lem_1246 β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, h_step_hyp_9594⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ schemes_curves_prop_lem_1272 := by
    by_contra! h
    choose j hj1 hj2 h_step_hyp_15650 using h
    have hsub : Finset.range (2 * d + 3) ⊆ schemes_curves_prop_lem_1272.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', h_step_hyp_15650 m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have h_step_hyp_7150 : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.IsPolynomialRingsNeZeroPred32 β j e := fun j hj1 hj2 => by
    have h_le_hyp_10940 : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => h_step_hyp_9594 j hj1 hj2 (h_step_hyp_23802 ▸ Finset.mem_filter.2 ⟨h_le_hyp_10940, Or.inl h⟩),
      fun e he h => h_step_hyp_9594 j hj1 hj2 (h_step_hyp_23802 ▸ Finset.mem_filter.2 ⟨h_le_hyp_10940, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, matrixLinearDef_936⟩ := h_step_hyp_7150 i le_rfl (by omega)
  have g1 := (h_step_hyp_7150 (i + 1) (by omega) (by omega)).2
  have g2 := (h_step_hyp_7150 (i + 1 + 1) (by omega) (by omega)).2
  have coreArithmeticDef_2204 := (h_step_hyp_7150 (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := core_arithmetic_exists_lem_630 i matrixLinearDef_936 g1 {x i 0 / x i 1} (by simpa using h_mem_hyp_1416 i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := core_arithmetic_exists_lem_630 (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := core_arithmetic_exists_lem_630 (i + 1 + 1) g2 coreArithmeticDef_2204 s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end AbelianHeightsNs156

end Corollaries
