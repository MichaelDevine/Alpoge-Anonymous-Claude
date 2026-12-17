module

public import Proofs.NumberField.NumberFieldMvpolyPoly91

@[expose] public section

noncomputable section

namespace AuxNs3019

open MvPolynomial AuxNs477

namespace AuxNs5658

variable {F : Type} [Field F] {d : ℕ} (f : AuxNs5658 F d) (β : F)

private def mvpolyDef_337 : MvPolynomial (Fin 2) F :=
  f.form 1 * pderiv 0 (f.form 0) - f.form 0 * pderiv 0 (f.form 1)

private theorem aux_lem_3302 : f.mvpolyDef_337.IsHomogeneous (d + (d - 1)) :=
  ((f.homogeneous 1).mul (f.homogeneous 0).pderiv).sub
    ((f.homogeneous 0).mul (f.homogeneous 1).pderiv)

private theorem aeval_eq_lem_125 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    aeval x (f.mvpolyDef_230 β (i + 1)) = aeval (f.aevalDef_9 x) (f.mvpolyDef_230 β i) := by
  rw [aux_eq_lem_7918, aux_eq_lem_10156, aeval_bind₁]
  rfl

private theorem mvpoly_aeval_lem_7 (i : ℕ) (x : Fin 2 → AlgebraicClosure F)
    (hT : aeval (f.aevalDef_9 x) (f.mvpolyDef_230 β i) = 0) :
    f.aevalDef_9 x 1 * aeval x (pderiv 0 (f.mvpolyDef_230 β (i + 1))) =
        aeval (f.aevalDef_9 x) (pderiv 0 (f.mvpolyDef_230 β i)) * aeval x f.mvpolyDef_337 ∧
      f.aevalDef_9 x 0 * aeval x (pderiv 0 (f.mvpolyDef_230 β (i + 1))) =
        -(aeval (f.aevalDef_9 x) (pderiv 1 (f.mvpolyDef_230 β i)) * aeval x f.mvpolyDef_337) := by
  have h := mvpoly_aeval_eq_lem_12 (Ψ := f.form) (f.aux_lem_25367 β i)
    (x := x) (y := f.aevalDef_9 x) (fun j => rfl) hT
  have hW : f.aevalDef_9 x 1 * aeval x (pderiv 0 (f.form 0)) -
      f.aevalDef_9 x 0 * aeval x (pderiv 0 (f.form 1)) = aeval x f.mvpolyDef_337 := by
    simp [mvpolyDef_337, aevalDef_9]
  rw [aux_eq_lem_7918, aux_eq_lem_10156]
  rwa [hW] at h

private theorem aeval_ne_zero_lem_7 {i : ℕ} {a : AlgebraicClosure F}
    (h : f.mvpolyAevalDef_30 β (i + 1) a) : aeval ![a, 1] f.mvpolyDef_337 ≠ 0 := by
  intro hV
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  have hy : f.aevalDef_9 ![a, 1] ≠ 0 := by simpa using aux_ne_zero_lem_1086 f 1 hx
  have hT : aeval (f.aevalDef_9 ![a, 1]) (f.mvpolyDef_230 β i) = 0 := by
    rw [← aeval_eq_lem_125]; exact h.1.1
  obtain ⟨h1, h0⟩ := f.mvpoly_aeval_lem_7 β i _ hT
  rw [hV, mul_zero] at h1
  rw [hV, mul_zero, neg_zero] at h0
  apply hy
  funext e
  fin_cases e
  · exact (mul_eq_zero.mp h0).resolve_right h.2
  · exact (mul_eq_zero.mp h1).resolve_right h.2

private def polyDef_175 (a : AlgebraicClosure F) : Polynomial (AlgebraicClosure F) :=
  (aux_sym_8476 (f.form 0)).map (algebraMap F _) -
    Polynomial.C a * (aux_sym_8476 (f.form 1)).map (algebraMap F _)

private theorem eval_eq_lem_55 (a δ : AlgebraicClosure F) :
    (f.polyDef_175 a).eval δ = aeval ![δ, 1] (f.form 0) - a * aeval ![δ, 1] (f.form 1) := by
  simp [polyDef_175, Polynomial.eval_map_algebraMap, aeval_eq_lem_45]

private theorem mvpoly_poly_lem_4 (a δ : AlgebraicClosure F) :
    (Polynomial.derivative (f.polyDef_175 a)).eval δ =
      aeval ![δ, 1] (pderiv 0 (f.form 0)) - a * aeval ![δ, 1] (pderiv 0 (f.form 1)) := by
  simp [polyDef_175, Polynomial.derivative_map, mvpoly_poly_eq_lem, Polynomial.eval_map_algebraMap,
    aeval_eq_lem_45]

private theorem aeval_ne_zero_lem {a δ : AlgebraicClosure F}
    (hδ : (f.polyDef_175 a).IsRoot δ) :
    aeval ![δ, 1] (f.form 1) ≠ 0 ∧
      f.aevalDef_9 ![δ, 1] = aeval ![δ, 1] (f.form 1) • ![a, 1] := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rw [eval_eq_lem_55, sub_eq_zero] at this
    exact this
  refine ⟨fun hc => ?_, ?_⟩
  · have := f.aux_sym_9625 ![δ, 1] fun e => by fin_cases e <;> simp_all
    simpa using congrFun this 1
  · funext e
    fin_cases e <;> simp [aevalDef_9, h0, mul_comm]

private theorem aux_eq_lem_15018 {a a' δ : AlgebraicClosure F}
    (h : (f.polyDef_175 a).IsRoot δ) (h' : (f.polyDef_175 a').IsRoot δ) : a = a' := by
  obtain ⟨hc, hy⟩ := f.aeval_ne_zero_lem h
  obtain ⟨-, hy'⟩ := f.aeval_ne_zero_lem h'
  have := congrFun (hy.symm.trans hy') 0
  simp only [Pi.smul_apply, smul_eq_mul] at this
  simpa [hc] using this

private theorem of_alg_hom_aeval_lem_2 {i : ℕ} {a δ : AlgebraicClosure F}
    (ha : f.mvpolyAevalDef_30 β i a)
    (hβ : (f.polyDef_175 a).eval (algebraMap F _ β) ≠ 0)
    (aux_sym_9539 : ∀ δ, f.aevalDef_18 β (i + 1) δ → aeval ![δ, 1] f.mvpolyDef_337 ≠ 0)
    (hδ : (f.polyDef_175 a).IsRoot δ) : f.mvpolyAevalDef_30 β (i + 1) δ := by
  obtain ⟨hc, hy⟩ := f.aeval_ne_zero_lem hδ
  have aux_sym_3318 : ∀ s, aeval ![δ, 1] (f.mvpolyDef_230 β (s + 1)) =
      aeval ![δ, 1] (f.form 1) ^ d ^ s * aeval ![a, 1] (f.mvpolyDef_230 β s) := fun s => by
    rw [aeval_eq_lem_125, hy, aeval_eq_of_mvpoly_lem_114 (f.aux_lem_25367 β s)]
  have h_step_35130 : f.aevalDef_18 β (i + 1) δ := by
    refine ⟨by rw [aux_sym_3318, ha.1.1, mul_zero], fun s hs => ?_⟩
    rcases s with _ | s
    · intro h0
      apply hβ
      have : δ = algebraMap F _ β := by simpa [mvpolyDef_230, mvpolyDef_14, sub_eq_zero] using h0
      rw [← this]
      exact hδ
    · rw [aux_sym_3318]
      exact mul_ne_zero (pow_ne_zero _ hc) (ha.1.2 s (by omega))
  refine ⟨h_step_35130, fun h0 => ?_⟩
  have hT : aeval (f.aevalDef_9 ![δ, 1]) (f.mvpolyDef_230 β i) = 0 := by
    rw [← aeval_eq_lem_125]
    exact h_step_35130.1
  have h1 := (f.mvpoly_aeval_lem_7 β i _ hT).1
  rw [h0, mul_zero, hy,
    aeval_eq_of_mvpoly_lem_114 ((f.aux_lem_25367 β i).pderiv)] at h1
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc) ha.2) (aux_sym_9539 δ h_step_35130) h1.symm

private theorem coeff_lem_21 (a : AlgebraicClosure F) :
    (f.polyDef_175 a).coeff d = aeval ![1, 0] (f.form 0) - a * aeval ![1, 0] (f.form 1) := by
  have h : ∀ G : MvPolynomial (Fin 2) F,
      aeval ![1, 0] G = algebraMap F (AlgebraicClosure F) (eval ![1, 0] G) := fun G => by
    rw [show (![1, 0] : Fin 2 → AlgebraicClosure F) = algebraMap F _ ∘ ![1, 0] by
      funext e; fin_cases e <;> simp, MvPolynomial.aeval_algebraMap_apply]
    rfl
  simp [polyDef_175, coeff_eval_eq_of_mvpoly_lem_5 (f.homogeneous _), h]

private theorem card_eq_of_poly_coeff_lem {a : AlgebraicClosure F}
    (htop : (f.polyDef_175 a).coeff d ≠ 0)
    (h_step_32982 : ∀ δ, (f.polyDef_175 a).IsRoot δ →
      (Polynomial.derivative (f.polyDef_175 a)).eval δ ≠ 0) :
    (f.polyDef_175 a).roots.Nodup ∧ (f.polyDef_175 a).roots.card = d := by
  classical
  have hle : (f.polyDef_175 a).natDegree ≤ d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_map]
      exact poly_le_of_mvpoly_lem_8 (f.homogeneous 0)
    · refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_map]
      exact poly_le_of_mvpoly_lem_8 (f.homogeneous 1)
  have aux_sym_8036 : f.polyDef_175 a ≠ 0 := fun h => htop (by simp [h])
  have hnd : (f.polyDef_175 a).roots.Nodup := by
    refine Multiset.nodup_iff_count_le_one.2 fun δ => ?_
    rw [Polynomial.count_roots]
    by_contra h
    have := (Polynomial.one_lt_rootMultiplicity_iff_isRoot (t := δ) aux_sym_8036).1 (by omega)
    exact h_step_32982 δ this.1 this.2
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact ⟨hnd, Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle htop⟩

private theorem poly_aeval_lem_8 {a δ : AlgebraicClosure F}
    (hδ : (f.polyDef_175 a).IsRoot δ) :
    aeval ![δ, 1] f.mvpolyDef_337 =
      aeval ![δ, 1] (f.form 1) * (Polynomial.derivative (f.polyDef_175 a)).eval δ := by
  have h0 : aeval ![δ, 1] (f.form 0) = a * aeval ![δ, 1] (f.form 1) := by
    have := hδ.eq_zero
    rwa [eval_eq_lem_55, sub_eq_zero] at this
  rw [mvpoly_poly_lem_4]
  simp only [mvpolyDef_337, map_sub, map_mul, h0]
  ring

private theorem finset_card_le_of_alg_hom_lem (hd : 2 ≤ d) {i : ℕ} {s : Finset (AlgebraicClosure F)}
    (hs : ∀ a ∈ s, f.mvpolyAevalDef_30 β i a)
    (hβ : ∀ a ∈ s, (f.polyDef_175 a).eval (algebraMap F _ β) ≠ 0)
    (htop : ∀ a ∈ s, (f.polyDef_175 a).coeff d ≠ 0)
    (aux_sym_9539 : ∀ δ, f.aevalDef_18 β (i + 1) δ → aeval ![δ, 1] f.mvpolyDef_337 ≠ 0) :
    ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
      ∀ δ ∈ s', f.mvpolyAevalDef_30 β (i + 1) δ := by
  classical
  have aux_sym_5102 : ∀ a ∈ s, ∀ δ, (f.polyDef_175 a).IsRoot δ → f.mvpolyAevalDef_30 β (i + 1) δ :=
    fun a ha δ hδ => f.of_alg_hom_aeval_lem_2 β (hs a ha) (hβ a ha) aux_sym_9539 hδ
  have hcard : ∀ a ∈ s, (f.polyDef_175 a).roots.toFinset.card = d := fun a ha => by
    obtain ⟨hnd, hc⟩ := f.card_eq_of_poly_coeff_lem (htop a ha) fun δ hδ h0 =>
      aux_sym_9539 δ (aux_sym_5102 a ha δ hδ).1 (by rw [f.poly_aeval_lem_8 hδ, h0, mul_zero])
    rw [Multiset.toFinset_card_of_nodup hnd, hc]
  refine ⟨s.biUnion fun a => (f.polyDef_175 a).roots.toFinset, ?_, ?_⟩
  · rw [Finset.card_biUnion, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]
    · exact Nat.mul_le_mul_left _ hd
    · intro a _ a' _ aux_sym_8036
      refine Finset.disjoint_left.2 fun δ h h' => aux_sym_8036 ?_
      rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h h'
      exact f.aux_eq_lem_15018 h.2 h'.2
  · intro δ hδ
    obtain ⟨a, ha, h⟩ := Finset.mem_biUnion.1 hδ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots'] at h
    exact aux_sym_5102 a ha δ h.2

private theorem of_aeval_lem_9 {i : ℕ} {x : Fin 2 → AlgebraicClosure F} (hx1 : x 1 ≠ 0)
    (h : f.mvpolyAevalDef_74 β i x) (h_step_35130 : ∀ s < i, aeval x (f.mvpolyDef_230 β s) ≠ 0) :
    f.mvpolyAevalDef_30 β i (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.aux_lem_25367 β i
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, aeval_eq_of_mvpoly_lem_114 hG] at h0
  rw [hx, aeval_eq_of_mvpoly_lem_114 hG.pderiv] at hk
  have h_step_51736 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine ⟨⟨h_step_51736, fun s hs hz => h_step_35130 s hs ?_⟩, fun aux_sym_6653 => ?_⟩
  · rw [hx, aeval_eq_of_mvpoly_lem_114 (f.aux_lem_25367 β s), hz, mul_zero]
  · have he := mvpoly_aeval_eq_lem_133 hG ![x 0 / x 1, 1]
    rw [h_step_51736, mul_zero, aux_sym_6653, mul_zero, zero_add] at he
    have aux_sym_7719 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvpolyDef_230 β i)) = 0 := by simpa using he
    fin_cases k
    · exact hk (by simp [aux_sym_6653])
    · exact hk (by simp [aux_sym_7719])

private theorem eq_of_aeval_lem_4 {i j : ℕ} {x y : Fin 2 → AlgebraicClosure F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hx1 : x 1 = 0) (hy1 : y 1 = 0)
    (hxi : aeval x (f.mvpolyDef_230 β i) = 0) (hxs : ∀ s < i, aeval x (f.mvpolyDef_230 β s) ≠ 0)
    (h_step_52459 : aeval y (f.mvpolyDef_230 β j) = 0) (aux_sym_3988 : ∀ s < j, aeval y (f.mvpolyDef_230 β s) ≠ 0) :
    i = j := by
  have hx0 : x 0 ≠ 0 := fun h0 => hx (by funext e; fin_cases e <;> simp [h0, hx1])
  have hy0 : y 0 ≠ 0 := fun h0 => hy (by funext e; fin_cases e <;> simp [h0, hy1])
  have hyx : y = (y 0 / x 0) • x := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp [hx1, hy1]
  have key : ∀ s, aeval y (f.mvpolyDef_230 β s) = 0 ↔ aeval x (f.mvpolyDef_230 β s) = 0 := fun s => by
    rw [hyx, aeval_eq_of_mvpoly_lem_114 (f.aux_lem_25367 β s), mul_eq_zero,
      or_iff_right (pow_ne_zero _ (div_ne_zero hy0 hx0))]
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact aux_sym_3988 i h ((key i).2 hxi)
  · exact hxs j h ((key j).1 h_step_52459)

private theorem aux_eq_lem_9973 {v : Fin 2 → AlgebraicClosure F} (aux_sym_6589 : v ≠ 0)
    {a : AlgebraicClosure F} (h : v 0 - a * v 1 = 0) : a = v 0 / v 1 := by
  have hv1 : v 1 ≠ 0 := fun h1 => aux_sym_6589 (by
    funext e
    fin_cases e
    · simpa [h1] using h
    · simpa using h1)
  field_simp
  linear_combination -h

end AuxNs5658

namespace AuxNs1893

open AuxNs5658

theorem aux_lem_31160 : auxDef_13152 := by
  classical
  intro h_step_5184 F _ _ d f β hd h_step_14909
  choose x hx0 hxs hxf using h_step_5184 F d f β hd h_step_14909
  have hinf : ∀ i j, x i 1 = 0 → x j 1 = 0 → i = j := fun i j hi hj =>
    f.eq_of_aeval_lem_4 β (hx0 i) (hx0 j) hi hj (hxs i).1 (hxf i) (hxs j).1 (hxf j)
  have h_step_17290 : ∀ i, x i 1 ≠ 0 → f.mvpolyAevalDef_30 β i (x i 0 / x i 1) := fun i hi =>
    f.of_aeval_lem_9 β hi (hxs i) (hxf i)
  have hV : aux_sym_8476 f.mvpolyDef_337 ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, x (j + 1) 1 ≠ 0 := by
      by_contra! h
      exact absurd (hinf 1 2 (h 0) (h 1)) (by norm_num)
    intro h
    exact f.aeval_ne_zero_lem_7 β (h_step_17290 _ hj) (by rw [← aeval_eq_lem_45, h, map_zero])
  have aux_sym_8036 : ∀ v : Fin 2 → AlgebraicClosure F, v ≠ 0 → f.aevalDef_9 v ≠ 0 := fun v aux_sym_6589 => by
    simpa using aux_ne_zero_lem_1086 f 1 aux_sym_6589
  set E : Finset (AlgebraicClosure F) :=
    {f.aevalDef_9 ![algebraMap F _ β, 1] 0 / f.aevalDef_9 ![algebraMap F _ β, 1] 1,
      f.aevalDef_9 ![1, 0] 0 / f.aevalDef_9 ![1, 0] 1} ∪
      ((aux_sym_8476 f.mvpolyDef_337).map (algebraMap F (AlgebraicClosure F))).roots.toFinset with h_step_41183
  clear_value E
  have h_step_8679 : E.card ≤ 2 * d + 1 := by
    rw [h_step_41183]
    have aux_sym_8921 := poly_le_of_mvpoly_lem_8 f.aux_lem_3302
    refine (Finset.card_union_le _ _).trans ?_
    have := (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le (f := algebraMap F
        (AlgebraicClosure F)) (p := aux_sym_8476 f.mvpolyDef_337)))
    have := Finset.card_le_two (a := f.aevalDef_9 ![algebraMap F _ β, 1] 0 /
      f.aevalDef_9 ![algebraMap F _ β, 1] 1) (b := f.aevalDef_9 ![1, 0] 0 / f.aevalDef_9 ![1, 0] 1)
    omega
  have h_step_52168 : ∀ a, a ∉ E →
      (f.polyDef_175 a).eval (algebraMap F _ β) ≠ 0 ∧ (f.polyDef_175 a).coeff d ≠ 0 := by
    intro a h_step_52434
    constructor
    · intro h0
      rw [eval_eq_lem_55] at h0
      have := aux_eq_lem_9973 (aux_sym_8036 _ fun h => by simpa using congrFun h 1) h0
      exact h_step_52434 (h_step_41183 ▸ Finset.mem_union_left _ (Finset.mem_insert.2 (Or.inl this)))
    · intro h0
      rw [coeff_lem_21] at h0
      have := aux_eq_lem_9973 (aux_sym_8036 _ fun h => by simpa using congrFun h 0) h0
      exact h_step_52434 (h_step_41183 ▸ Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.2 this)))
  have h_step_6360 : ∀ δ, aeval ![δ, 1] f.mvpolyDef_337 = 0 → δ ∈ E := fun δ h0 =>
    h_step_41183 ▸ Finset.mem_union_right _ (Multiset.mem_toFinset.2 (Polynomial.mem_roots'.2
      ⟨Polynomial.map_ne_zero hV, by
        rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap, aeval_eq_lem_45]; exact h0⟩))
  have aux_sym_5024 : ∀ j, (∀ e ∈ E, ¬ f.aevalDef_18 β j e) → (∀ e ∈ E, ¬ f.aevalDef_18 β (j + 1) e) →
      ∀ s : Finset (AlgebraicClosure F), (∀ a ∈ s, f.mvpolyAevalDef_30 β j a) →
        ∃ s' : Finset (AlgebraicClosure F), 2 * s.card ≤ s'.card ∧
          ∀ δ ∈ s', f.mvpolyAevalDef_30 β (j + 1) δ := fun j hj hj1 s hs =>
    f.finset_card_le_of_alg_hom_lem β hd hs
      (fun a ha => (h_step_52168 a fun h => hj a h (hs a ha).1).1)
      (fun a ha => (h_step_52168 a fun h => hj a h (hs a ha).1).2)
      (fun δ hδ h0 => hj1 δ (h_step_6360 δ h0) hδ)
  set aux_sym_8494 := (Finset.range (8 * d + 12)).filter
    fun j => x j 1 = 0 ∨ ∃ e ∈ E, f.aevalDef_18 β j e with h_step_21078
  clear_value aux_sym_8494
  have h_step_31260 : aux_sym_8494.card ≤ 2 * d + 2 := by
    have hsub : aux_sym_8494 ⊆ (Finset.range (8 * d + 12)).filter (fun j => x j 1 = 0) ∪
        E.biUnion fun e => (Finset.range (8 * d + 12)).filter fun j => f.aevalDef_18 β j e := by
      intro j hj
      obtain ⟨h_step_39101, h | ⟨e, he, h⟩⟩ := Finset.mem_filter.1 (h_step_21078 ▸ hj)
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨h_step_39101, h⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.2 ⟨e, he, Finset.mem_filter.2 ⟨h_step_39101, h⟩⟩)
    have h1 : ((Finset.range (8 * d + 12)).filter fun j => x j 1 = 0).card ≤ 1 :=
      Finset.card_le_one.2 fun i hi j hj =>
        hinf i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
    have h2 : (E.biUnion fun e =>
        (Finset.range (8 * d + 12)).filter fun j => f.aevalDef_18 β j e).card ≤ E.card :=
      by
      refine Finset.card_biUnion_le.trans ?_
      have hle : ∀ e ∈ E,
          ((Finset.range (8 * d + 12)).filter fun j => f.aevalDef_18 β j e).card ≤ 1 := by
        intro e _
        rw [Finset.card_le_one]
        intro i hi j hj
        exact f.aux_eq_lem_3086 β (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2
      calc _ ≤ ∑ _e ∈ E, 1 := Finset.sum_le_sum hle
        _ = E.card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨m, hm, h_step_8435⟩ : ∃ m < 2 * d + 3, ∀ j, 4 * m ≤ j → j < 4 * m + 4 → j ∉ aux_sym_8494 := by
    by_contra! h
    choose j hj1 hj2 h_step_13812 using h
    have hsub : Finset.range (2 * d + 3) ⊆ aux_sym_8494.image (· / 4) := fun m hm' => by
      rw [Finset.mem_range] at hm'
      exact Finset.mem_image.2 ⟨j m hm', h_step_13812 m hm', by have := hj1 m hm'; have := hj2 m hm'; omega⟩
    have := (Finset.card_le_card hsub).trans Finset.card_image_le
    rw [Finset.card_range] at this
    omega
  have h_step_6258 : ∀ j, 4 * m ≤ j → j < 4 * m + 4 →
      x j 1 ≠ 0 ∧ ∀ e ∈ E, ¬ f.aevalDef_18 β j e := fun j hj1 hj2 => by
    have h_step_39101 : j ∈ Finset.range (8 * d + 12) := Finset.mem_range.2 (by omega)
    exact ⟨fun h => h_step_8435 j hj1 hj2 (h_step_21078 ▸ Finset.mem_filter.2 ⟨h_step_39101, Or.inl h⟩),
      fun e he h => h_step_8435 j hj1 hj2 (h_step_21078 ▸ Finset.mem_filter.2 ⟨h_step_39101, Or.inr ⟨e, he, h⟩⟩)⟩
  set i := 4 * m with hi
  obtain ⟨hx1, aux_sym_6713⟩ := h_step_6258 i le_rfl (by omega)
  have g1 := (h_step_6258 (i + 1) (by omega) (by omega)).2
  have g2 := (h_step_6258 (i + 1 + 1) (by omega) (by omega)).2
  have aux_sym_8244 := (h_step_6258 (i + 1 + 1 + 1) (by omega) (by omega)).2
  obtain ⟨s₁, c₁, h₁⟩ := aux_sym_5024 i aux_sym_6713 g1 {x i 0 / x i 1} (by simpa using h_step_17290 i hx1)
  obtain ⟨s₂, c₂, h₂⟩ := aux_sym_5024 (i + 1) g1 g2 s₁ h₁
  obtain ⟨s₃, c₃, h₃⟩ := aux_sym_5024 (i + 1 + 1) g2 aux_sym_8244 s₂ h₂
  rw [Finset.card_singleton] at c₁
  exact ⟨i + 1 + 1 + 1, by omega, s₃, by omega, h₃⟩

end AuxNs1893

end AuxNs3019
