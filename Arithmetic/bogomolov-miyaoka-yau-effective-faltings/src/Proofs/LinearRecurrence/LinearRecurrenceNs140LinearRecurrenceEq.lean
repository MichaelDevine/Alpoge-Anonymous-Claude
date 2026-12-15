import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology Metric Polynomial

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {k d L : ℕ} {u₀ : Plane k d} {a : ℕ → ℝ} {β : ℕ → ℂ}

private lemma linear_recurrence_eq_lem_164 (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Icc (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone h
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone h
    linarith [hs.1, ht.2]

private lemma linear_recurrence_lt_lem_24 (h : ConvexMeasureNs98 u₀ L a β) {x y : ℝ} {t : ℕ} (hx : x ∈ Icc (a t) (a (t + 1)))
    (hreg : ¬MatrixLinearNs2330 u₀ x y) : t < L ∧ (⟨x, y⟩ : ℂ) = β t := by
  obtain ⟨s, hs, he⟩ := h.2.2 ⟨x, y⟩ (Or.inl hreg)
  have core_arithmetic_eq_of_has_deriv_lem_2 := h.2.1 s hs
  rw [← he] at core_arithmetic_eq_of_has_deriv_lem_2
  obtain rfl := linear_recurrence_eq_lem_164 h.1 core_arithmetic_eq_of_has_deriv_lem_2 hx
  exact ⟨hs, he⟩

private lemma linear_recurrence_prop_lem_106 (hP : CoreArithmeticStruct388) (hk : 0 < k) (h : ConvexMeasureNs98 u₀ L a β) {T : ℂ}
    (hT : ∀ t < L, T ≠ β t) : u₀.IsWittSubspaceNeZeroPred14 T := by
  obtain ⟨-, -, hu⟩ := hP k d hk
  obtain ⟨-, -, -, h_step_hyp_47926, -⟩ := hu u₀
  have hsep : (u₀.F T).Separable := by
    by_contra hs
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inl hs)
    exact hT t ht rfl
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ¬(coeff_le_lem_2 u₀.2).IsRoot T := by
    intro hr
    obtain ⟨t, ht, rfl⟩ := h.2.2 T (Or.inr hr)
    exact hT t ht rfl
  exact ⟨k, h_step_hyp_47926 T hsep, by rw [rootMultiplicity_eq_zero witt_subspace_prop_of_mvpoly_poly_lem_138, zero_add]⟩

private lemma card_eq_lem_368 (hO : IsCardEventuallyPred) (hk : 0 < k) (S : Frame k d) (h : ConvexMeasureNs98 u₀ L a β) {t : ℕ}
    (ht : t < L) : ConvexMeasureNs1540 u₀ (a t) (a (t + 1)) ((β t).im + 1) ∧
      u₀.IsCardEventuallyPred2 (β t) (Nat.card (Quot fun v w => S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w)) := by
  have core_arithmetic_eq_of_has_deriv_lem_2 := h.2.1 t ht
  have hab : a t ≤ a (t + 1) := (h.1 (Nat.lt_succ_self t)).le
  have core_arithmetic_eq_lem_15176 : ∀ y, MatrixLinearNs2330 u₀ (a t) y ∧ MatrixLinearNs2330 u₀ (a (t + 1)) y := by
    intro y
    constructor
    · by_contra hr
      have he : a t = (β t).re := by simpa using congrArg Complex.re (linear_recurrence_lt_lem_24 h ⟨le_rfl, hab⟩ hr).2
      linarith [core_arithmetic_eq_of_has_deriv_lem_2.1]
    · by_contra hr
      have he : a (t + 1) = (β t).re := by
        simpa using congrArg Complex.re (linear_recurrence_lt_lem_24 h ⟨hab, le_rfl⟩ hr).2
      linarith [core_arithmetic_eq_of_has_deriv_lem_2.2]
  have hadm : ∀ c, c ≠ (β t).im → ConvexMeasureNs1540 u₀ (a t) (a (t + 1)) c := by
    intro c hc
    refine ⟨hab, core_arithmetic_eq_lem_15176, fun x hx => ?_⟩
    by_contra hr
    exact hc (by simpa using congrArg Complex.im (linear_recurrence_lt_lem_24 h hx hr).2)
  obtain ⟨c, polynomial_rings_le_of_mvpoly_poly_lem_152, hc⟩ := ((S.low u₀).and (eventually_lt_atBot (β t).im)).exists
  have matrix_linear_le_lem_796 := hO k d S u₀ (a t) (a (t + 1)) c ((β t).im + 1) (β t) hk core_arithmetic_eq_of_has_deriv_lem_2 ⟨hc, by linarith⟩ (by
    intro x hx y hxy
    by_contra hr
    have he := (linear_recurrence_lt_lem_24 h hx hr).2
    have h1 : x = (β t).re := by simpa using congrArg Complex.re he
    have h2 : y = (β t).im := by simpa using congrArg Complex.im he
    rcases hxy with hxy | ⟨-, hy⟩
    · exact hxy h1
    · exact hy h2)
  rw [polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ (hadm c hc.ne), inv_one, mul_one] at matrix_linear_le_lem_796
  exact ⟨hadm _ (by linarith), matrix_linear_le_lem_796.1⟩

private lemma prod_eq_of_nat_deg_lem {n : ℕ} {p : ℂ[X]} (hm : p.Monic) (hn : p.natDegree = n) :
    ∃ y : Fin n → ℂ, p = ∏ i, (X - C (y i)) := by
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = p.roots := ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = n := by
    rw [← Multiset.coe_card, hl, IsAlgClosed.card_roots_eq_natDegree, hn]
  subst hlen
  refine ⟨fun i => l[i.1], ?_⟩
  have mvpoly_poly_coeff_eq_lem_106 := List.ofFn_getElem_eq_map l (fun a => X - C a)
  rw [← List.prod_ofFn, mvpoly_poly_coeff_eq_lem_106]
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree, ← hl]
  rw [Multiset.map_coe, Multiset.prod_coe]

private lemma card_eq_of_prod_lem {n : ℕ} {y y' z : Fin n → ℂ} {p q : ℂ[X]} {P : ℂ → Prop}
    [DecidablePred P] {c : ℂ} (hp : p = ∏ i, (X - C (y i))) (hq : q = ∏ i, (X - C (y' i)))
    (hz : q = ∏ i, (X - C (z i))) (hP : ∀ j, P (y' j) ↔ y j = c) :
    (Finset.univ.filter fun i => P (z i)).card = p.rootMultiplicity c := by
  classical
  have hroots : ∀ f : Fin n → ℂ, (∏ i, (X - C (f i))).roots = Finset.univ.val.map f := by
    intro f
    have : (∏ i, (X - C (f i))) = ((Finset.univ.val.map f).map fun a => X - C a).prod := by
      rw [Multiset.map_map]
      rfl
    rw [this, roots_multiset_prod_X_sub_C]
  have h1 : (Finset.univ.filter fun i => P (z i)).card = Multiset.countP P (Finset.univ.val.map z) := by
    rw [Multiset.countP_map]
    rfl
  have h2 : Multiset.countP P (Finset.univ.val.map y') = Multiset.count c (Finset.univ.val.map y) := by
    rw [Multiset.countP_map, Multiset.count_map]
    congr 1
    exact Multiset.filter_congr fun j _ => (hP j).trans eq_comm
  rw [h1, ← hroots z, ← hz, hq, hroots y', h2, ← hroots y, ← hp, count_roots]

private lemma linear_recurrence_eq_lem_562 {u : Plane k d} {T : ℂ} {m n : ℕ} (hm : u.IsCardEventuallyPred2 T m)
    (hn : u.IsCardEventuallyPred2 T n) : m = n := by
  obtain ⟨r, hr⟩ := (hm.and hn).exists
  exact hr.1.symm.trans hr.2

private lemma exp_le_lem_170 (h : ConvexMeasureNs98 u₀ L a β) : ∃ δ > 0,
    (∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) ∧ δ < 1 := by
    refine ((eventually_all_finset _).2 fun t ht => ?_).and ?_
    · have hb := h.2.1 t (Finset.mem_range.1 ht)
      filter_upwards [nhdsWithin_le_nhds
        ((eventually_lt_nhds (sub_pos.2 hb.1)).and (eventually_lt_nhds (sub_pos.2 hb.2)))] with δ hδ
      exact ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
    · exact nhdsWithin_le_nhds (eventually_lt_nhds one_pos)
  obtain ⟨δ, hδ, prop_fld_1244⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
  exact ⟨δ, prop_fld_1244, fun t ht => hδ.1 t (Finset.mem_range.2 ht), hδ.2⟩

theorem linear_recurrence_eq_lem_934 : IsCoreArithmeticEqPred388 := by
  intro h_step_hyp_3966 h_step_hyp_9902 h_step_hyp_51610 h_step_hyp_45444 h_step_hyp_19804 k d Q u₀ L a β h_eq_hyp_4572
  refine ⟨fun T hT => linear_recurrence_prop_lem_106 h_step_hyp_51610 Q.pos h_eq_hyp_4572 hT, ?_⟩
  obtain ⟨δ, hδ, h_ne_zero_hyp_1834, hδ1⟩ := exp_le_lem_170 h_eq_hyp_4572
  have hball : ∀ s < L, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a s) (a (s + 1)) ∧ w.im < (β s).im + 1 := by
    intro s hs w hw
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_le.1 (Complex.abs_re_le_norm (w - β s)))
    have h2 := (abs_le.1 (Complex.abs_im_le_norm (w - β s)))
    simp only [Complex.sub_re, Complex.sub_im] at h1 h2
    obtain ⟨polynomial_rings_lt_lem_106, matrix_linear_eq_lem_2406⟩ := h_ne_zero_hyp_1834 s hs
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
  obtain ⟨hmonic, IsPolyCoeffNatDegLePred6, -, -, h_step_hyp_47996⟩ := h_step_hyp_9902 (d + 2) u₀.2
  obtain ⟨y, hy⟩ := prod_eq_of_nat_deg_lem hmonic IsPolyCoeffNatDegLePred6
  have hcol := fun t (ht : t < L) => card_eq_lem_368 h_step_hyp_19804 Q.pos Q.S h_eq_hyp_4572 ht
  have hloc : ∀ᶠ u in 𝓝 u₀, ∀ t ∈ Finset.range L, ConvexMeasureNs1540 u (a t) (a (t + 1)) ((β t).im + 1) ∧
      Q.S.M u (a t) (a (t + 1)) ((β t).im + 1) = Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) :=
    (eventually_all_finset _).2 fun t ht =>
      (h_step_hyp_45444 k (d + 2) Q.S u₀ _ _ _ Q.pos (hcol t (Finset.mem_range.1 ht)).1).2.2
  refine ⟨_, ((continuous_snd.tendsto u₀).eventually (h_step_hyp_47996 y hy δ hδ)).and hloc, fun u hu => ?_⟩
  obtain ⟨⟨y', hy', hyy'⟩, hM⟩ := hu
  classical
  set z := Q.R.y u.poly_deriv_ne_zero_lem
  have h_step_hyp_57614 : coeff_le_lem_2 u.1.2 = ∏ i, (X - C (z i)) := Q.R.prod u.poly_deriv_ne_zero_lem
  have h_eq_hyp_9130 : ∀ j, ∃ s < L, y j = β s := fun j => h_eq_hyp_4572.2.2 _ (Or.inr (by
    rw [hy, IsRoot, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)))
  have h_step_hyp_8950 : ∀ i, ∃ j, z i = y' j := by
    intro i
    have hr : (∏ j, (X - C (y' j))).IsRoot (z i) := by
      rw [← hy', h_step_hyp_57614, IsRoot, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    rw [IsRoot, eval_prod, Finset.prod_eq_zero_iff] at hr
    obtain ⟨j, -, hj⟩ := hr
    exact ⟨j, by simpa [sub_eq_zero] using hj⟩
  have h_exists_hyp_72 : ∀ j, ∃ s < L, y j = β s ∧ y' j ∈ ball (β s) δ := by
    intro j
    obtain ⟨s, hs, core_arithmetic_eq_lem_9086⟩ := h_eq_hyp_9130 j
    refine ⟨s, hs, core_arithmetic_eq_lem_9086, ?_⟩
    rw [mem_ball, dist_eq_norm, ← core_arithmetic_eq_lem_9086]
    exact (norm_le_pi_norm (y' - y) j).trans_lt hyy'
  have huniq : ∀ s < L, ∀ t, ∀ w ∈ ball (β s) δ, w.re ∈ Ioo (a t) (a (t + 1)) → s = t := by
    intro s hs t w hw hwt
    exact (linear_recurrence_eq_lem_164 h_eq_hyp_4572.1 hwt (Ioo_subset_Icc_self (hball s hs w hw).1)).symm
  have h_step_hyp_25288 : ∀ i, ∃ s, s < L ∧ z i ∈ ball (β s) δ := by
    intro i
    obtain ⟨j, hj⟩ := h_step_hyp_8950 i
    obtain ⟨s, hs, -, hb⟩ := h_exists_hyp_72 j
    exact ⟨s, hs, hj ▸ hb⟩
  choose col h_step_hyp_34518 h_step_hyp_62814 using h_step_hyp_25288
  have h_lt_hyp_546 : ∀ t < L, ∀ i, col i = t ↔ z i ∈ ball (β t) δ := by
    intro t ht i
    constructor
    · rintro rfl
      exact h_step_hyp_62814 i
    · intro hb
      exact huniq _ (h_step_hyp_34518 i) t _ (h_step_hyp_62814 i) (hball t ht _ hb).1
  have hS : ∀ t < L, (Finset.univ.filter fun i => col i = t) =
      Q.R.at u {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < (β t).im + 1} := by
    intro t ht
    ext i
    simp only [ArtinGaloisNs14.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      exact hball _ (h_step_hyp_34518 i) _ (h_step_hyp_62814 i)
    · rintro ⟨h1, -⟩
      exact huniq _ (h_step_hyp_34518 i) t _ (h_step_hyp_62814 i) h1
  refine ⟨col, ⟨fun i j hij => ?_, fun i => ⟨h_step_hyp_34518 i, (hball _ (h_step_hyp_34518 i) _ (h_step_hyp_62814 i)).1⟩⟩, fun t ht => ?_⟩
  · by_contra hlt'
    have hlt := not_le.1 hlt'
    have hle := (Q.R.sorted u.poly_deriv_ne_zero_lem).monotone hij
    rw [Prod.Lex.toLex_le_toLex] at hle
    have core_arithmetic_eq_of_has_deriv_lem_2 : (z i).re ≤ (z j).re := by
      rcases hle with hle | ⟨hle, -⟩
      · exact hle.le
      · exact hle.le
    have hi := (hball _ (h_step_hyp_34518 i) _ (h_step_hyp_62814 i)).1
    have hj := (hball _ (h_step_hyp_34518 j) _ (h_step_hyp_62814 j)).1
    have : a (col j + 1) ≤ a (col i) := h_eq_hyp_4572.1.monotone hlt
    linarith [hi.1, hj.2]
  have hcard : (Finset.univ.filter fun i => col i = t).card = (coeff_le_lem_2 u₀.2).rootMultiplicity (β t) := by
    rw [Finset.filter_congr fun i _ => h_lt_hyp_546 t ht i]
    refine card_eq_of_prod_lem (P := (· ∈ ball (β t) δ)) hy hy' h_step_hyp_57614 fun j => ?_
    obtain ⟨s, hs, core_arithmetic_eq_lem_9086, hb⟩ := h_exists_hyp_72 j
    constructor
    · intro h_step_hyp_17044
      obtain rfl := huniq s hs t _ hb (hball t ht _ h_step_hyp_17044).1
      exact core_arithmetic_eq_lem_9086
    · intro h_step_hyp_17044
      rw [← h_step_hyp_17044, core_arithmetic_eq_lem_9086]
      exact hb
  have hrel : (fun v w => Q.S.M u₀ (a t) (a (t + 1)) ((β t).im + 1) v = w) =
      fun v w => combinatoricsGraphDef_16 (Q.ε u) v (coreArithmeticDef_36 (Finset.univ.filter fun i => col i = t)) = w := by
    funext v w
    obtain ⟨hA, h_exp_hyp_50⟩ := hM t (Finset.mem_range.2 ht)
    rw [← h_exp_hyp_50, (Q.edges u).2.2 _ _ _ v hA, hS t ht]
  have h_step_hyp_47926 : u₀.IsCardEventuallyPred2 (β t) (cardDef_74 (Q.ε u) (Finset.univ.filter fun i => col i = t)) := by
    unfold cardDef_74
    rw [← hrel]
    exact (hcol t ht).2
  refine ⟨hcard, h_step_hyp_47926, ?_⟩
  rw [← h_step_hyp_3966.val_fld_3850 d (Fin k) (Q.ε u) _ (Q.edges u).1.1, Fintype.card_fin, hcard]
  constructor
  · rintro ⟨n, hn, hnk⟩
    rwa [linear_recurrence_eq_lem_562 h_step_hyp_47926 hn]
  · intro hk
    exact ⟨_, h_step_hyp_47926, hk⟩

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
