import Proofs.CoreArithmetic.CombinatoricsGraphPairNsCurves
import Proofs.LinearRecurrence.LinearRecurrenceNs144NatDegLt
import Proofs.CombinatoricsGraph.CombinatoricsGraphFrameNFrameProdEqNat

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
open Arithmetic2.MilnorWood.Order Arithmetic2.MilnorWood.CoreArithmeticNs52 Arithmetic2.MilnorWood.LinearRecurrenceNs140 Complex CombinatoricsGraphFrameNs

variable {k d n : ℕ}


private lemma abs_exists_lem_508 {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs mvpoly_poly_supp_mem_lem_114 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, mvpoly_poly_supp_mem_lem_114⟩

private lemma linear_recurrence_eq_lem_700 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    coreArithmeticDef_36 (insert i P) = coreArithmeticDef_36 P * gen i := by
  have key : ∀ l : List (Fin D), l.Pairwise (· < ·) → i ∈ l →
      l.filter (· ∈ insert i P) = l.filter (· ∈ P) ++ [i] := by
    intro l hl hi
    induction l with
    | nil => simp at hi
    | cons a l ih =>
      rw [List.pairwise_cons] at hl
      rcases List.mem_cons.1 hi with rfl | hi'
      · have h1 : l.filter (· ∈ insert i P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [Finset.mem_insert, decide_eq_true_eq, not_or]
          exact ⟨this.ne', fun h => absurd (hP x h) (not_lt.2 this.le)⟩
        have h2 : l.filter (· ∈ P) = [] := List.filter_eq_nil_iff.2 fun x hx => by
          have := hl.1 x hx
          simp only [decide_eq_true_eq]
          exact fun h => absurd (hP x h) (not_lt.2 this.le)
        have h3 : i ∉ P := fun h => lt_irrefl _ (hP i h)
        rw [List.filter_cons, List.filter_cons, h1, h2]
        simp [h3]
      · have hai : a ≠ i := (hl.1 i hi').ne
        rw [List.filter_cons, List.filter_cons, ih hl.2 hi']
        by_cases ha : a ∈ P <;> simp [ha, hai]
  simp only [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma linear_recurrence_prop_of_separable_lem_4 (hW : IsCombinatoricsGraphMemPred) (matrix_eq_zero_lem_168 : IsContAbsLtPred) (hP : CoreArithmeticStruct388) (Q : LinearRecurrenceNs108 k d n)
    (u : ConvexMeasureNs1206 k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (h_step_hyp_47996 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (h_mem_hyp_2430 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (matrix_lt_lem (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have h_eq_hyp_4720 := ((matrix_eq_zero_lem_168 k d n Q).2 u).2.2
  have h_eq_hyp_3342 := hW (d + n) (Fin k) (Q.ε' u)
  have h_step_hyp_9772 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have h_step_hyp_7518 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, MatrixLinearNs2330 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : ConvexMeasureNs1540 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (h_step_hyp_9772 hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (h_step_hyp_7518 hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → coreArithmeticDef_36 S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := h_mem_hyp_2430 q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (h_step_hyp_7518 hb).1
        linarith
      subst this
      simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
    ext v
    rw [h_eq_hyp_4720 _ _ _ v hadm, key _ fun q hq => by simpa using hq, (h_eq_hyp_3342 v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set wittSubspaceDef_116 : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with h_step_hyp_32108
  have h_finite_hyp_36 : wittSubspaceDef_116.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, val_fld_2332⟩ := abs_exists_lem_508 (h_finite_hyp_36.image Complex.re) c
  obtain ⟨η, hη, h_step_hyp_27264⟩ := abs_exists_lem_508 (h_finite_hyp_36.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with prop_fld_1140
  set η' := min (η / 2) (r / 8) with val_fld_128
  have val_fld_4130 : 0 < δ' := lt_min (by linarith) (by linarith)
  have h_lt_hyp_1718 : 0 < η' := lt_min (by linarith) (by linarith)
  have h_le_hyp_926 : δ' ≤ δ / 2 := min_le_left _ _
  have h_le_hyp_4360 : δ' ≤ r / 8 := min_le_right _ _
  have h_step_hyp_32118 : η' ≤ η / 2 := min_le_left _ _
  have h_le_hyp_7822 : η' ≤ r / 8 := min_le_right _ _
  have h_step_hyp_11546 := h_step_hyp_9772 hp
  have h_eq_hyp_9668 := h_step_hyp_7518 hp
  have h_abs_lt_hyp_32 : ∀ T ∈ wittSubspaceDef_116, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra coeff_ne_zero_of_val_lem
    have := val_fld_2332 _ ⟨T, hT, rfl⟩ coeff_ne_zero_of_val_lem
    linarith
  have h_abs_lt_hyp_18 : ∀ T ∈ wittSubspaceDef_116, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra coeff_ne_zero_of_val_lem
    have := h_step_hyp_27264 _ ⟨T, hT, rfl⟩ coeff_ne_zero_of_val_lem
    linarith
  have h_step_hyp_45128 : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, MatrixLinearNs2330 u.1.1 x τ := by
    intro x hxc h_lt_hyp_698 τ
    by_contra hT
    exact hxc (h_abs_lt_hyp_32 ⟨x, τ⟩ (Or.inl hT) h_lt_hyp_698)
  have hadm : ∀ h, h ≠ e → |h - e| < η → ConvexMeasureNs1540 u.1.1 (c - δ') (c + δ') h := by
    intro h h_le_hyp_12652 h_le_hyp_5580
    refine ⟨by linarith, fun τ => ⟨h_step_hyp_45128 _ (by linarith) ?_ τ, h_step_hyp_45128 _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos val_fld_4130]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos val_fld_4130]; linarith
    · by_contra hT
      exact h_le_hyp_12652 (h_abs_lt_hyp_18 ⟨x, h⟩ (Or.inl hT) h_le_hyp_5580)
  have h_ne_zero_hyp_1368 : ConvexMeasureNs1540 u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos h_lt_hyp_1718]; linarith)
  have hA1 : ConvexMeasureNs1540 u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos h_lt_hyp_1718]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => h_abs_lt_hyp_32 _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      coreArithmeticDef_36 S₁ = coreArithmeticDef_36 S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q polynomial_rings_eq_lem_774, by simp only; linarith⟩)
    have h_mem_hyp_2722 : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩
        by_cases h_step_hyp_14030 : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q polynomial_rings_eq_lem_774) h_step_hyp_14030))
        · refine Or.inr ⟨polynomial_rings_eq_lem_774, ?_⟩
          by_contra IsSumExistsPred28
          have h3 := h_step_hyp_27264 _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ h_step_hyp_14030
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨polynomial_rings_eq_lem_774, norm_le_lem_540⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨polynomial_rings_eq_lem_774, by linarith⟩
    rw [h_mem_hyp_2722, linear_recurrence_eq_lem_700 hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      matrix_lt_lem (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [h_eq_hyp_4720 _ _ _ v hA1, h_eq_hyp_4720 _ _ _ v h_ne_zero_hyp_1368, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((h_eq_hyp_3342 v).2.2.2.2 _).1 _).1, ((h_eq_hyp_3342 _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := combinatorics_graph_prop_of_separable_lem Q.S u.1.1 hr hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := combinatorics_graph_prop_of_separable_lem Q.S u.1.1 hr hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 hx hx' h_ne_zero_hyp_1368
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma submodule_card_eq_lem {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma matrix_norm_lt_of_cont_compact_lem {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (core_arithmetic_eq_of_has_deriv_lem_2 : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := core_arithmetic_eq_of_has_deriv_lem_2 t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (matrix_linear_eq_of_mvpoly_poly_lem_12.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma abs_le_lem_1478 (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma abs_le_lem_1704 (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma cont_eq_lem_316 {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : coreArithmeticDef_36 S = 1 := by
  subst h
  simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]

private lemma linear_recurrence_eq_of_cont_lem (i : Fin n) :
    Continuous fun w : LinearRecurrenceNs90 k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [LinearRecurrenceNs144.linear_recurrence_prop_of_sum_lem_2]
  fun_prop

private lemma linear_recurrence_eventually_lem_8 (core_arithmetic_eq_lem_7248 : Curves) (matrix_eq_zero_lem_168 : IsContAbsLtPred) (Q : LinearRecurrenceNs108 k d n)
    {u₀ : LinearRecurrenceNs90 k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_eq_hyp_4572 : ConvexMeasureNs98 u₀.1 L a β)
    (matrix_linear_exists_lem_288 : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (h_ne_zero_hyp_1834 : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : ConvexMeasureNs1206 k (d + 2) n), u.1 = w → ∀ col i i',
      IsMonoLtPred (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ core_arithmetic_prop_lem_12 {p | col p = t}, combinatoricsGraphDef_16 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : CoreArithmeticStruct388 := core_arithmetic_eq_lem_7248.val_fld_6602
  have hW : IsCombinatoricsGraphMemPred := core_arithmetic_eq_lem_7248.core_arithmetic_eq_lem_6780.sum_eq_lem_1714
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with h_step_hyp_50862
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := card_dvd_lem hfin
  have hroots := combinatorics_graph_exists_lem_114 core_arithmetic_eq_lem_7248.val_fld_896 hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have h_le_hyp_6102 : r ≤ r₁ := min_le_left _ _
  have h_eq_hyp_1956 : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have h_lt_hyp_932 : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h_lt_hyp_1234 : ε₀ ≤ ρ := min_le_right _ _
  have CoreArithmeticNs3744 : ∀ᶠ w : LinearRecurrenceNs90 k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : LinearRecurrenceNs90 k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (separable_mem_lem_2 hP hk h_eq_hyp_4572 t (by linarith))
  have PolynomialRingsNs606 : ∀ᶠ w : LinearRecurrenceNs90 k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ h_lt_hyp_932)).mono fun w hw => mem_ball.1 hw
  have CoreArithmeticNs2568 : ∀ᶠ w : LinearRecurrenceNs90 k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have h_deriv_hyp_28 : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((linear_recurrence_eq_of_cont_lem (k := k) (d := d + 2) i).continuousAt.eventually_ne h_deriv_hyp_28).mono
        fun w hw hr => absurd hr hw
  filter_upwards [CoreArithmeticNs3744, E2, PolynomialRingsNs606, CoreArithmeticNs2568] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v core_arithmetic_eq_lem_15176 g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := h_ne_zero_hyp_1834 t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have h_step_hyp_1004 : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ core_arithmetic_eq_of_has_deriv_lem_2
    obtain ⟨s, hs, artin_galois_eq_lem_7136⟩ := matrix_linear_exists_lem_288 i₀
    have core_arithmetic_eq_lem_3242 := abs_le_lem_1478 (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := h_ne_zero_hyp_1834 s hs
    rw [artin_galois_eq_lem_7136] at core_arithmetic_eq_lem_3242
    have core_arithmetic_prop_lem_2620 : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [artin_galois_eq_lem_7136] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt core_arithmetic_eq_lem_3242 (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at core_arithmetic_eq_of_has_deriv_lem_2
    have hst : s = t := submodule_card_eq_lem h_eq_hyp_4572.1 core_arithmetic_prop_lem_2620 core_arithmetic_eq_of_has_deriv_lem_2
    rw [hst] at artin_galois_eq_lem_7136
    refine ⟨artin_galois_eq_lem_7136, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [artin_galois_eq_lem_7136] at this
    exact lt_of_lt_of_le this hε₁

  have h_mem_hyp_2430 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p core_arithmetic_eq_of_has_deriv_lem_2
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at core_arithmetic_eq_of_has_deriv_lem_2 ⊢
      by_contra hb
      exact (Q.edges u.polynomial_rings_mem_of_has_deriv_deriv_lem).2.1 i₀ (h2 _ (Ioo_subset_Icc_self core_arithmetic_eq_of_has_deriv_lem_2) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (h_step_hyp_1004 i₀ core_arithmetic_eq_of_has_deriv_lem_2).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have h_step_hyp_22722 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => h_mem_hyp_2430 p (hsq _ hp)
  have h_step_hyp_47996 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball h_le_hyp_6102 hT)) Y hY
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, MatrixLinearNs2330 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : ConvexMeasureNs1540 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := abs_le_lem_1478 ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := abs_le_lem_1704 ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((matrix_eq_zero_lem_168 k d n Q).2 u).2.2 _ _ _ v hadm, cont_eq_lem_316 _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := h_step_hyp_22722 p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := abs_le_lem_1704 (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ core_arithmetic_prop_lem_12 ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (combinatoricsGraphDef_16 (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine linear_recurrence_prop_of_separable_lem_4 hW matrix_eq_zero_lem_168 hP Q u hr0 hsep hreg h_step_hyp_47996 h_step_hyp_22722 p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply h_mem_hyp_2430
      have := (hcol.2 p).2
      rwa [hcp] at this
    | one =>
      intro j z hz
      rw [(hW (d + n) (Fin k) (Q.ε' u) j).2.1]
    | mul x y _ _ hx hy =>
      intro j z hz
      rw [(((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x).1 y).1, hy _ _ hz, hx _ _ hz]
    | inv x _ hx =>
      intro j z hz
      have e : combinatoricsGraphDef_16 (Q.ε' u) (combinatoricsGraphDef_16 (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (combinatoricsGraphDef_16 (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, IsIdealIffPred14, h_eq_hyp_7176, h_step_hyp_32868⟩ := (Q.point u i)
  obtain ⟨-, h_step_hyp_60982, h_step_hyp_34820, h_step_hyp_56122⟩ := (Q.point u i')
  have h_mem_hyp_66 : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have h_mem_hyp_3352 : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, matrix_linear_eq_lem_7622⟩ := h_step_hyp_1004 i h_mem_hyp_66
  obtain ⟨h_step_hyp_40334, h_eq_hyp_3234⟩ := h_step_hyp_1004 i' h_mem_hyp_3352
  have hv' : v = IsIdealIffPred14 := by
    rw [h_step_hyp_32868] at core_arithmetic_eq_lem_15176
    simpa using core_arithmetic_eq_lem_15176
  have hd' : combinatoricsGraphDef_16 (Q.ε' u) v g = h_step_hyp_60982 := by
    rw [h_step_hyp_56122] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have h_step_hyp_45554 : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [h_step_hyp_40334] at this
  have r1 := combinatorics_graph_prop_of_separable_lem_2 Q.S u.1.1 hk hr0 hP hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 matrix_linear_eq_lem_7622 h_eq_hyp_7176 hPi
    ((hsnd i).trans_le h_lt_hyp_1234)
  have r2 := combinatorics_graph_prop_of_separable_lem_2 Q.S u.1.1 hk hr0 hP hsep hreg h_step_hyp_47996 polynomial_rings_le_of_mvpoly_poly_lem_152 h_eq_hyp_3234 h_step_hyp_34820 h_step_hyp_45554
    ((hsnd i').trans_le h_lt_hyp_1234)
  have matrix_linear_le_lem_238 := (hsub g hg IsIdealIffPred14 _ hPi).2 r1
  rw [← hv', hd'] at matrix_linear_le_lem_238
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra coeff_ne_zero_of_val_lem
    have h5 := hsep _ _ hPi h_step_hyp_45554 coeff_ne_zero_of_val_lem
    have core_arithmetic_eq_lem_23628 := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y h_step_hyp_60982 (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans h_step_hyp_40334.symm) hz

theorem linear_recurrence_eq_lem_552 : IsCoreArithmeticEqPred1852 := by
  intro core_arithmetic_eq_lem_7248 _ matrix_eq_zero_lem_168 _ k d n Q u₀ L a β h_le_hyp_14950
  obtain ⟨h_eq_hyp_4572, matrix_linear_exists_lem_288⟩ := h_le_hyp_14950
  obtain ⟨δ, hδ, h_ne_zero_hyp_1834⟩ := matrix_norm_lt_of_cont_compact_lem h_eq_hyp_4572.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    linear_recurrence_eventually_lem_8 core_arithmetic_eq_lem_7248 matrix_eq_zero_lem_168 Q h_eq_hyp_4572 matrix_linear_exists_lem_288 hδ h_ne_zero_hyp_1834 (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v core_arithmetic_eq_lem_15176 g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v core_arithmetic_eq_lem_15176 g hg hd

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.CombinatoricsGraphPairNs
