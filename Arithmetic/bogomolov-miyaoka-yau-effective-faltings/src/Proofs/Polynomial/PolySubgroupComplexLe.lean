import Proofs.General.AuxDefs29
import Proofs.Polynomial.PolySubmoduleComplexEq
import Proofs.Polynomial.PolyComplexEventuallyEq5

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102 aux_sym_5167.aux_sym_7962.AuxNs5779 Complex PolyComplexNs11

variable {k d n : ℕ}


private lemma aux_le_lem_9691 {E : Set ℝ} (hE : E.Finite) (c : ℝ) :
    ∃ δ > 0, ∀ s ∈ E, s ≠ c → δ ≤ |s - c| := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (hE.sdiff (t := {c})).isClosed.isOpen_compl c
    (fun hc => hc.2 rfl)
  refine ⟨δ, hδ, fun s hs aux_sym_9897 => ?_⟩
  by_contra hlt
  exact hball (show s ∈ ball c δ by rw [mem_ball, Real.dist_eq]; exact lt_of_not_ge hlt) ⟨hs, aux_sym_9897⟩

private lemma eq_of_finset_lem_299 {D : ℕ} {P : Finset (Fin D)} {i : Fin D} (hP : ∀ j ∈ P, j < i) :
    aux_sym_160 (insert i P) = aux_sym_160 P * gen i := by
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
  simp only [aux_sym_160, aux_sym_133]
  rw [key _ (List.pairwise_lt_finRange D) (List.mem_finRange i)]
  simp

private lemma dist_iff_of_complex_lem (hW : cardDef_3) (aux_sym_5952 : continuousDef_26) (hP : aux_decl_857) (Q : AuxNs4706 k d n)
    (u : AuxNs3805 k (d + 2) n) {β₀ : ℂ} {r ρ : ℝ} {P : ℂ → Prop} (hr : 0 < r)
    (hsep : ∀ z z', P z → P z' → z ≠ z' → 3 * ρ ≤ dist z z')
    (hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable)
    (h_step_42453 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ)
    (h_step_31441 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4))
    (p : Fin (d + n + 2)) (hp : Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4)) (j : Fin k) {z : ℂ} (hz : P z) :
    dist (Q.S.Y (aux_sym_159 (Q.ε' u p) j) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
      dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ := by
  classical
  have hk : 0 < k := Q.pos
  have h_step_27324 := ((aux_sym_5952 k d n Q).2 u).2.2
  have h_step_18992 := hW (d + n) (Fin k) (Q.ε' u)
  have h_step_8594 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.re - β₀.re ∧ T.re - β₀.re < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_re_le_norm (T - β₀)) h)
  have h_step_6594 : ∀ {T : ℂ} {s : ℝ}, T ∈ ball β₀ s → -s < T.im - β₀.im ∧ T.im - β₀.im < s := by
    intro T s h
    rw [mem_ball, Complex.dist_eq] at h
    exact abs_lt.1 (lt_of_le_of_lt (by simpa using Complex.abs_im_le_norm (T - β₀)) h)
  have aux_sym_8976 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, aux_sym_8954 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hAx hxB hxl
    have hadm : aux_sym_7570 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hAx, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by simp only; linarith⟩ fun hm => ?_
        have := (h_step_8594 hm).1
        simp only at this
        linarith
      · refine hreg _ ⟨hx'.1, le_trans hx'.2 hxB⟩ fun hm => ?_
        have := (h_step_6594 hm).1
        simp only at this
        linarith
    have key : ∀ S : Finset (Fin (d + n + 2)), (∀ q ∈ S, (Q.R'.y (Q.all u) q).re ∈
        Ioo (β₀.re - r / 2) x ∧ (Q.R'.y (Q.all u) q).im < β₀.im - r / 2) → aux_sym_160 S = 1 := by
      intro S hS
      have : S = ∅ := Finset.eq_empty_of_forall_notMem fun q hq => by
        obtain ⟨h1, h2⟩ := hS q hq
        have hb := h_step_31441 q ⟨h1.1.le, by linarith [h1.2]⟩
        have := (h_step_6594 hb).1
        linarith
      subst this
      simp [aux_sym_160, aux_sym_133]
    ext v
    rw [h_step_27324 _ _ _ v hadm, key _ fun q hq => by simpa using hq, (h_step_18992 v).2.1]
    rfl
  have hfin : {T | ¬(u.1.1.F T).Separable}.Finite := ((hP k (d + 2) hk).2.2 u.1.1).2.1
  set aux_sym_990 : Set ℂ := {T | ¬(u.1.1.F T).Separable} ∪ range (Q.R'.y (Q.all u)) with h_step_28320
  have h_step_10042 : aux_sym_990.Finite := hfin.union (finite_range _)
  set c := (Q.R'.y (Q.all u) p).re with hc
  set e := (Q.R'.y (Q.all u) p).im with he
  obtain ⟨δ, hδ, aux_sym_3898⟩ := aux_le_lem_9691 (h_step_10042.image Complex.re) c
  obtain ⟨η, hη, h_step_24109⟩ := aux_le_lem_9691 (h_step_10042.image Complex.im) e
  set δ' := min (δ / 2) (r / 8) with aux_sym_5513
  set η' := min (η / 2) (r / 8) with aux_sym_600
  have aux_sym_6898 : 0 < δ' := lt_min (by linarith) (by linarith)
  have h_step_41216 : 0 < η' := lt_min (by linarith) (by linarith)
  have h_step_3300 : δ' ≤ δ / 2 := min_le_left _ _
  have h_step_15964 : δ' ≤ r / 8 := min_le_right _ _
  have h_step_28327 : η' ≤ η / 2 := min_le_left _ _
  have h_step_27975 : η' ≤ r / 8 := min_le_right _ _
  have h_step_10142 := h_step_8594 hp
  have h_step_55216 := h_step_6594 hp
  have h_step_49306 : ∀ T ∈ aux_sym_990, |T.re - c| < δ → T.re = c := by
    intro T hT hlt
    by_contra aux_sym_8036
    have := aux_sym_3898 _ ⟨T, hT, rfl⟩ aux_sym_8036
    linarith
  have h_step_22854 : ∀ T ∈ aux_sym_990, |T.im - e| < η → T.im = e := by
    intro T hT hlt
    by_contra aux_sym_8036
    have := h_step_24109 _ ⟨T, hT, rfl⟩ aux_sym_8036
    linarith
  have h_step_39849 : ∀ x, x ≠ c → |x - c| < δ → ∀ τ, aux_sym_8954 u.1.1 x τ := by
    intro x hxc h_step_17883 τ
    by_contra hT
    exact hxc (h_step_49306 ⟨x, τ⟩ (Or.inl hT) h_step_17883)
  have hadm : ∀ h, h ≠ e → |h - e| < η → aux_sym_7570 u.1.1 (c - δ') (c + δ') h := by
    intro h h_step_45416 h_step_20048
    refine ⟨by linarith, fun τ => ⟨h_step_39849 _ (by linarith) ?_ τ, h_step_39849 _ (by linarith) ?_ τ⟩, fun x _ => ?_⟩
    · rw [show c - δ' - c = -δ' by ring, abs_neg, abs_of_pos aux_sym_6898]; linarith
    · rw [show c + δ' - c = δ' by ring, abs_of_pos aux_sym_6898]; linarith
    · by_contra hT
      exact h_step_45416 (h_step_22854 ⟨x, h⟩ (Or.inl hT) h_step_20048)
  have h_step_37854 : aux_sym_7570 u.1.1 (c - δ') (c + δ') (e - η') :=
    hadm _ (by linarith) (by rw [show e - η' - e = -η' by ring, abs_neg, abs_of_pos h_step_41216]; linarith)
  have hA1 : aux_sym_7570 u.1.1 (c - δ') (c + δ') (e + η') :=
    hadm _ (by linarith) (by rw [show e + η' - e = η' by ring, abs_of_pos h_step_41216]; linarith)
  have hinj : Function.Injective (Q.R'.y (Q.all u)) := fun q q' h =>
    (Q.R'.sorted (Q.all u)).injective (by simp only [h])
  have hcol : ∀ q, (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') → (Q.R'.y (Q.all u) q).re = c :=
    fun q hq => h_step_49306 _ (Or.inr ⟨q, rfl⟩) (abs_sub_lt_iff.2 ⟨by linarith [hq.2], by linarith [hq.1]⟩)
  have hsplit : ∀ S₁ S₀ : Finset (Fin (d + n + 2)),
      (∀ q, q ∈ S₁ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e + η') →
      (∀ q, q ∈ S₀ ↔ (Q.R'.y (Q.all u) q).re ∈ Ioo (c - δ') (c + δ') ∧ (Q.R'.y (Q.all u) q).im < e - η') →
      aux_sym_160 S₁ = aux_sym_160 S₀ * gen p := by
    intro S₁ S₀ h1 h0
    have hlt : ∀ q ∈ S₀, q < p := by
      intro q hq
      obtain ⟨aux_sym_1386, aux_sym_5010⟩ := (h0 q).1 hq
      apply (Q.R'.sorted (Q.all u)).lt_iff_lt.1
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨hcol q aux_sym_1386, by simp only; linarith⟩)
    have h_step_35346 : S₁ = insert p S₀ := by
      ext q
      rw [Finset.mem_insert, h1, h0]
      constructor
      · rintro ⟨aux_sym_1386, aux_sym_5010⟩
        by_cases h_step_12378 : (Q.R'.y (Q.all u) q).im = e
        · exact Or.inl (hinj (Complex.ext (hcol q aux_sym_1386) h_step_12378))
        · refine Or.inr ⟨aux_sym_1386, ?_⟩
          by_contra aux_sym_1561
          have h3 := h_step_24109 _ ⟨_, Or.inr ⟨q, rfl⟩, rfl⟩ h_step_12378
          have h4 : |(Q.R'.y (Q.all u) q).im - e| < η := abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩
          linarith
      · rintro (rfl | ⟨aux_sym_1386, aux_sym_5010⟩)
        · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
        · exact ⟨aux_sym_1386, by linarith⟩
    rw [h_step_35346, eq_of_finset_lem_299 hlt]
  have hM : ∀ v, Q.S.M u.1.1 (c - δ') (c + δ') (e + η') v =
      aux_sym_159 (Q.ε' u p) (Q.S.M u.1.1 (c - δ') (c + δ') (e - η') v) := by
    intro v
    rw [h_step_27324 _ _ _ v hA1, h_step_27324 _ _ _ v h_step_37854, hsplit _ _ (fun q => ?_) (fun q => ?_),
      (((h_step_18992 v).2.2.2.2 _).1 _).1, ((h_step_18992 _).2.2.2.1 p).1]
    · simp
    · simp
  have hx : β₀.re - r / 2 ≤ c - δ' := by linarith
  have hx' : c + δ' ≤ β₀.re + r / 2 := by linarith
  have e1 := dist_iff_of_complex_lem_2 Q.S u.1.1 hr hsep hreg h_step_42453 aux_sym_8976 hx hx' hA1
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  have e0 := dist_iff_of_complex_lem_2 Q.S u.1.1 hr hsep hreg h_step_42453 aux_sym_8976 hx hx' h_step_37854
    ⟨by linarith, by linarith⟩ ((Q.S.M u.1.1 (c - δ') (c + δ') (e - η')).symm j) hz
  rw [hM, Equiv.apply_symm_apply] at e1
  rw [Equiv.apply_symm_apply] at e0
  exact e1.trans e0.symm

private lemma aux_eq_lem_13513 {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {s t : ℕ} (hs : x ∈ Ioo (a s) (a (s + 1)))
    (ht : x ∈ Ioo (a t) (a (t + 1))) : s = t := by
  rcases lt_trichotomy s t with h | h | h
  · have : a (s + 1) ≤ a t := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.2, ht.1]
  · exact h
  · have : a (t + 1) ≤ a s := ha.monotone (Nat.succ_le_of_lt h)
    linarith [hs.1, ht.2]

private lemma lt_of_complex_lem_6 {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (aux_sym_8919 : ∀ t < L, (β t).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ δ > 0, ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
  have aux_sym_398 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ t ∈ Finset.range L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1) := by
    refine (eventually_all_finset _).2 fun t ht => ?_
    have h := aux_sym_8919 t (Finset.mem_range.1 ht)
    have hm : (0 : ℝ) < min ((β t).re - a t) (a (t + 1) - (β t).re) := lt_min (by linarith [h.1]) (by linarith [h.2])
    filter_upwards [Ioo_mem_nhdsGT hm] with δ hδ
    exact ⟨by linarith [hδ.2, min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)],
      by linarith [hδ.2, min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]⟩
  obtain ⟨δ, h1, h2⟩ := (aux_sym_398.and self_mem_nhdsWithin).exists
  exact ⟨δ, h2, fun t ht => h1 t (Finset.mem_range.2 ht)⟩

private lemma dist_le_of_complex_lem_2 (T β : ℂ) : |T.re - β.re| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_re]
  exact Complex.abs_re_le_norm _

private lemma dist_le_of_complex_lem_4 (T β : ℂ) : |T.im - β.im| ≤ dist T β := by
  rw [Complex.dist_eq, ← Complex.sub_im]
  exact Complex.abs_im_le_norm _

private lemma eq_of_finset_lem_336 {D : ℕ} (S : Finset (Fin D)) (h : S = ∅) : aux_sym_160 S = 1 := by
  subst h
  simp [aux_sym_160, aux_sym_133]

private lemma continuous_eval_lem (i : Fin n) :
    Continuous fun w : AuxNs3673 k d n => (w.1.F (w.2 i).1).eval (w.2 i).2 := by
  simp only [PolySubmoduleNs3.eval_sum_of_complex_lem_2]
  fun_prop

private lemma eventually_nhds_eq_of_complex_lem_2 (aux_sym_3265 : AuxNs6255) (aux_sym_5952 : continuousDef_26) (Q : AuxNs4706 k d n)
    {u₀ : AuxNs3673 k (d + 2) n} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ} (h_step_26491 : AuxNs435 u₀.1 L a β)
    (aux_sym_2202 : ∀ i, ∃ t < L, (u₀.2 i).1 = β t) {δ : ℝ} (hδ : 0 < δ)
    (h_step_48822 : ∀ t < L, a t + δ < (β t).re ∧ (β t).re + δ < a (t + 1)) {t : ℕ} (ht : t < L) :
    ∀ᶠ w in 𝓝 u₀, ∀ (u : AuxNs3805 k (d + 2) n), u.1 = w → ∀ col i i',
      complexDef_540 (Q.R'.y (Q.all u)) L a col → col (Q.m u i) = t → col (Q.m u i') = t →
      ∀ v ∈ Q.ε' u (Q.m u i), ∀ g ∈ aux_sym_60 {p | col p = t}, auxDef_106 (Q.ε' u) v g ∈ Q.ε' u (Q.m u i') →
        u₀.2 i = u₀.2 i' := by
  have hk : 0 < k := Q.pos
  have hP : aux_decl_857 := aux_sym_3265.aux_sym_10737
  have hW : cardDef_3 := aux_sym_3265.aux_sym_3050.aux_sym_7360
  set β₀ := β t with hβ₀
  set P : ℂ → Prop := fun z => (u₀.1.F β₀).IsRoot z with h_step_45036
  have hfin : {z | P z}.Finite :=
    Polynomial.finite_setOfPred_isRoot (((hP k (d + 2) hk).2.2 u₀.1).1 β₀).1.ne_zero
  obtain ⟨ρ, hρ, hsep⟩ := aux_lem_1681 hfin
  have hroots := complex_eventually_lt_lem aux_sym_3265.aux_sym_1774 hk u₀.1 β₀ hρ
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hroots
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := hroots
  obtain ⟨r₁, hr₁, hball⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  set r := min r₁ δ with hr
  have hr0 : 0 < r := lt_min hr₁ hδ
  have h_step_21956 : r ≤ r₁ := min_le_left _ _
  have h_step_11070 : r ≤ δ := min_le_right _ _
  set ε₀ := min (min (r / 4) δ) ρ with hε₀
  have h_step_23496 : 0 < ε₀ := lt_min (lt_min (by linarith) hδ) hρ
  have hε₁ : ε₀ ≤ r / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂ : ε₀ ≤ δ := (min_le_left _ _).trans (min_le_right _ _)
  have h_step_30115 : ε₀ ≤ ρ := min_le_right _ _
  have aux_sym_10280 : ∀ᶠ w : AuxNs3673 k (d + 2) n in 𝓝 u₀, pa w.1 := (continuous_fst.tendsto u₀).eventually hpa
  have E2 : ∀ᶠ w : AuxNs3673 k (d + 2) n in 𝓝 u₀, ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) →
      T ∉ ball β₀ (r / 4) → (w.1.F T).Separable :=
    (continuous_fst.tendsto u₀).eventually (complex_eventually_mem_lem hP hk h_step_26491 t (by linarith))
  have aux_sym_2639 : ∀ᶠ w : AuxNs3673 k (d + 2) n in 𝓝 u₀, ∀ i, dist (w.2 i) (u₀.2 i) < ε₀ :=
    eventually_all.2 fun i => ((((continuous_apply i).comp continuous_snd).tendsto u₀).eventually
      (ball_mem_nhds _ h_step_23496)).mono fun w hw => mem_ball.1 hw
  have aux_sym_6929 : ∀ᶠ w : AuxNs3673 k (d + 2) n in 𝓝 u₀, ∀ i, (w.1.F (w.2 i).1).IsRoot (w.2 i).2 →
      (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2 := by
    refine eventually_all.2 fun i => ?_
    by_cases h0 : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · exact Eventually.of_forall fun _ _ => h0
    · have h_step_51736 : (u₀.1.F (u₀.2 i).1).eval (u₀.2 i).2 ≠ 0 := h0
      exact ((continuous_eval_lem (k := k) (d := d + 2) i).continuousAt.eventually_ne h_step_51736).mono
        fun w hw hr => absurd hr hw
  filter_upwards [aux_sym_10280, E2, aux_sym_2639, aux_sym_6929] with w h1 h2 h3 h4
  intro u huw col i i' hcol hi hi' v aux_sym_6589 g hg hd
  subst huw
  have hA : a t + δ < β₀.re ∧ β₀.re + δ < a (t + 1) := h_step_48822 t ht
  have hfst : ∀ i₀, dist (u.1.2 i₀).1 (u₀.2 i₀).1 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_left _ _) this
  have hsnd : ∀ i₀, dist (u.1.2 i₀).2 (u₀.2 i₀).2 < ε₀ := fun i₀ => by
    have := h3 i₀
    rw [Prod.dist_eq] at this
    exact lt_of_le_of_lt (le_max_right _ _) this
  have h_step_838 : ∀ i₀, (Q.R'.y (Q.all u) (Q.m u i₀)).re ∈ Ioo (a t) (a (t + 1)) →
      (u₀.2 i₀).1 = β₀ ∧ (u.1.2 i₀).1 ∈ ball β₀ (r / 4) := by
    intro i₀ aux_sym_8919
    obtain ⟨s, hs, aux_sym_7598⟩ := aux_sym_2202 i₀
    have aux_sym_1538 := dist_le_of_complex_lem_2 (u.1.2 i₀).1 (u₀.2 i₀).1
    have hds := h_step_48822 s hs
    rw [aux_sym_7598] at aux_sym_1538
    have aux_sym_7472 : (u.1.2 i₀).1.re ∈ Ioo (a s) (a (s + 1)) := by
      have := hfst i₀
      rw [aux_sym_7598] at this
      constructor <;> linarith [abs_lt.1 (lt_of_le_of_lt aux_sym_1538 (lt_of_lt_of_le this hε₂))]
    rw [(Q.point u i₀).1] at aux_sym_8919
    have hst : s = t := aux_eq_lem_13513 h_step_26491.1 aux_sym_7472 aux_sym_8919
    rw [hst] at aux_sym_7598
    refine ⟨aux_sym_7598, ?_⟩
    rw [mem_ball]
    have := hfst i₀
    rw [aux_sym_7598] at this
    exact lt_of_lt_of_le this hε₁

  have h_step_31441 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Ioo (a t) (a (t + 1)) → Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := by
    intro p aux_sym_8919
    by_cases hj : p ∈ range (Q.j u)
    · obtain ⟨i₀, rfl⟩ := hj
      rw [Q.branch u i₀] at aux_sym_8919 ⊢
      by_contra hb
      exact (Q.edges u.aux_sym_5632).2.1 i₀ (h2 _ (Ioo_subset_Icc_self aux_sym_8919) hb)
    · obtain ⟨i₀, rfl⟩ := (Q.cover u p).1 hj
      have := (h_step_838 i₀ aux_sym_8919).2
      rwa [(Q.point u i₀).1]
  have hsq : ∀ x, x ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → x ∈ Ioo (a t) (a (t + 1)) := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hreg : ∀ T : ℂ, T.re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) → T ∉ ball β₀ (r / 4) →
      (u.1.1.F T).Separable := fun T hT hb => h2 T (Ioo_subset_Icc_self (hsq _ hT)) hb
  have h_step_20101 : ∀ p, (Q.R'.y (Q.all u) p).re ∈ Icc (β₀.re - r / 2) (β₀.re + r / 2) →
      Q.R'.y (Q.all u) p ∈ ball β₀ (r / 4) := fun p hp => h_step_31441 p (hsq _ hp)
  have h_step_42453 : ∀ T ∈ ball β₀ r, ∀ Y, (u.1.1.F T).IsRoot Y → ∃ z, P z ∧ dist Y z < ρ :=
    fun T hT Y hY => hpab h1 (hball T (ball_subset_ball h_step_21956 hT)) Y hY
  have aux_sym_8976 : ∀ x, β₀.re - r / 2 ≤ x → x ≤ β₀.re + r / 2 → (∀ τ, aux_sym_8954 u.1.1 x τ) →
      Q.S.M u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) = 1 := by
    intro x hx1 hx2 hxl
    have hadm : aux_sym_7570 u.1.1 (β₀.re - r / 2) x (β₀.im - r / 2) := by
      refine ⟨hx1, fun τ => ⟨?_, hxl τ⟩, fun x' hx' => ?_⟩
      · refine hreg _ ⟨le_rfl, by linarith⟩ fun hb => ?_
        have := dist_le_of_complex_lem_2 ⟨β₀.re - r / 2, τ⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
      · refine hreg _ ⟨hx'.1, hx'.2.trans hx2⟩ fun hb => ?_
        have := dist_le_of_complex_lem_4 ⟨x', β₀.im - r / 2⟩ β₀
        rw [mem_ball] at hb
        simp only [sub_sub_cancel_left, abs_neg] at this
        rw [abs_of_pos (by linarith)] at this
        linarith
    refine Equiv.ext fun v => ?_
    rw [((aux_sym_5952 k d n Q).2 u).2.2 _ _ _ v hadm, eq_of_finset_lem_336 _ (Finset.eq_empty_of_forall_notMem fun p hp => ?_)]
    · simpa using (hW (d + n) (Fin k) (Q.ε' u) v).2.1
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hb := h_step_20101 p ⟨hp.1.1.le, hp.1.2.le.trans hx2⟩
      have := dist_le_of_complex_lem_4 (Q.R'.y (Q.all u) p) β₀
      rw [mem_ball] at hb
      linarith [(abs_lt.1 (lt_of_le_of_lt this hb)).1, hp.2]
  have hsub : ∀ g ∈ aux_sym_60 ({p | col p = t} : Finset (Fin (d + n + 2))), ∀ j z, P z →
      (dist (Q.S.Y (auxDef_106 (Q.ε' u) j g) (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ ↔
        dist (Q.S.Y j (u.1.1, β₀.re - r / 2, β₀.im - r / 2)) z < ρ) := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, hp, rfl⟩ := hx
      intro j z hz
      rw [((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.1 p).1]
      refine dist_iff_of_complex_lem hW aux_sym_5952 hP Q u hr0 hsep hreg h_step_42453 h_step_20101 p ?_ j hz
      have hcp : col p = t := by simpa using hp
      apply h_step_31441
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
      have e : auxDef_106 (Q.ε' u) (auxDef_106 (Q.ε' u) j x⁻¹) x = j := by
        rw [← (((hW (d + n) (Fin k) (Q.ε' u) j).2.2.2.2 x⁻¹).1 x).1, inv_mul_cancel,
          (hW (d + n) (Fin k) (Q.ε' u) j).2.1]
      have := hx (auxDef_106 (Q.ε' u) j x⁻¹) z hz
      rw [e] at this
      exact this.symm
  obtain ⟨-, aux_sym_6371, h_step_41242, h_step_28972⟩ := (Q.point u i)
  obtain ⟨-, h_step_53957, h_step_30691, h_step_49686⟩ := (Q.point u i')
  have h_step_625 : (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i)).2
    rwa [hi] at this
  have h_step_43721 : (Q.R'.y (Q.all u) (Q.m u i')).re ∈ Ioo (a t) (a (t + 1)) := by
    have := (hcol.2 (Q.m u i')).2
    rwa [hi'] at this
  obtain ⟨hTi, aux_sym_6026⟩ := h_step_838 i h_step_625
  obtain ⟨h_step_35602, h_step_18446⟩ := h_step_838 i' h_step_43721
  have hv' : v = aux_sym_6371 := by
    rw [h_step_28972] at aux_sym_6589
    simpa using aux_sym_6589
  have hd' : auxDef_106 (Q.ε' u) v g = h_step_53957 := by
    rw [h_step_49686] at hd
    simpa using hd
  have hPi : P (u₀.2 i).2 := by
    have := h4 i (u.2.2.1 i).2.2
    rwa [hTi] at this
  have h_step_40212 : P (u₀.2 i').2 := by
    have := h4 i' (u.2.2.1 i').2.2
    rwa [h_step_35602] at this
  have r1 := dist_lt_of_complex_lem Q.S u.1.1 hk hr0 hP hsep hreg h_step_42453 aux_sym_8976 aux_sym_6026 h_step_41242 hPi
    ((hsnd i).trans_le h_step_30115)
  have r2 := dist_lt_of_complex_lem Q.S u.1.1 hk hr0 hP hsep hreg h_step_42453 aux_sym_8976 h_step_18446 h_step_30691 h_step_40212
    ((hsnd i').trans_le h_step_30115)
  have aux_sym_1252 := (hsub g hg aux_sym_6371 _ hPi).2 r1
  rw [← hv', hd'] at aux_sym_1252
  have hz : (u₀.2 i).2 = (u₀.2 i').2 := by
    by_contra aux_sym_8036
    have h5 := hsep _ _ hPi h_step_40212 aux_sym_8036
    have aux_sym_10106 := dist_triangle_left (u₀.2 i).2 (u₀.2 i').2 (Q.S.Y h_step_53957 (u.1.1, β₀.re - r / 2, β₀.im - r / 2))
    linarith
  exact Prod.ext (hTi.trans h_step_35602.symm) hz

theorem aux_lem_18348 : auxDef_8625 := by
  intro aux_sym_3265 _ aux_sym_5952 _ k d n Q u₀ L a β h_step_54306
  obtain ⟨h_step_26491, aux_sym_2202⟩ := h_step_54306
  obtain ⟨δ, hδ, h_step_48822⟩ := lt_of_complex_lem_6 h_step_26491.2.1
  refine ⟨_, (eventually_all_finset (Finset.range L)).2 fun t ht =>
    eventually_nhds_eq_of_complex_lem_2 aux_sym_3265 aux_sym_5952 Q h_step_26491 aux_sym_2202 hδ h_step_48822 (Finset.mem_range.1 ht), ?_⟩
  intro u hu col t i i' hcol hi hi' v aux_sym_6589 g hg hd
  have ht : t < L := hi ▸ (hcol.2 (Q.m u i)).1
  exact hu t (Finset.mem_range.2 ht) u rfl col i i' hcol hi hi' v aux_sym_6589 g hg hd

end aux_sym_5167.aux_sym_7962.AuxNs3697.aux_sym_6449
