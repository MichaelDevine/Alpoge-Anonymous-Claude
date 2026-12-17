module
public import Proofs.General.AuxModule17
public import Proofs.Finset.FinsetIff3

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_10020 aux_sym_1917
set_option warn.classDefReducibility false

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x y w : aux_sym_1917 N}

omit [DecidableEq N] in
theorem aux_eq_lem_14159 (h : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t := by
  rw [aux_sym_1917.aux_decl_158]; exact sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem aux_eq_lem_15418 (hx : x.AuxNs423) {t : ℝ} (ht : t ≤ 0) : x.aux_decl_158 I t = aux_sym_3124 I := by
  rw [aux_sym_1917.aux_decl_158, hx.2 t ht, bot_sup_eq]

theorem aux_eq_lem_15359 (I : Finset N) : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n => by
    by_cases hn : n ∈ I
    exacts [AuxNs2836.aux_iff_lem_2007.1 e.1 n hn, AuxNs2836.aux_sym_8342.1 e.2 n hn]

def aux_sym_23 (φ : ℝ → aux_sym_384 N) : aux_sym_1917 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem aux_eq_lem_3446 (φ : ℝ → aux_sym_384 N) {t : ℝ} (ht : 0 < t) : aux_sym_23 φ t = φ t := by simp [aux_sym_23, ht.not_ge]

theorem aux_lem_12273 {φ : ℝ → aux_sym_384 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).aux_sym_7508 I) : (aux_sym_23 φ).AuxNs423 ∧ (aux_sym_23 φ).AuxNs6217 I := by
  have neg : ∀ t, t ≤ 0 → aux_sym_23 φ t = ⊥ := fun t ht => by simp [aux_sym_23, ht]
  obtain ⟨T, hT⟩ := high
  have on : (aux_sym_23 φ).AuxNs6217 I :=
    { mono := fun s t hst => by
        unfold aux_sym_23
        split_ifs <;> first | exact bot_le | exact mono hst | linarith
      finite := (fin.insert ⊥).subset <| Set.range_subset_iff.2 fun t => by
        unfold aux_sym_23
        split_ifs
        exacts [.inl rfl, .inr ⟨t, rfl⟩]
      left := fun t => by
        obtain ⟨ε, hε, e⟩ := left t
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨ε, hε, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
        rw [aux_eq_lem_3446 φ (by linarith [hs.1, min_le_right ε t]), aux_eq_lem_3446 φ ht]
        exact e s ⟨by linarith [hs.1, min_le_left ε t], hs.2⟩
      low := ⟨0, neg 0 le_rfl⟩
      high := ⟨max T 1, by
        rw [aux_eq_lem_3446 φ (lt_max_of_lt_right one_pos), top_le_iff.1 (hT.symm.trans_le (mono (le_max_left T 1)))]⟩
      pos := fun t ht => by rw [aux_eq_lem_3446 φ ht]; exact pos t ht
      neg := fun t ht => by rw [aux_sym_1917.aux_decl_158, neg t ht, bot_sup_eq, aux_eq_lem_15359] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

def aux_sym_325 (I : Finset N) (x : aux_sym_1917 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ aux_sym_6188 I (x t)}

private theorem aux_iff_lem_1343 {r t : ℝ} : t ∈ aux_sym_325 I x r ↔ 0 < t ∧ r ≤ aux_sym_6188 I (x t) := Iff.rfl

theorem aux_le_lem_4657 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ aux_sym_325 I x r) : t ≤ T := by
  refine le_of_not_gt fun hlt => ?_
  have := (aux_iff_lem_1343.1 ht).2
  rw [top_le_iff.1 (hT.symm.trans_le (h hlt.le)), eq_zero_of_finset_lem_53] at this
  linarith

theorem aux_lem_12913 (h : x.AuxNs6217 I) {r : ℝ} (hr : 0 < r) : BddAbove (aux_sym_325 I x r) :=
  let ⟨_, hT⟩ := h.high
  ⟨_, fun _ ht => aux_le_lem_4657 h.mono hT hr ht⟩

theorem aux_le_lem_8721 (r : ℝ) : 0 ≤ sSup (aux_sym_325 I x r) :=
  Real.sSup_nonneg fun _ ht => (aux_iff_lem_1343.1 ht).1.le

theorem aux_lem_25330 (hx : x.AuxNs423) (h : x.AuxNs6217 I) {r : ℝ} (hr : 0 < r) : x.aux_sym_217 I r = sSup (aux_sym_325 I x r) := by
  have mem : ∀ t, 0 < t → (r ≤ aux_sym_6188 I (x.aux_decl_158 I t) ↔ t ∈ aux_sym_325 I x r) := fun t ht => by
    simp [aux_iff_lem_1343, aux_eq_lem_14159 h ht, ht]
  have ub : ∀ t, r ≤ aux_sym_6188 I (x.aux_decl_158 I t) → t ≤ sSup (aux_sym_325 I x r) := fun t ht =>
    (le_or_gt t 0).elim (·.trans (aux_le_lem_8721 r)) fun h0 => le_csSup (aux_lem_12913 h hr) ((mem t h0).1 ht)
  have zero : 0 ≤ sSup {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I t)} := by
    by_cases e : r ≤ aux_sym_6188 I (x.aux_decl_158 I 0)
    · exact le_csSup ⟨_, ub⟩ e
    refine Real.sSup_nonneg fun t ht => (le_or_gt 0 t).resolve_right fun h0 => e ?_
    rwa [aux_eq_lem_15418 hx le_rfl, ← aux_eq_lem_15418 (I := I) hx h0.le]
  exact le_antisymm (Real.sSup_le ub (aux_le_lem_8721 r))
    (Real.sSup_le (fun t ht => le_csSup ⟨_, ub⟩ ((mem t (aux_iff_lem_1343.1 ht).1).2 ht)) zero)

theorem aux_eq_lem_4668 (x : aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.aux_sym_226 ξ).aux_sym_217 I r = ξ * x.aux_sym_217 I r := by
  show sSup {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I (t / ξ))} = ξ * sSup {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I t)}
  rw [← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, Set.mem_ofPred_eq, Set.mem_ofPred_eq,
    div_eq_inv_mul]

theorem aux_eq_lem_14917 (m : AuxNs6375 N) (hw : w.AuxNs423) (hx : x.AuxNs423) (hy : y.AuxNs423) (aux_sym_4220 : AuxNs6159 I w x)
    (aux_sym_10634 : AuxNs6159 I w y) (aux_sym_797 : AuxNs6159 I x y)
    (h : ∀ r, 0 < r → w.aux_sym_217 I r = x.aux_sym_217 I r + y.aux_sym_217 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, facts, pair⟩ := AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal
  have aux_sym_10228 : ∀ z : aux_sym_1917 N, z.AuxNs423 → AuxNs6159 I w z →
      (∀ r, 0 < r → (w.aux_sym_217 I r - 2 * z.aux_sym_217 I r) ^ 2 = (x.aux_sym_217 I r - y.aux_sym_217 I r) ^ 2) →
      dist (m.F w) ((2 : ℝ≥0) • m.F z) = dist (m.F x) (m.F y) := by
    intro z hz wz hl
    rw [← (facts z hz).2.2.2 2 two_ne_zero, (pair I x y hx hy aux_sym_797).2.1, (pair I w (z.aux_sym_226 ((2 : ℝ≥0) : ℝ)) hw
      (aux_lem_12115.scale hz (by norm_num)) ⟨wz.1, wz.2.1.aux_sym_226 (by norm_num), fun s t => wz.2.2 s _⟩).2.1]
    unfold aux_sym_1917.integralFinsetDef
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (le_of_finset_lem_73 I _)] at hr
    show (w.aux_sym_217 I r - (z.aux_sym_226 ((2 : ℝ≥0) : ℝ)).aux_sym_217 I r) ^ 2 = (x.aux_sym_217 I r - y.aux_sym_217 I r) ^ 2
    rw [aux_eq_lem_4668 z (by norm_num) r]
    exact_mod_cast hl r hr.1
  exact eq_of_dist_nnreal_lem (aux_sym_10228 x hx aux_sym_4220 fun r hr => by rw [h r hr]; ring)
    (aux_sym_10228 y hy aux_sym_10634 fun r hr => by rw [h r hr]; ring)

omit [DecidableEq N] in
theorem aux_lem_27873 (hw : Monotone w) (hx : x.AuxNs423) (hy : y.AuxNs423) (h_step_37632 : x.AuxNs6217 I) (h_step_36595 : y.AuxNs6217 I)
    (aux_sym_5634 : ∀ t, 0 < t → ∃ s, x t = w s) (aux_sym_9856 : ∀ t, 0 < t → ∃ s, y t = w s) : AuxNs6159 I x y := by
  refine ⟨h_step_37632, h_step_36595, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · left; rw [aux_eq_lem_15418 hx hs]; exact le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · right; rw [aux_eq_lem_15418 hy ht]; exact le_sup_right
  obtain ⟨a, aux_sym_10896⟩ := aux_sym_5634 s hs
  obtain ⟨b, aux_sym_8738⟩ := aux_sym_9856 t ht
  rw [aux_eq_lem_14159 h_step_37632 hs, aux_eq_lem_14159 h_step_36595 ht, aux_sym_10896, aux_sym_8738]
  exact (le_total a b).imp (hw ·) (hw ·)

def aux_sym_5108 (a : ℝ) (x : aux_sym_1917 N) : aux_sym_1917 N := aux_sym_23 fun t => x (t + a)

theorem aux_lem_22490 (h : x.AuxNs6217 I) {a : ℝ} (ha : 0 ≤ a) : (aux_sym_5108 a x).AuxNs423 ∧ (aux_sym_5108 a x).AuxNs6217 I := by
  obtain ⟨T, hT⟩ := h.high
  refine aux_lem_12273 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_)
    ⟨T - a, by rw [sub_add_cancel]; exact hT⟩ fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨t + a, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e (s + a) ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

omit [DecidableEq N] in
theorem aux_le_lem_3214 (Y : aux_sym_384 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (aux_sym_1917.F Y).aux_sym_226 a t = if t ≤ a then Y else ⊤ := by
  show (if t / a ≤ 0 then ⊥ else if t / a ≤ 1 then Y else ⊤) = _
  simp [(div_pos ht ha).not_ge, div_le_one ha]

theorem aux_eq_lem_9736 (h : x.AuxNs6217 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (aux_sym_325 I x r) = sSup (aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r) + sSup (aux_sym_325 I (aux_sym_5108 a x) r) := by
  have h_step_7900 : ∀ t, t ∈ aux_sym_325 I (aux_sym_5108 a x) r ↔ 0 < t ∧ r ≤ aux_sym_6188 I (x (t + a)) := fun t =>
    aux_iff_lem_1343.trans (and_congr_right fun ht => by simp [aux_sym_5108, aux_eq_lem_3446 _ ht])
  have aux_sym_8408 : ∀ t, t ∈ aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r ↔ t ∈ Set.Ioc 0 a ∧ r ≤ aux_sym_6188 I (x a) :=
    fun t => by
    rw [aux_iff_lem_1343]
    by_cases ht : 0 < t
    · rw [aux_le_lem_3214 _ ha ht]
      split_ifs with aux_sym_7163 <;> simp [ht, aux_sym_7163, eq_zero_of_finset_lem_53, hr.not_ge]
    · simp [ht]
  have low : ∀ t, 0 < t → aux_sym_6188 I (x t) ≤ aux_sym_6188 I (x a) := fun t ht => by
    rcases le_total t a with aux_sym_7163 | aux_sym_7163
    · rw [first t ht aux_sym_7163]
    · exact le_of_finset_lem_111 I (h.mono aux_sym_7163)
  by_cases hY : r ≤ aux_sym_6188 I (x a)
  swap
  · have none (S : Set ℝ) (hS : ∀ t ∈ S, r ≤ aux_sym_6188 I (x a)) : sSup S = 0 := by
      rw [Set.eq_empty_of_forall_notMem fun t ht => hY (hS t ht), Real.sSup_empty]
    rw [none (aux_sym_325 I x r) fun t ht => (aux_iff_lem_1343.1 ht).2.trans (low t (aux_iff_lem_1343.1 ht).1),
      none _ fun t ht => ((aux_sym_8408 t).1 ht).2,
      none _ fun t ht => ((h_step_7900 t).1 ht).2.trans (low _ (by linarith [((h_step_7900 t).1 ht).1])), add_zero]
  rw [show aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r = Set.Ioc 0 a from
    Set.ext fun t => (aux_sym_8408 t).trans (and_iff_left hY), csSup_Ioc ha]
  have aux_sym_778 : ∀ t, 0 < t → t ≤ a → t ∈ aux_sym_325 I x r := fun t ht aux_sym_7163 => ⟨ht, by rwa [first t ht aux_sym_7163]⟩
  have shift : ∀ t, a < t → t ∈ aux_sym_325 I x r → t - a ∈ aux_sym_325 I (aux_sym_5108 a x) r := fun t aux_sym_7163 ht =>
    (h_step_7900 _).2 ⟨by linarith, by simpa using (aux_iff_lem_1343.1 ht).2⟩
  have h_step_7697 := aux_lem_12913 h hr
  have aux_sym_2081 := le_csSup h_step_7697 (aux_sym_778 a ha le_rfl)
  have nn := aux_le_lem_8721 (I := I) (x := aux_sym_5108 a x) r
  refine le_antisymm (Real.sSup_le (fun t ht => ?_) (by linarith)) ?_
  · rcases le_or_gt t a with aux_sym_7163 | aux_sym_7163
    · linarith
    · linarith [le_csSup (aux_lem_12913 (aux_lem_22490 h ha.le).2 hr) (shift t aux_sym_7163 ht)]
  have : sSup (aux_sym_325 I (aux_sym_5108 a x) r) ≤ sSup (aux_sym_325 I x r) - a := Real.sSup_le (fun c hc => by
    obtain ⟨hc, e⟩ := (h_step_7900 c).1 hc
    linarith [le_csSup h_step_7697 (show c + a ∈ aux_sym_325 I x r from ⟨by linarith, e⟩)]) (by linarith)
  linarith

theorem eq_of_nnreal_lem_360 (m : AuxNs6375 N) (hx : x.AuxNs423) (h : x.AuxNs6217 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (aux_sym_1917.F (x a))) ⊞₂ m.F (aux_sym_5108 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY : aux_sym_384.aux_sym_7508 (x a) I := h.pos a ha'
  have step : ((aux_sym_1917.F (x a)).aux_sym_226 a).AuxNs423 := aux_lem_12115.scale (aux_lem_23342 hY) ha'
  have h_step_46084 : ((aux_sym_1917.F (x a)).aux_sym_226 a).AuxNs6217 I := (aux_lem_28911 hY).aux_sym_226 ha'
  obtain ⟨h_step_22469, h_step_44263⟩ := aux_lem_22490 h ha'.le
  obtain ⟨-, facts, -⟩ := AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal
  obtain ⟨T, hT⟩ := h.high
  have h_step_44312 : ∀ t, 0 < t → ∃ s, (aux_sym_1917.F (x a)).aux_sym_226 a t = x s := fun t ht => by
    rw [aux_le_lem_3214 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, ⟨T, hT.symm⟩]
  have h_step_22387 : ∀ t, 0 < t → ∃ s, aux_sym_5108 a x t = x s := fun t ht => ⟨t + a, aux_eq_lem_3446 _ ht⟩
  rw [← (facts _ (aux_lem_23342 hY)).2.2.2 a ha.ne']
  refine aux_eq_lem_14917 m hx step h_step_22469
    (aux_lem_27873 h.mono hx step h h_step_46084 (fun t _ => ⟨t, rfl⟩) h_step_44312)
    (aux_lem_27873 h.mono hx h_step_22469 h h_step_44263 (fun t _ => ⟨t, rfl⟩) h_step_22387)
    (aux_lem_27873 h.mono step h_step_22469 h_step_46084 h_step_44263 h_step_44312 h_step_22387) fun r hr => ?_
  rw [aux_lem_25330 hx h hr, aux_lem_25330 step h_step_46084 hr, aux_lem_25330 h_step_22469 h_step_44263 hr]
  exact aux_eq_lem_9736 h ha' first hr

end aux_sym_4249.AuxNs1997
