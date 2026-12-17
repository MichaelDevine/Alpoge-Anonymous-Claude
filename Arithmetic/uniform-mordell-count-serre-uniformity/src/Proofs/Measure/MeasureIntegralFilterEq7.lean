module

public import Proofs.General.AuxModule17
public import Proofs.Finset.FinsetIff

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal Pointwise
noncomputable section
namespace aux_sym_4249.AuxNs1997
open aux_sym_10020 aux_sym_1917
set_option warn.classDefReducibility false

variable {N : Type} [AuxClass N] [DecidableEq N] {I : Finset N} {x y w : aux_sym_1917 N}

omit [DecidableEq N] in
theorem aux_eq_lem_14159 (h : x.AuxNs6217 I) {t : ℝ} (ht : 0 < t) : x.aux_decl_158 I t = x t := sup_eq_left.2 (h.pos t ht)

omit [DecidableEq N] in
theorem aux_eq_lem_15418 (hx : x.AuxNs423) {t : ℝ} (ht : t ≤ 0) : x.aux_decl_158 I t = aux_sym_3124 I := by
  rw [aux_sym_1917.aux_decl_158, hx.2 t ht, bot_sup_eq]

theorem aux_eq_lem_15359 (I : Finset N) : aux_sym_3124 I ⊓ aux_sym_90 I = ⊥ :=
  le_bot_iff.1 fun _ _ e => funext fun n =>
    if hn : n ∈ I then AuxNs2836.aux_iff_lem_2007.1 e.1 n hn else AuxNs2836.aux_sym_8342.1 e.2 n hn

def aux_sym_23 (φ : ℝ → aux_sym_384 N) : aux_sym_1917 N := fun t => if t ≤ 0 then ⊥ else φ t

omit [DecidableEq N] in
theorem aux_eq_lem_3446 (φ : ℝ → aux_sym_384 N) {t : ℝ} (ht : 0 < t) : aux_sym_23 φ t = φ t := ite_eq_right ht.not_ge

theorem aux_lem_12273 {φ : ℝ → aux_sym_384 N} (mono : Monotone φ) (fin : (Set.range φ).Finite)
    (left : ∀ t, ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, φ s = φ t) (high : ∃ t, φ t = ⊤)
    (pos : ∀ t, 0 < t → (φ t).aux_sym_7508 I) : (aux_sym_23 φ).AuxNs423 ∧ (aux_sym_23 φ).AuxNs6217 I := by
  have neg : ∀ t ≤ 0, aux_sym_23 φ t = ⊥ := fun t ht => ite_eq_left ht
  suffices h : (aux_sym_23 φ).AuxNs6217 I from ⟨⟨⟨I, h⟩, neg⟩, h⟩
  refine ⟨fun s t hst => ?_, (fin.insert ⊥).subset ?_, fun t => ?_, ⟨0, neg 0 le_rfl⟩, ?_,
    fun t ht => by rw [aux_eq_lem_3446 φ ht]; exact pos t ht, fun t ht => ?_⟩
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]; exact bot_le
    · rw [aux_eq_lem_3446 φ hs, aux_eq_lem_3446 φ (hs.trans_le hst)]; exact mono hst
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact Or.inl (neg t ht)
    · exact Or.inr ⟨t, (aux_eq_lem_3446 φ ht).symm⟩
  · rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [neg t ht, neg s (hs.2.trans ht)]⟩
    · obtain ⟨ε, hε, h⟩ := left t
      refine ⟨min ε t, lt_min hε ht, fun s hs => ?_⟩
      have h₁ := min_le_left ε t
      have h₂ := min_le_right ε t
      rw [aux_eq_lem_3446 φ ht, aux_eq_lem_3446 φ (by linarith [hs.1]), h s ⟨by linarith [hs.1], hs.2⟩]
  · obtain ⟨t, ht⟩ := high
    refine ⟨max t 1, ?_⟩
    rw [aux_eq_lem_3446 φ (lt_max_of_lt_right one_pos)]
    exact top_le_iff.1 (ht.ge.trans (mono (le_max_left _ _)))
  · rw [aux_sym_1917.aux_decl_158, neg t ht, bot_sup_eq, aux_eq_lem_15359]

def aux_sym_325 (I : Finset N) (x : aux_sym_1917 N) (r : ℝ) : Set ℝ := {t | 0 < t ∧ r ≤ aux_sym_6188 I (x t)}

theorem aux_le_lem_4657 (h : Monotone x) {T : ℝ} (hT : x T = ⊤) {r : ℝ} (hr : 0 < r) {t : ℝ}
    (ht : t ∈ aux_sym_325 I x r) : t ≤ T := by
  by_contra hlt
  have : x t = ⊤ := top_le_iff.1 (hT.ge.trans (h (not_le.1 hlt).le))
  have h₂ := ht.2
  rw [this, eq_zero_of_finset_lem_53] at h₂
  exact absurd hr h₂.not_gt

theorem aux_lem_12913 (h : x.AuxNs6217 I) {r : ℝ} (hr : 0 < r) : BddAbove (aux_sym_325 I x r) :=
  let ⟨T, hT⟩ := h.high
  ⟨T, fun _ ht => aux_le_lem_4657 h.mono hT hr ht⟩

theorem aux_le_lem_8721 (r : ℝ) : 0 ≤ sSup (aux_sym_325 I x r) := Real.sSup_nonneg fun _ ht => ht.1.le

theorem aux_lem_25330 (hx : x.AuxNs423) (h : x.AuxNs6217 I) {r : ℝ} (hr : 0 < r) : x.aux_sym_217 I r = sSup (aux_sym_325 I x r) := by
  rw [aux_sym_1917.aux_sym_217]
  rcases le_or_gt r (aux_sym_6188 I (aux_sym_3124 I)) with hle | hgt
  · have h_step_10179 : {t | r ≤ aux_sym_6188 I (x.aux_decl_158 I t)} = Set.Iic 0 ∪ aux_sym_325 I x r := by
      ext t
      rcases le_or_gt t 0 with ht | ht
      · simp [aux_eq_lem_15418 hx ht, hle, ht]
      · simp [aux_eq_lem_14159 h ht, aux_sym_325, ht]
    rw [h_step_10179]
    rcases (aux_sym_325 I x r).eq_empty_or_nonempty with he | aux_sym_8036
    · simp [he]
    · rw [csSup_union bddAbove_Iic Set.nonempty_Iic (aux_lem_12913 h hr) aux_sym_8036, csSup_Iic]
      exact max_eq_right (aux_le_lem_8721 r)
  · congr 1
    ext t
    have h₁ : aux_sym_6188 I (x.aux_decl_158 I t) < r := (le_of_finset_lem_111 I le_sup_right).trans_lt hgt
    refine iff_of_false h₁.not_ge fun ht => ?_
    rw [aux_eq_lem_14159 h ht.1] at h₁
    exact h₁.not_ge ht.2

theorem aux_eq_lem_4668 (x : aux_sym_1917 N) {ξ : ℝ} (hξ : 0 < ξ) (r : ℝ) :
    (x.aux_sym_226 ξ).aux_sym_217 I r = ξ * x.aux_sym_217 I r := by
  rw [aux_sym_1917.aux_sym_217, aux_sym_1917.aux_sym_217, ← smul_eq_mul, ← Real.sSup_smul_of_nonneg hξ.le]
  congr 1
  ext t
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hξ.ne', smul_eq_mul, inv_mul_eq_div]
  rfl

theorem aux_eq_lem_14917 (m : AuxNs6375 N) (hw : w.AuxNs423) (hx : x.AuxNs423) (hy : y.AuxNs423) (aux_sym_4220 : AuxNs6159 I w x)
    (aux_sym_10634 : AuxNs6159 I w y) (aux_sym_797 : AuxNs6159 I x y)
    (h : ∀ r, 0 < r → w.aux_sym_217 I r = x.aux_sym_217 I r + y.aux_sym_217 I r) : m.F w = m.F x ⊞₂ m.F y := by
  obtain ⟨-, one, two⟩ := AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal
  have key : ∀ {x y : aux_sym_1917 N}, x.AuxNs423 → y.AuxNs423 → AuxNs6159 I w x → AuxNs6159 I x y →
      (∀ r, 0 < r → w.aux_sym_217 I r = x.aux_sym_217 I r + y.aux_sym_217 I r) →
      dist (m.F w) ((2 : ℝ≥0) • m.F x) = dist (m.F x) (m.F y) := by
    intro x y hx hy aux_sym_4220 aux_sym_797 h
    have two_pos : (0 : ℝ) < (2 : ℝ≥0) := by norm_num
    have aux_sym_2416 := (aux_sym_4220.aux_sym_226 one_pos two_pos).1
    rw [aux_sym_1917.aux_eq_lem_15952] at aux_sym_2416
    rw [← (one x hx).2.2.2 2 two_ne_zero, (two I _ _ hw (aux_lem_12115.scale hx two_pos) aux_sym_2416).2.1,
      (two I _ _ hx hy aux_sym_797).2.1, integralFinsetDef, integralFinsetDef]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun r hr => ?_)
    rw [Set.uIoc_of_le (le_of_finset_lem_73 _ _)] at hr
    rw [aux_eq_lem_4668 x two_pos, h r hr.1]
    push_cast
    ring
  refine aux_sym_10020.eq_of_dist_nnreal_lem (key hx hy aux_sym_4220 aux_sym_797 h) ?_
  rw [key hy hx aux_sym_10634 aux_sym_797.symm fun r hr => by rw [h r hr, add_comm], dist_comm]

omit [DecidableEq N] in
theorem aux_lem_27873 (hw : Monotone w) (hx : x.AuxNs423) (hy : y.AuxNs423) (h_step_37632 : x.AuxNs6217 I) (h_step_36595 : y.AuxNs6217 I)
    (aux_sym_5634 : ∀ t, 0 < t → ∃ s, x t = w s) (aux_sym_9856 : ∀ t, 0 < t → ∃ s, y t = w s) : AuxNs6159 I x y := by
  refine ⟨h_step_37632, h_step_36595, fun s t => ?_⟩
  rcases le_or_gt s 0 with hs | hs
  · rw [aux_eq_lem_15418 hx hs]; exact Or.inl le_sup_right
  rcases le_or_gt t 0 with ht | ht
  · rw [aux_eq_lem_15418 hy ht]; exact Or.inr le_sup_right
  obtain ⟨s', hs'⟩ := aux_sym_5634 s hs
  obtain ⟨t', ht'⟩ := aux_sym_9856 t ht
  rw [aux_eq_lem_14159 h_step_37632 hs, aux_eq_lem_14159 h_step_36595 ht, hs', ht']
  exact (le_total s' t').imp (fun h => hw h) fun h => hw h

def aux_sym_5108 (a : ℝ) (x : aux_sym_1917 N) : aux_sym_1917 N := aux_sym_23 fun t => x (t + a)

theorem aux_lem_22490 (h : x.AuxNs6217 I) {a : ℝ} (ha : 0 ≤ a) : (aux_sym_5108 a x).AuxNs423 ∧ (aux_sym_5108 a x).AuxNs6217 I := by
  refine aux_lem_12273 (fun s t hst => h.mono (by linarith)) (h.finite.subset ?_) (fun t => ?_) ?_
    fun t ht => h.pos _ (by linarith)
  · rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · obtain ⟨ε, hε, e⟩ := h.left (t + a)
    exact ⟨ε, hε, fun s hs => e _ ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  · obtain ⟨t, ht⟩ := h.high
    exact ⟨t - a, by simpa using ht⟩

omit [DecidableEq N] in
theorem aux_le_lem_3214 (Y : aux_sym_384 N) {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (aux_sym_1917.F Y).aux_sym_226 a t = if t ≤ a then Y else ⊤ := by
  simp only [aux_sym_1917.aux_sym_226, aux_sym_1917.F, (div_pos ht ha).not_ge, ite_false, div_le_one ha]

theorem aux_eq_lem_9736 (h : x.AuxNs6217 I) {a : ℝ} (ha : 0 < a) (first : ∀ t, 0 < t → t ≤ a → x t = x a)
    {r : ℝ} (hr : 0 < r) :
    sSup (aux_sym_325 I x r) = sSup (aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r) + sSup (aux_sym_325 I (aux_sym_5108 a x) r) := by
  have aux_sym_2483 : ∀ t, t ∈ aux_sym_325 I (aux_sym_5108 a x) r ↔ 0 < t ∧ r ≤ aux_sym_6188 I (x (t + a)) := fun t =>
    and_congr_right fun ht => by rw [aux_sym_5108, aux_eq_lem_3446 _ ht]
  have h_step_17134 : ∀ t, t ∈ aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r ↔ (0 < t ∧ t ≤ a) ∧ r ≤ aux_sym_6188 I (x a) := by
    intro t
    rw [and_assoc]
    refine and_congr_right fun ht => ?_
    rw [aux_le_lem_3214 _ ha ht]
    split_ifs with aux_sym_7163
    · simp [aux_sym_7163]
    · simp [aux_sym_7163, eq_zero_of_finset_lem_53, hr]
  rcases le_or_gt r (aux_sym_6188 I (x a)) with hle | hgt
  · have head : aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r = Set.Ioc 0 a := by
      ext t; simp [h_step_17134, hle]
    have ha' : a ∈ aux_sym_325 I x r := ⟨ha, hle⟩
    rw [head, csSup_Ioc ha]
    refine le_antisymm (csSup_le ⟨a, ha'⟩ fun t ht => ?_) ?_
    · rcases le_or_gt t a with aux_sym_7163 | aux_sym_7163
      · linarith [aux_le_lem_8721 (I := I) (x := aux_sym_5108 a x) r]
      · have : t - a ∈ aux_sym_325 I (aux_sym_5108 a x) r := (aux_sym_2483 _).2 ⟨by linarith, by simpa using ht.2⟩
        linarith [le_csSup (aux_lem_12913 (aux_lem_22490 h ha.le).2 hr) this]
    · have bdd := aux_lem_12913 h hr
      refine add_le_of_le_sub_left (Real.sSup_le (fun t ht => ?_) (sub_nonneg.2 (le_csSup bdd ha')))
      rw [aux_sym_2483] at ht
      exact le_sub_iff_add_le.2 (le_csSup bdd ⟨by linarith [ht.1], ht.2⟩)
  · have small : ∀ t, 0 < t → aux_sym_6188 I (x t) < r := fun t ht => by
      rcases le_or_gt t a with aux_sym_7163 | aux_sym_7163
      · rwa [first t ht aux_sym_7163]
      · exact (le_of_finset_lem_111 I (h.mono aux_sym_7163.le)).trans_lt hgt
    have e₁ : aux_sym_325 I x r = ∅ := Set.eq_empty_of_forall_notMem fun t ht => (small t ht.1).not_ge ht.2
    have e₂ : aux_sym_325 I ((aux_sym_1917.F (x a)).aux_sym_226 a) r = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hgt.not_ge ((h_step_17134 t).1 ht).2
    have e₃ : aux_sym_325 I (aux_sym_5108 a x) r = ∅ := Set.eq_empty_of_forall_notMem fun t ht =>
      (small (t + a) (by linarith [ht.1])).not_ge ((aux_sym_2483 t).1 ht).2
    simp [e₁, e₂, e₃]

theorem eq_of_nnreal_lem_360 (m : AuxNs6375 N) (hx : x.AuxNs423) (h : x.AuxNs6217 I) {a : ℝ≥0} (ha : 0 < a)
    (first : ∀ t : ℝ, 0 < t → t ≤ a → x t = x a) :
    m.F x = (a • m.F (aux_sym_1917.F (x a))) ⊞₂ m.F (aux_sym_5108 a x) := by
  have ha' : (0 : ℝ) < a := ha
  have hY := h.pos a ha'
  have head : ((aux_sym_1917.F (x a)).aux_sym_226 a).AuxNs423 := aux_lem_12115.scale (aux_lem_23342 hY) ha'
  have h_step_12326 := (aux_lem_28911 hY).aux_sym_226 ha'
  obtain ⟨tail, h_step_8975⟩ := aux_lem_22490 h ha'.le
  have v₀ : ∀ t, 0 < t → ∃ s, x t = x s := fun t _ => ⟨t, rfl⟩
  have v₁ : ∀ t, 0 < t → ∃ s, (aux_sym_1917.F (x a)).aux_sym_226 a t = x s := fun t ht => by
    rw [aux_le_lem_3214 _ ha' ht]
    split_ifs
    exacts [⟨a, rfl⟩, h.high.imp fun _ e => e.symm]
  have v₂ : ∀ t, 0 < t → ∃ s, aux_sym_5108 a x t = x s := fun t ht => ⟨t + a, aux_eq_lem_3446 _ ht⟩
  rw [← ((AuxNs1559.aux_lem_53 m.mass aux_lem_12115 m.normal).2.1 _ (aux_lem_23342 hY)).2.2.2 a ha.ne']
  refine aux_eq_lem_14917 m hx head tail (aux_lem_27873 h.mono hx head h h_step_12326 v₀ v₁)
    (aux_lem_27873 h.mono hx tail h h_step_8975 v₀ v₂)
    (aux_lem_27873 h.mono head tail h_step_12326 h_step_8975 v₁ v₂) fun r hr => ?_
  rw [aux_lem_25330 hx h hr, aux_lem_25330 head h_step_12326 hr, aux_lem_25330 tail h_step_8975 hr, aux_eq_lem_9736 h ha' first hr]

end aux_sym_4249.AuxNs1997
