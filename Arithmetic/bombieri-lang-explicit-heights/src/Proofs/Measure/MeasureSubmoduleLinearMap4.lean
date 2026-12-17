module

public import Proofs.Measure.MeasureZmodPrime13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

section Frames
omit [Fact p.Prime]
def aux_sym_4519 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : aux_sym_2902 p j :=
  let t : aux_sym_7019 p j →ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j :=
    (Finsupp.lapply a).smulRight (aux_sym_253 b) + (Finsupp.lapply c).smulRight (aux_sym_253 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt]) (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩
theorem aux_eq_lem_3516 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : aux_sym_7019 p j) :
    (aux_sym_4519 p j h).1 x = x + (x a • aux_sym_253 b + x c • aux_sym_253 d) := rfl
def aux_sym_6844 (p j a b : ℕ) : aux_sym_2902 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩
theorem aux_eq_lem_14409 (a b l : ℕ) : (aux_sym_6844 p j a b).1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap a b l) := by simp [aux_sym_6844]

def auxDef_3582 (p j i : ℕ) : aux_sym_2902 p j := aux_sym_4519 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)
def auxDef_6922 (p j i : ℕ) : aux_sym_2902 p j := aux_sym_4519 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)
def auxDef_14117 (p j i : ℕ) : aux_sym_2902 p j := aux_sym_6844 p j 0 (2 * i + 2) * aux_sym_6844 p j 1 (2 * i + 3)

theorem aux_eq_lem_14646 (g h : aux_sym_2902 p j) (l : ℕ) : aux_sym_53 (g * h) l = g.1 (aux_sym_53 h l) := rfl
theorem aux_ne_lem_69 (i : ℕ) : aux_sym_53 (auxDef_3582 p j i) (2 * i + 2) = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧
    aux_sym_53 (auxDef_3582 p j i) (2 * i + 3) = aux_sym_253 1 + aux_sym_253 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → aux_sym_53 (auxDef_3582 p j i) l = aux_sym_253 l :=
  ⟨by rw [add_comm (aux_sym_253 0)]; simp [auxDef_3582, aux_eq_lem_3516], by rw [add_comm (aux_sym_253 1)]; simp [auxDef_3582, aux_eq_lem_3516], fun l h h' => by
    simp [auxDef_3582, aux_eq_lem_3516, h.symm, h'.symm]⟩
theorem aux_ne_zero_lem_973 (i : ℕ) : aux_sym_53 (auxDef_6922 p j i) 0 = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧ aux_sym_53 (auxDef_6922 p j i) 1 = aux_sym_253 1 + aux_sym_253 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → aux_sym_53 (auxDef_6922 p j i) l = aux_sym_253 l :=
  ⟨by simp [auxDef_6922, aux_eq_lem_3516], by simp [auxDef_6922, aux_eq_lem_3516], fun l h h' => by
    simp [auxDef_6922, aux_eq_lem_3516, h.symm, h'.symm]⟩
theorem aux_ne_zero_lem_183 (i : ℕ) : aux_sym_53 (auxDef_14117 p j i) 0 = aux_sym_253 (2 * i + 2) ∧ aux_sym_53 (auxDef_14117 p j i) 1 = aux_sym_253 (2 * i + 3) ∧
    aux_sym_53 (auxDef_14117 p j i) (2 * i + 2) = aux_sym_253 0 ∧ aux_sym_53 (auxDef_14117 p j i) (2 * i + 3) = aux_sym_253 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → aux_sym_53 (auxDef_14117 p j i) l = aux_sym_253 l := by
  simp +contextual [auxDef_14117, aux_eq_lem_14646, aux_eq_lem_14409, Equiv.swap_apply_def]
end Frames

theorem aux_eq_lem_9780 (g : aux_sym_2902 p j) (a : aux_sym_7019 p j) : aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g) (aux_sym_9634 a) = aux_sym_9634 (g.1 a) := eq_of_zmod_lem_98 aux_sym_5913 (aux_sym_2305 p j) g a
def auxDef_4650 (g : aux_sym_2902 p j) (a b : ℕ) : aux_sym_788 := ⟨aux_sym_7793 _ aux_sym_5913 g, aux_sym_1563 p j a b⟩
theorem aux_lem_12105 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) : (auxDef_4650 g a b).Is (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) := by
  rw [aux_sym_788.Is, ← aux_eq_lem_9780, ← aux_eq_lem_9780]
  exact (aux_eq_lem_11065 (aux_sym_7793 _ aux_sym_5913 g) (aux_sym_9334 p j a b)).trans (congrArg _ (aux_lem_31127 h).is)
theorem aux_eq_lem_13549 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) :
    (auxDef_4650 g a b).aux_sym_191 W = (auxDef_9214 aux_sym_5913 g a).aux_sym_191 W ⊞₂ (auxDef_9214 aux_sym_5913 g b).aux_sym_191 W :=
  (of_finset_lem_311 (aux_sym_7793 _ aux_sym_5913 g) (by simpa [aux_iff_lem_757] using h)).aux_sym_1207.2.1
theorem aux_lem_33160 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) : AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) := by
  rw [← aux_eq_lem_9780, ← aux_eq_lem_9780]
  exact (aux_lem_31127 h).aux_sym_4795.aux_decl_574 _

theorem aux_eq_lem_7011 (i : ℕ) : (auxDef_4650 (auxDef_3582 p j i) 0 1).aux_sym_191 W = auxDef_1906 W j (2 * i + 2) (2 * i + 3) := by
  have aux_sym_9758 : Renaming (aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i)).1 (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) := by
    refine (finsupp_i_union_of_zmod_lem aux_sym_5913 (aux_sym_2305 p j) (s := {2 * i + 2, 2 * i + 3}) fun l hl =>
      (aux_ne_lem_69 i).2.2 l (fun e => hl (by simp [e])) fun e => hl (by simp [e])).mono ?_
    have s₁ := Finsupp.support_add (g₁ := (aux_sym_253 0 : aux_sym_7019 p j)) (g₂ := aux_sym_253 (2 * i + 2))
    have s₂ := Finsupp.support_add (g₁ := (aux_sym_253 1 : aux_sym_7019 p j)) (g₂ := aux_sym_253 (2 * i + 3))
    have s₃ := fun l : ℕ => Finsupp.support_single_subset (a := l) (b := (1 : ZMod (p ^ (j + 1))))
    rw [← (aux_ne_lem_69 i).1] at s₁
    rw [← (aux_ne_lem_69 i).2.1] at s₂
    intro n hn
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hn
    obtain ⟨l, rfl | rfl, rfl⟩ | ⟨l, ⟨_, rfl | rfl, hl⟩, rfl⟩ := hn
    · simp [aux_sym_1563]
    · simp [aux_sym_1563]
    · rcases Finset.mem_union.1 (s₁ hl) with h | h <;> simp [aux_sym_1563, Finset.mem_singleton.1 (s₃ _ h)]
    · rcases Finset.mem_union.1 (s₂ hl) with h | h <;> simp [aux_sym_1563, Finset.mem_singleton.1 (s₃ _ h)]
  have s := (of_finset_lem_311 (aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i))
    (aux_lem_10111 (p := p) (j := j) (a := 0) (b := 1) (c := 2 * i + 2) (d := 2 * i + 3) (by omega))).aux_sym_1207 (W := W)
  rw [auxDef_4650, s.2.2, ← auxDef_4650, (aux_lem_12105 _ (by omega)).top,
    aux_sym_788.aux_eq_lem_13221 (B := ⟨_, _⟩) (B' := aux_sym_788.aux_decl_51 _) aux_sym_9758.eq_of_finset_lem_403.2,
    eq_of_finset_lem_426, (aux_ne_lem_69 i).1, (aux_ne_lem_69 i).2.1, aux_sym_9634, aux_sym_9634, aux_lem_32335, aux_lem_32335]
  rfl
theorem aux_lem_26292 (i : ℕ) : (auxDef_4650 (auxDef_3582 p j i) 0 1).Is (aux_sym_9334 p j 0 1) := by
  have := aux_lem_12105 (auxDef_3582 p j i) zero_ne_one
  rwa [(aux_ne_lem_69 i).2.2 0 (by omega) (by omega), (aux_ne_lem_69 i).2.2 1 (by omega) (by omega)] at this

theorem aux_iff_lem_1797 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : aux_sym_1797) : aux_sym_271 q l x = aux_sym_271 q l y ↔ x (aux_sym_225 q l) = y (aux_sym_225 q l) := by
  have : Setoid.ker (aux_sym_271 q l) x y ↔ aux_sym_3124 {aux_sym_225 q l} x y := by rw [aux_lem_19882 hq l]; rfl
  exact this.trans ⟨fun e => congrFun e ⟨_, Finset.mem_singleton_self _⟩,
    fun e => funext fun ⟨n, hn⟩ => by obtain rfl := Finset.mem_singleton.1 hn; exact e⟩

theorem aux_eq_lem_11798 {g : aux_sym_2902 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : aux_sym_53 g m = aux_sym_253 0) (h₁ : aux_sym_53 g m' = aux_sym_253 1)
    (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → aux_sym_53 g l = aux_sym_253 l) : (auxDef_4650 g 0 1).aux_sym_5928 = aux_sym_90 (aux_sym_1563 p j m m') := by
  obtain ⟨d, hd⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  have aux_sym_9758 := (of_zmod_lem_116 aux_sym_5913 (aux_sym_2305 p j) hd).aux_decl_130
  ext x y
  have named : ∀ l l', aux_sym_53 g l = aux_sym_253 l' → ((aux_sym_7793 _ aux_sym_5913 g).1.symm x (aux_sym_7388 p j l) = (aux_sym_7793 _ aux_sym_5913 g).1.symm y (aux_sym_7388 p j l) ↔
      x (aux_sym_7388 p j l') = y (aux_sym_7388 p j l')) := fun l l' e => by
    rw [← aux_iff_lem_1797 (aux_sym_2305 p j), ← aux_iff_lem_1797 (aux_sym_2305 p j), ← aux_eq_lem_1619, ← aux_eq_lem_1619]
    have := aux_eq_lem_9780 g (aux_sym_253 l)
    rw [show g.1 (aux_sym_253 l) = aux_sym_253 l' from e] at this
    rw [aux_sym_7866, aux_sym_7866, ← this]
    rfl
  have other : ∀ n, (∀ l, aux_sym_7388 p j l ≠ n) → ∀ z, (aux_sym_7793 _ aux_sym_5913 g).1.symm z n = z n := fun n hn z =>
    congrFun (aux_sym_9758.1 z) ⟨n, fun h => let ⟨l, _, e⟩ := Finset.mem_image.1 h; hn l e⟩
  have aux_sym_3399 : ∀ a b n, (∀ l, aux_sym_7388 p j l ≠ n) → n ∉ aux_sym_1563 p j a b := fun a b n hn h =>
    (Finset.mem_union.1 h).elim (fun e => hn a (Finset.mem_singleton.1 e).symm) fun e =>
      hn b (Finset.mem_singleton.1 e).symm
  have mem : ∀ a b l, aux_sym_7388 p j l ∉ aux_sym_1563 p j a b ↔ l ≠ a ∧ l ≠ b := fun a b l => by simp [aux_sym_1563, aux_iff_lem_757]
  refine ⟨fun e => funext fun n => ?_, fun e => funext fun n => ?_⟩ <;> obtain ⟨n, hn⟩ := n <;>
    by_cases hl : ∀ l, aux_sym_7388 p j l ≠ n
  · exact (other n hl x).symm.trans ((congrFun e ⟨n, aux_sym_3399 0 1 n hl⟩).trans (other n hl y))
  · obtain ⟨l, rfl⟩ : ∃ l, aux_sym_7388 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l 0 with rfl | l₀
    · exact (named m 0 h₀).1 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l₁
    · exact (named m' 1 h₁).1 (congrFun e ⟨_, (mem  _ _ _).2 (by omega)⟩)
    · exact (named l l (h l l₀ l₁ hn.1 hn.2)).1     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)
  · exact (other n hl x).trans ((congrFun e ⟨n, aux_sym_3399 m m' n hl⟩).trans (other n hl y).symm)
  · obtain ⟨l, rfl⟩ : ∃ l, aux_sym_7388 p j l = n := by simpa using hl
    have hn := (mem _ _ _).1 hn
    rcases eq_or_ne l m with rfl | l₀
    · exact (named l 0 h₀).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | l₁
    · exact (named l 1 h₁).2 (congrFun e ⟨_, (mem   _ _ _).2 (by omega)⟩)
    · exact (named l l (h l hn.1 hn.2 l₀ l₁)).2     (congrFun e ⟨_, (mem _ _ _).2 ⟨l₀, l₁⟩⟩)

omit [Fact p.Prime] in
theorem aux_lem_3416 (I : Finset aux_sym_247) : ∃ m, ∀ i ≥ m, Disjoint (aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) I := by
  refine ⟨I.sup Prod.snd, fun i hi => ?_⟩
  have : ∀ l, i < l → aux_sym_7388 p j l ∉ I := fun l hl h => by
    have : 2 * l ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) h
    omega
  simp [aux_sym_1563, this (2 * i + 2) (by omega), this (2 * i + 3) (by omega)]

theorem aux_eq_lem_1237 (g : aux_sym_2902 p j) (a : ℕ) (θ : ℝ≥0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single a (-(θ : ℝ))) = θ • (auxDef_9214 aux_sym_5913 g a).aux_sym_191 W := by
  rcases eq_or_ne θ 0 with rfl | h
  · simp [aux_sym_318, aux_sym_4518]
  · rw [aux_sym_318, Finsupp.support_single _ (by simpa using h), aux_eq_lem_3505 (Finset.mem_singleton_self a) (by simp)]
    simp [aux_sym_5807, Real.toNNReal_of_nonpos]

def aux_sym_5783 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)
theorem eq_of_nnreal_finset_lem_17 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) : aux_sym_5783 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [aux_sym_5783, Finsupp.finsetSum_apply, Finsupp.single_apply]
theorem finsupp_eq_of_nnreal_lem_3 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) : aux_sym_5783 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) :=
  Finset.sum_pair h
abbrev aux_sym_5458 (g : aux_sym_2902 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s)
omit [Fact p.Prime] in
theorem aux_eq_lem_8419 {g g' : aux_sym_2902 p j} {a b a' b' : ℕ} (h : aux_sym_53 g a = aux_sym_53 g' a') (h' : aux_sym_53 g b = aux_sym_53 g' b') :
    aux_sym_5458 g {a, b} = aux_sym_5458 g' {a', b'} := by simp only [aux_sym_5458, Finset.coe_pair, Set.image_pair, h, h']
omit [Fact p.Prime] in
theorem aux_sym_1381 (g : aux_sym_2902 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : aux_sym_53 g l ∈ aux_sym_5458 g s := Submodule.subset_span ⟨l, h, rfl⟩
omit [Fact p.Prime] in
theorem aux_eq_lem_7846 {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, aux_sym_53 g l ∈ aux_sym_5458 g' s') (h' : ∀ l ∈ s', aux_sym_53 g' l ∈ aux_sym_5458 g s) :
    aux_sym_5458 g s = aux_sym_5458 g' s' :=
  le_antisymm (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl))
    (Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h' l hl))
def aux_sym_7765 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F := closure {x | AuxNs1563 G g (aux_sym_5783 s ϱ) x}

theorem aux_sym_7765.aux_mem_lem_920 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F} (h : x ∈ aux_sym_7765 G g s ϱ) : x ∈ auxDef_14229 G g :=
  closure_mono (fun _ hx => by exact ⟨_, hx⟩) h
theorem aux_mem_lem_1884 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : AuxNs1563 G g β x) : x ∈ auxDef_14229 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}
include h hG
theorem aux_lem_23856 (e : aux_sym_5458 g s = aux_sym_5458 g' s') (hx : AuxNs1563 G g (aux_sym_5783 s ϱ) x) : AuxNs1563 G g' (aux_sym_5783 s' ϱ) x :=
  hx.congr h hG (eq_of_submodule_zmod_lem_3 h hG g g' s s' e ϱ _ _ (eq_of_nnreal_finset_lem_17 s ϱ) (eq_of_nnreal_finset_lem_17 s' ϱ))
theorem aux_sym_7765.aux_sym_251 (e : aux_sym_5458 g s = aux_sym_5458 g' s') (hx : x ∈ aux_sym_7765 G g s ϱ) : x ∈ aux_sym_7765 G g' s' ϱ :=
  closure_mono (fun _ hx => aux_lem_23856 h hG e hx) hx
theorem aux_sym_7765.move (hx : x ∈ aux_sym_7765 G g s ϱ) (g' : aux_sym_2902 p j) : aux_sym_7793 _ aux_sym_5913 g' • x ∈ aux_sym_7765 G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul _ (aux_sym_7793 _ aux_sym_5913 g')).continuous hx fun _ hx => hx.move h hG g'
theorem aux_sym_7765.box (hd : Disjoint s s') (hx : x ∈ aux_sym_7765 G g s ϱ) (hy : y ∈ aux_sym_7765 G g s' ϱ) : x ⊞₂ y ∈ aux_sym_7765 G g (s ∪ s') ϱ :=
  map_mem_closure₂ (f := (· ⊞₂ ·)) continuous_lem_69 hx hy fun _ hx _ hy => by
    rw [Set.mem_ofPred_eq, aux_sym_5783, Finset.sum_union hd]
    exact hx.box h hG hy

end aux_sym_4249.aux_sym_1256.AuxNs2796
