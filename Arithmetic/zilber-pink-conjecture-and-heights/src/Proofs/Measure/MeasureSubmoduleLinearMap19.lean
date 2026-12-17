module

public import Proofs.Measure.MeasureZmodPrime165

import Proofs.LinearMap.LinearMapZmodFinsetEq

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (move aux_sym_191)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_1069 (aux_lem_25213)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_1069
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6756
export _root_.aux_sym_4249.aux_sym_1256.AuxNs6756 (aux_iff_lem_1797)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs6756
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_14066 finsupp_i_union_of_zmod_lem)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ}

section Frames

omit [Fact p.Prime]

def aux_sym_4519 (p j : ℕ) {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) : aux_sym_2902 p j :=
  let t : aux_sym_7019 p j →ₗ[ZMod (p ^ (j + 1))] aux_sym_7019 p j :=
    (Finsupp.lapply a).smulRight (aux_sym_253 b) + (Finsupp.lapply c).smulRight (aux_sym_253 d)
  have tt : ∀ x, t (t x) = 0 := fun x => by simp [t, h.1, h.2.1, h.2.2.1, h.2.2.2]
  ⟨LinearEquiv.ofLinearMap (1 + t) (1 - t) (LinearMap.ext fun x => by simp [tt])
      (LinearMap.ext fun x => by simp [tt]),
    (eventually_gt_atTop (max a c)).mono fun n hn => by
      simp [t, (max_lt_iff.1 hn).1.ne, (max_lt_iff.1 hn).2.ne]⟩

theorem aux_eq_lem_3516 {a b c d : ℕ} (h : a ≠ b ∧ a ≠ d ∧ c ≠ b ∧ c ≠ d) (x : aux_sym_7019 p j) :
    (aux_sym_4519 p j h).1 x = x + (x a • aux_sym_253 b + x c • aux_sym_253 d) := rfl

def aux_sym_6844 (p j a b : ℕ) : aux_sym_2902 p j :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), (eventually_gt_atTop (max a b)).mono fun n hn => by
    simp [Equiv.swap_apply_of_ne_of_ne (max_lt_iff.1 hn).1.ne' (max_lt_iff.1 hn).2.ne']⟩

theorem aux_eq_lem_14409 (a b l : ℕ) : (aux_sym_6844 p j a b).1 (aux_sym_253 l) = aux_sym_253 (Equiv.swap a b l) := by
  simp [aux_sym_6844]

def auxDef_3582 (p j i : ℕ) : aux_sym_2902 p j :=
  aux_sym_4519 p j (a := 2 * i + 2) (b := 0) (c := 2 * i + 3) (d := 1) (by omega)

def auxDef_6922 (p j i : ℕ) : aux_sym_2902 p j :=
  aux_sym_4519 p j (a := 0) (b := 2 * i + 2) (c := 1) (d := 2 * i + 3) (by omega)

def auxDef_14117 (p j i : ℕ) : aux_sym_2902 p j := aux_sym_6844 p j 0 (2 * i + 2) * aux_sym_6844 p j 1 (2 * i + 3)

theorem aux_eq_lem_14646 (g h : aux_sym_2902 p j) (l : ℕ) : aux_sym_53 (g * h) l = g.1 (aux_sym_53 h l) := rfl

theorem aux_ne_lem_69 (i : ℕ) : aux_sym_53 (auxDef_3582 p j i) (2 * i + 2) = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧
    aux_sym_53 (auxDef_3582 p j i) (2 * i + 3) = aux_sym_253 1 + aux_sym_253 (2 * i + 3) ∧
    ∀ l, l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → aux_sym_53 (auxDef_3582 p j i) l = aux_sym_253 l := by
  have a₁ : 2 + 2 * i ≠ 2 * i + 3 := by omega
  have a₂ : 2 * i + 3 ≠ 2 + 2 * i := by omega
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;>
    simp [aux_sym_53, auxDef_3582, aux_eq_lem_3516, Finsupp.single_apply, a₁, a₂, add_comm]
  rw [if_neg (by omega), if_neg h₂, add_zero]

theorem aux_ne_zero_lem_973 (i : ℕ) :
    aux_sym_53 (auxDef_6922 p j i) 0 = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧ aux_sym_53 (auxDef_6922 p j i) 1 = aux_sym_253 1 + aux_sym_253 (2 * i + 3) ∧
    ∀ l, l ≠ 0 → l ≠ 1 → aux_sym_53 (auxDef_6922 p j i) l = aux_sym_253 l := by
  refine ⟨?_, ?_, fun l h₁ h₂ => ?_⟩ <;> simp [aux_sym_53, auxDef_6922, aux_eq_lem_3516, *]

theorem aux_ne_zero_lem_183 (i : ℕ) :
    aux_sym_53 (auxDef_14117 p j i) 0 = aux_sym_253 (2 * i + 2) ∧ aux_sym_53 (auxDef_14117 p j i) 1 = aux_sym_253 (2 * i + 3) ∧
    aux_sym_53 (auxDef_14117 p j i) (2 * i + 2) = aux_sym_253 0 ∧ aux_sym_53 (auxDef_14117 p j i) (2 * i + 3) = aux_sym_253 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → aux_sym_53 (auxDef_14117 p j i) l = aux_sym_253 l := by
  refine ⟨?_, ?_, ?_, ?_, fun l h₁ h₂ h₃ h₄ => ?_⟩ <;>
    simp [auxDef_14117, aux_eq_lem_14646, aux_eq_lem_14409, Equiv.swap_apply_def, *]

end Frames

theorem aux_eq_lem_9780 (g : aux_sym_2902 p j) (a : aux_sym_7019 p j) : aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g) (aux_sym_9634 a) = aux_sym_9634 (g.1 a) :=
  eq_of_zmod_lem_98 aux_sym_5913 (aux_sym_2305 p j) g a

def auxDef_4650 (g : aux_sym_2902 p j) (a b : ℕ) : aux_sym_788 := ⟨aux_sym_7793 _ aux_sym_5913 g, aux_sym_1563 p j a b⟩

private theorem aux_eq_lem_9694 (g : aux_sym_2902 p j) (a b : ℕ) :
    aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g) (aux_sym_352 (aux_sym_7866 p j a) (aux_sym_7866 p j b)) = aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b)) := by
  simp only [aux_sym_53, ← aux_eq_lem_9780]; rfl

theorem aux_lem_12105 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) :
    (auxDef_4650 g a b).Is (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) := by
  simpa [aux_sym_788.move, aux_sym_788.aux_decl_51, auxDef_4650, aux_eq_lem_9694] using
    aux_sym_1069.aux_lem_25213 (aux_lem_31127 (p := p) (j := j) h).is (aux_sym_7793 _ aux_sym_5913 g)

theorem aux_eq_lem_13549 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) :
    (auxDef_4650 g a b).aux_sym_191 W = (auxDef_9214 aux_sym_5913 g a).aux_sym_191 W ⊞₂ (auxDef_9214 aux_sym_5913 g b).aux_sym_191 W := by
  simp only [aux_sym_788.aux_sym_191, auxDef_4650, auxDef_9214, aux_sym_1563]
  rw [aux_eq_lem_14066 (by simpa [aux_iff_lem_757 (p := p) (j := j)] using h)]
  exact W.aux_eq_lem_10995 _ _ _

theorem aux_lem_33160 (g : aux_sym_2902 p j) {a b : ℕ} (h : a ≠ b) :
    AuxNs2909 (aux_sym_352 (aux_sym_9634 (aux_sym_53 g a)) (aux_sym_9634 (aux_sym_53 g b))) :=
  aux_eq_lem_9694 g a b ▸ (aux_lem_31127 (p := p) (j := j) h).aux_sym_4795.aux_decl_574 (aux_sym_7793 _ aux_sym_5913 g)

theorem aux_eq_lem_7011 (i : ℕ) : (auxDef_4650 (auxDef_3582 p j i) 0 1).aux_sym_191 W = auxDef_1906 W j (2 * i + 2) (2 * i + 3) := by
  have aux_sym_5952 := aux_lem_31127 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have hd : Disjoint (aux_sym_1563 p j 0 1) (aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) :=
    aux_lem_10111 (by omega)
  have hR : Renaming (aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i)).1
      (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) := by
    refine (finsupp_i_union_of_zmod_lem aux_sym_5913 (aux_sym_2305 p j) (s := {0, 1, 2 * i + 2, 2 * i + 3})
      fun l hl => ?_).mono ?_
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      exact (aux_ne_lem_69 i).2.2 l (by omega) (by omega)
    · intro n hn
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hn
      obtain ⟨l, hl, rfl⟩ | ⟨l, ⟨k, hk, hl⟩, rfl⟩ := hn
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with rfl | rfl | rfl | rfl <;> simp [aux_sym_1563, aux_sym_7388]
      · simp only [auxDef_3582, aux_eq_lem_3516, Finsupp.mem_support_iff, Finsupp.add_apply,
          Finsupp.smul_apply, Finsupp.single_apply, Finset.mem_insert,
          Finset.mem_singleton] at hk hl
        rcases hk with rfl | rfl | rfl | rfl <;> split_ifs at hl <;> simp_all [aux_sym_1563, aux_sym_7388]
  simp only [aux_sym_788.aux_sym_191, auxDef_4650]
  rw [aux_sym_5952.aux_eq_lem_14088 hd]
  have aux_sym_1319 : aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i) • finsetDef_215 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) =
      finsetDef_215 W (aux_sym_1563 p j 0 1 ∪ aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) :=
    (aux_sym_788.aux_eq_lem_13221 (B := ⟨_, _⟩) (B' := aux_sym_788.aux_decl_51 _) hR.eq_of_finset_lem_403.2).trans (one_smul _ _)
  rw [show ∀ (g : auxDef_4947) (x y : W.M.F), g • (x ⊞₂ y) = g • x ⊞₂ g • y from W.aux_eq_lem_10995, aux_sym_1319,
    aux_sym_7913 _ aux_sym_5952.is.aux_decl_367, auxDef_1906, finsetDef_306]
  congr 2
  rw [aux_eq_lem_9694, (aux_ne_lem_69 i).1, (aux_ne_lem_69 i).2.1]
  funext ω
  exact Prod.ext (by simp [aux_lem_32335]) (by simp [aux_lem_32335])

theorem aux_lem_26292 (i : ℕ) : (auxDef_4650 (auxDef_3582 p j i) 0 1).Is (aux_sym_9334 p j 0 1) := by
  have := aux_lem_12105 (auxDef_3582 p j i) (a := 0) (b := 1) zero_ne_one
  rwa [(aux_ne_lem_69 i).2.2 0 (by omega) (by omega), (aux_ne_lem_69 i).2.2 1 (by omega) (by omega)] at this

theorem aux_iff_lem_1797 {q : ℕ} (hq : 2 ≤ q) (l : ℕ) (x y : aux_sym_1797) :
    aux_sym_271 q l x = aux_sym_271 q l y ↔ x (aux_sym_225 q l) = y (aux_sym_225 q l) :=
  AuxNs6756.aux_iff_lem_1797 hq

theorem aux_eq_lem_11798 {g : aux_sym_2902 p j} {m m' : ℕ} (hm : 2 ≤ m ∧ 2 ≤ m') (h₀ : aux_sym_53 g m = aux_sym_253 0)
    (h₁ : aux_sym_53 g m' = aux_sym_253 1) (h : ∀ l, l ≠ 0 → l ≠ 1 → l ≠ m → l ≠ m' → aux_sym_53 g l = aux_sym_253 l) :
    (auxDef_4650 g 0 1).aux_sym_5928 = aux_sym_90 (aux_sym_1563 p j m m') := by
  obtain ⟨d, hd⟩ := (AuxNs4788.eventually_filter_lem_39 g).exists
  set σ := (aux_sym_7793 _ aux_sym_5913 g).1.symm
  have h_step_24481 : ∀ n, (∀ l, aux_sym_7388 p j l ≠ n) → ∀ z, σ z n = z n := fun n hn z =>
    congrFun ((of_zmod_lem_116 aux_sym_5913 (aux_sym_2305 p j) hd).aux_decl_130.1 z) ⟨n, fun hm => by
      obtain ⟨l, _, e⟩ := Finset.mem_image.1 hm; exact hn l e⟩
  have aux_sym_864 : ∀ {l l'}, aux_sym_53 g l = aux_sym_253 l' → ∀ x y : aux_sym_1797,
      (σ x (aux_sym_7388 p j l) = σ y (aux_sym_7388 p j l) ↔ x (aux_sym_7388 p j l') = y (aux_sym_7388 p j l')) := fun {l l'} e x y => by
    rw [← aux_iff_lem_1797 (aux_sym_2305 p j), ← aux_iff_lem_1797 (aux_sym_2305 p j), ← aux_eq_lem_1619, ← aux_eq_lem_1619]
    have t := aux_eq_lem_9780 g (aux_sym_253 l)
    rw [show g.1 (aux_sym_253 l) = aux_sym_253 l' from e] at t
    rw [aux_sym_7866, aux_sym_7866, ← t]; rfl
  have h_step_38216 : ∀ {a b n}, (∀ l, aux_sym_7388 p j l ≠ n) → n ∉ aux_sym_1563 p j a b := fun hn => by
    simp [aux_sym_1563, fun l => (hn l).symm]
  have out : ∀ {a b l}, aux_sym_7388 p j l ∉ aux_sym_1563 p j a b ↔ l ≠ a ∧ l ≠ b := by simp [aux_sym_1563, aux_iff_lem_757]
  ext x y
  constructor <;> intro e <;> funext ⟨n, hn⟩ <;>
    rcases em (∃ l, aux_sym_7388 p j l = n) with ⟨l, rfl⟩ | hl <;>
    try (push_neg at hl; simpa [auxDef_4650, σ, h_step_24481 n hl] using congrFun e ⟨n, h_step_38216 hl⟩)
  · obtain ⟨la, lb⟩ := out.1 hn
    rcases eq_or_ne l 0 with rfl | aux_sym_7933
    · exact (aux_sym_864 h₀ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l 1 with rfl | l1
    · exact (aux_sym_864 h₁ x y).1 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (aux_sym_864 (h l aux_sym_7933 l1 la lb) x y).1 (congrFun e ⟨_, out.2 ⟨aux_sym_7933, l1⟩⟩)
  · obtain ⟨aux_sym_7933, l1⟩ := out.1 hn
    rcases eq_or_ne l m with rfl | lm
    · exact (aux_sym_864 h₀ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    rcases eq_or_ne l m' with rfl | h_step_23911
    · exact (aux_sym_864 h₁ x y).2 (congrFun e ⟨_, out.2 (by omega)⟩)
    exact (aux_sym_864 (h l aux_sym_7933 l1 lm h_step_23911) x y).2 (congrFun e ⟨_, out.2 ⟨lm, h_step_23911⟩⟩)

omit [Fact p.Prime] in
theorem aux_lem_3416 (I : Finset aux_sym_247) :
    ∃ m, ∀ i ≥ m, Disjoint (aux_sym_1563 p j (2 * i + 2) (2 * i + 3)) I := by
  have hE : ∀ l, aux_sym_5913 l = 2 * l := fun _ => rfl
  refine ⟨I.sup Prod.snd + 1, fun i hi => Finset.disjoint_left.2 fun n hn hI => ?_⟩
  have h₁ : n.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hI
  simp only [aux_sym_1563, Finset.mem_union, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl <;> simp only [aux_sym_7388, aux_sym_225, hE] at h₁ <;> omega

theorem aux_eq_lem_1237 (g : aux_sym_2902 p j) (a : ℕ) (θ : ℝ≥0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single a (-(θ : ℝ))) = θ • (auxDef_9214 aux_sym_5913 g a).aux_sym_191 W := by
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp [aux_sym_318, aux_sym_4518]
  · rw [aux_sym_318, Finsupp.support_single_ne_zero _ (by simpa using hθ)]
    simp [aux_sym_4518, aux_sym_5807, Real.toNNReal_eq_zero.2 (by simp : -(θ : ℝ) ≤ 0)]

def aux_sym_5783 (s : Finset ℕ) (ϱ : ℝ≥0) : ℕ →₀ ℝ := ∑ i ∈ s, Finsupp.single i (ϱ : ℝ)

theorem eq_of_nnreal_finset_lem_17 (s : Finset ℕ) (ϱ : ℝ≥0) (i : ℕ) :
    aux_sym_5783 s ϱ i = if i ∈ s then (ϱ : ℝ) else 0 := by
  simp [aux_sym_5783, Finsupp.finsetSum_apply, Finsupp.single_apply]

theorem finsupp_eq_of_nnreal_lem_3 {a b : ℕ} (h : a ≠ b) (ϱ : ℝ≥0) :
    aux_sym_5783 {a, b} ϱ = Finsupp.single a (ϱ : ℝ) + Finsupp.single b (ϱ : ℝ) := by
  simp [aux_sym_5783, Finset.sum_pair h]

abbrev aux_sym_5458 (g : aux_sym_2902 p j) (s : Finset ℕ) := Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' s)

omit [Fact p.Prime] in
theorem aux_eq_lem_8419 {g g' : aux_sym_2902 p j} {a b a' b' : ℕ} (h : aux_sym_53 g a = aux_sym_53 g' a') (h' : aux_sym_53 g b = aux_sym_53 g' b') :
    aux_sym_5458 g {a, b} = aux_sym_5458 g' {a', b'} := by
  simp [aux_sym_5458, Set.image_insert_eq, h, h']

omit [Fact p.Prime] in
theorem aux_sym_1381 (g : aux_sym_2902 p j) {s : Finset ℕ} {l : ℕ} (h : l ∈ s) : aux_sym_53 g l ∈ aux_sym_5458 g s :=
  Submodule.subset_span ⟨l, h, rfl⟩

omit [Fact p.Prime] in
theorem aux_eq_lem_7846 {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} (h : ∀ l ∈ s, aux_sym_53 g l ∈ aux_sym_5458 g' s')
    (h' : ∀ l ∈ s', aux_sym_53 g' l ∈ aux_sym_5458 g s) : aux_sym_5458 g s = aux_sym_5458 g' s' :=
  le_antisymm (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h l hl)
    (Submodule.span_le.2 fun _ ⟨l, hl, e⟩ => e ▸ h' l hl)

def aux_sym_7765 (G : aux_sym_6687 W j) (g : aux_sym_2902 p j) (s : Finset ℕ) (ϱ : ℝ≥0) : Set W.M.F :=
  closure {x | AuxNs1563 G g (aux_sym_5783 s ϱ) x}

theorem aux_sym_7765.aux_mem_lem_920 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {s : Finset ℕ} {ϱ : ℝ≥0} {x : W.M.F}
    (h : x ∈ aux_sym_7765 G g s ϱ) : x ∈ auxDef_14229 G g :=
  closure_mono (fun y (hy : AuxNs1563 G g (aux_sym_5783 s ϱ) y) => (⟨aux_sym_5783 s ϱ, hy⟩ : ∃ β, AuxNs1563 G g β y)) h

theorem aux_mem_lem_1884 {G : aux_sym_6687 W j} {g : aux_sym_2902 p j} {β : ℕ →₀ ℝ} {x : W.M.F} (h : AuxNs1563 G g β x) :
    x ∈ auxDef_14229 G g :=
  subset_closure ⟨_, h⟩

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} (h : aux_sym_5591 p η l) {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
  {g g' : aux_sym_2902 p j} {s s' : Finset ℕ} {ϱ : ℝ≥0} {x y : W.M.F}

include h hG

theorem aux_lem_23856 (e : aux_sym_5458 g s = aux_sym_5458 g' s') (hx : AuxNs1563 G g (aux_sym_5783 s ϱ) x) : AuxNs1563 G g' (aux_sym_5783 s' ϱ) x :=
  hx.congr h hG (eq_of_submodule_zmod_lem_3 h hG g g' s s' e ϱ _ _ (eq_of_nnreal_finset_lem_17 s ϱ) (eq_of_nnreal_finset_lem_17 s' ϱ))

theorem aux_sym_7765.aux_sym_251 (e : aux_sym_5458 g s = aux_sym_5458 g' s') (hx : x ∈ aux_sym_7765 G g s ϱ) : x ∈ aux_sym_7765 G g' s' ϱ :=
  closure_mono (fun _ hy => aux_lem_23856 h hG e hy) hx

theorem aux_sym_7765.move (hx : x ∈ aux_sym_7765 G g s ϱ) (g' : aux_sym_2902 p j) : aux_sym_7793 _ aux_sym_5913 g' • x ∈ aux_sym_7765 G (g' * g) s ϱ :=
  map_mem_closure (isometry_smul W.M.F (aux_sym_7793 _ aux_sym_5913 g')).continuous hx fun y hy =>
    hy.move h hG g'

theorem aux_sym_7765.box (hd : Disjoint s s') (hx : x ∈ aux_sym_7765 G g s ϱ) (hy : y ∈ aux_sym_7765 G g s' ϱ) :
    x ⊞₂ y ∈ aux_sym_7765 G g (s ∪ s') ϱ := by
  rw [aux_sym_7765, show aux_sym_5783 (s ∪ s') ϱ = aux_sym_5783 s ϱ + aux_sym_5783 s' ϱ by simp [aux_sym_5783, Finset.sum_union hd]]
  exact map_mem_closure₂ continuous_lem_69 hx hy fun a ha b hb => ha.box h hG hb

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
