module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs4

structure CoreArithmeticNs3616 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (I B : Finset CombinatoricsGraphNs16) : Prop where
  core_arithmetic_exists_lem_1016 : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 B
  prop_fld_552 : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred B

private theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace CoreArithmeticNs3616
variable {g g' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {I B B' : Finset CombinatoricsGraphNs16}

theorem mul (h' : CoreArithmeticNs3616 g' B B') (h : CoreArithmeticNs3616 g I B) : CoreArithmeticNs3616 (g' * g) I B' :=
  ⟨by rw [ConvexMeasureNs106.move_mul, h.core_arithmetic_exists_lem_1016, h'.core_arithmetic_exists_lem_1016], by rw [ConvexMeasureNs106.move_mul, h.prop_fld_552, h'.prop_fld_552]⟩

theorem core_arithmetic_eq_lem_90 (h : CoreArithmeticNs3616 g I B) : CoreArithmeticNs3616 g⁻¹ B I :=
  ⟨by rw [← h.core_arithmetic_exists_lem_1016, ← ConvexMeasureNs106.move_mul, inv_mul_cancel, ConvexMeasureNs106.ideal_eq_lem_112],
    by rw [← h.prop_fld_552, ← ConvexMeasureNs106.move_mul, inv_mul_cancel, ConvexMeasureNs106.ideal_eq_lem_112]⟩

theorem combinatorics_graph_eq_lem_2312 (h : CoreArithmeticNs3616 g I B) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) : (x.move g).ConvexMeasureNs1992 B :=
  hx.move h.core_arithmetic_exists_lem_1016 h.prop_fld_552

theorem combinatorics_graph_iff_lem_490 (h : CoreArithmeticNs3616 g I B) {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← combinatorics_graph_iff_lem_488, ← combinatorics_graph_iff_lem_488, ← h.core_arithmetic_exists_lem_1016]
  show coreArithmeticDef_826 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end CoreArithmeticNs3616

private theorem combinatorics_graph_eq_lem_186 {B : Finset CombinatoricsGraphNs16} {g g' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)}
    (h₁ : ∀ ω, coreArithmeticDef_826 B (g.symm ω) (g'.symm ω)) (h₂ : (IsTensorLiouvilleLtPred B).move g = (IsTensorLiouvilleLtPred B).move g')
    {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 B) : x.move g = x.move g' := by
  have key : ∀ Y : ConvexMeasureNs106 CombinatoricsGraphNs16, coreArithmeticDef_826 B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show ConvexMeasureNs106.move g (x t) = ConvexMeasureNs106.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, ConvexMeasureNs106.convex_measure_eq_lem_182, ConvexMeasureNs106.convex_measure_eq_lem_182, h₂, key (x.core_arithmetic_eq_lem_110 B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {B B' : Finset CombinatoricsGraphNs16}

private def combinatoricsGraphDef_134 (u : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (B B' : Finset CombinatoricsGraphNs16) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : ConvexMeasureStruct2 CombinatoricsGraphNs16 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem disjoint_mem_lem {n : CombinatoricsGraphNs16} (hn : n ∈ B') (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_134 u B B' ω n = u ω n := by simp [combinatoricsGraphDef_134, hn]

private theorem combinatorics_graph_eq_of_disjoint_lem_14 (hd : Disjoint B B') {n : CombinatoricsGraphNs16} (hn : n ∈ B) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_134 u B B' ω n = u⁻¹ ω n := by simp [combinatoricsGraphDef_134, hn, Finset.disjoint_left.1 hd hn]

private theorem combinatorics_graph_eq_lem_1530 {n : CombinatoricsGraphNs16} (hn : n ∉ B) (hn' : n ∉ B') (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_134 u B B' ω n = ω n := by simp [combinatoricsGraphDef_134, hn, hn']

private theorem combinatorics_graph_prop_of_disjoint_lem_8 (hu : CoreArithmeticNs3616 u B B') (hd : Disjoint B B') :
    Function.Involutive (combinatoricsGraphDef_134 u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [disjoint_mem_lem h', hu.combinatorics_graph_iff_lem_490.2 (fun m hm => combinatorics_graph_eq_of_disjoint_lem_14 hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [combinatorics_graph_eq_of_disjoint_lem_14 hd h, hu.core_arithmetic_eq_lem_90.combinatorics_graph_iff_lem_490.2 (fun m hm => disjoint_mem_lem hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [combinatorics_graph_eq_lem_1530 h h', combinatorics_graph_eq_lem_1530 h h']

theorem CoreArithmeticNs3616.combinatorics_graph_eq_of_disjoint_lem_38 (hu : CoreArithmeticNs3616 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 B → x.move h = x.move u := by
  have hi := combinatorics_graph_prop_of_disjoint_lem_8 hu hd
  refine ⟨⟨combinatoricsGraphDef_134 u B B', combinatoricsGraphDef_134 u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => combinatorics_graph_eq_lem_186 (fun ω => ?_) ?_ hx⟩
  · show IsTensorLiouvilleLtPred (B ∪ B') (combinatoricsGraphDef_134 u B B' ω) ω
    refine combinatorics_graph_iff_lem_384.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact combinatorics_graph_eq_lem_1530 hn.1 hn.2 ω
  · show coreArithmeticDef_826 (B ∪ B') (combinatoricsGraphDef_134 u B B' ω) (combinatoricsGraphDef_134 u B B' ω')
    have h_step_hyp_25444 := combinatorics_graph_iff_lem_488.1 hω
    refine combinatorics_graph_iff_lem_488.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [combinatorics_graph_eq_of_disjoint_lem_14 hd hn, combinatorics_graph_eq_of_disjoint_lem_14 hd hn]
      exact hu.core_arithmetic_eq_lem_90.combinatorics_graph_iff_lem_490.2 (fun m hm => h_step_hyp_25444 m (Finset.mem_union_right _ hm)) n hn
    · rw [disjoint_mem_lem hn, disjoint_mem_lem hn]
      exact hu.combinatorics_graph_iff_lem_490.2 (fun m hm => h_step_hyp_25444 m (Finset.mem_union_left _ hm)) n hn
  · exact combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_eq_of_disjoint_lem_14 hd hn ω
  · rw [hu.prop_fld_552]
    ext a b
    show IsTensorLiouvilleLtPred B (combinatoricsGraphDef_134 u B B' a) (combinatoricsGraphDef_134 u B B' b) ↔ IsTensorLiouvilleLtPred B' a b
    rw [combinatorics_graph_iff_lem_384, combinatorics_graph_iff_lem_384]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.combinatorics_graph_iff_lem_490.1 (fun m hm => ?_) n hB
        rw [← disjoint_mem_lem hm, ← disjoint_mem_lem hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [combinatorics_graph_eq_lem_1530 hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [disjoint_mem_lem hB', disjoint_mem_lem hB']
        exact hu.combinatorics_graph_iff_lem_490.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [combinatorics_graph_eq_lem_1530 hn hB', combinatorics_graph_eq_lem_1530 hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {B B' : A → Finset CombinatoricsGraphNs16}

private theorem combinatorics_graph_eq_of_disjoint_lem_4 (hu : ∀ a ∈ s, CoreArithmeticNs3616 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.mvpoly_poly_eq_lem _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).combinatorics_graph_eq_of_disjoint_lem_38
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [ConvexMeasureNs406.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).combinatorics_graph_eq_lem_2312 hx).convex_measure_eq_of_disjoint_lem_18 hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.convex_measure_eq_of_disjoint_lem_18 hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem combinatorics_graph_eq_of_disjoint_lem_24 (hu : ∀ a ∈ s, CoreArithmeticNs3616 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, ConvexMeasureNs1526 h ∧ ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, h_step_hyp_15418, hfix⟩ := PlacedTensorLiouville.disjoint_eq_lem_2 (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, h_lt_hyp_1256⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, CoreArithmeticNs3616 w (B a) ((B a).image σ) := fun a => ⟨(h_lt_hyp_1256 _).1, (h_lt_hyp_1256 _).2⟩
  have core_arithmetic_eq_lem_5888 : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (h_step_hyp_15418.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := combinatorics_graph_eq_of_disjoint_lem_4 (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).core_arithmetic_eq_lem_90)
    (fun a ha => core_arithmetic_eq_lem_5888 a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, core_arithmetic_eq_lem_5888 a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(core_arithmetic_eq_lem_5888 b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, ConvexMeasureNs1526.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [ConvexMeasureNs406.move_mul, hm₂ a ha _ ((hwc a).combinatorics_graph_eq_lem_2312 hx), ← ConvexMeasureNs406.move_mul, inv_mul_cancel_right]

def CombinatoricsGraphSwapNs2 (φ : ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16) (I B : Finset CombinatoricsGraphNs16) : Prop :=
  ∃ g, ConvexMeasureNs1526 g ∧ CoreArithmeticNs3616 g I B ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → φ x = x.move g

namespace CombinatoricsGraphSwapNs2
variable {φ φ' : ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16} {I B B' : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem combinatorics_graph_eq_lem_2312 (h : CombinatoricsGraphSwapNs2 φ I B) (hx : x.ConvexMeasureNs1992 I) : (φ x).ConvexMeasureNs1992 B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.combinatorics_graph_eq_lem_2312 hx

theorem norm (h : CombinatoricsGraphSwapNs2 φ I B) (hx : x.ConvexMeasureNs1992 I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨I, hx⟩ hg

theorem comp (h' : CombinatoricsGraphSwapNs2 φ' B B') (h : CombinatoricsGraphSwapNs2 φ I B) : CombinatoricsGraphSwapNs2 (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.combinatorics_graph_eq_lem_2312 hx), ConvexMeasureNs406.move_mul]
end CombinatoricsGraphSwapNs2

theorem combinatorics_graph_eq_lem_1694 (c : ℕ) (I : Finset CombinatoricsGraphNs16) : CombinatoricsGraphSwapNs2 (ConvexMeasureNs406.IsSumEqPred c) I (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := convex_measure_eq_lem_6410 c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem combinatorics_graph_prop_lem_1004 {m : ℕ} (c : ConvexMeasureNs2000 m) (j : Fin m) (k : Fin (c.q j)) :
    CombinatoricsGraphSwapNs2 (ConvexMeasureNs406.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.core_arithmetic_exists_lem_1016 j k, c.prop_fld_552 j k⟩, fun _ _ => rfl⟩

theorem combinatorics_graph_eq_of_disjoint_lem_32 {I : A → Finset CombinatoricsGraphNs16} {φ φ' : A → ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ a ∈ s, CombinatoricsGraphSwapNs2 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, CombinatoricsGraphSwapNs2 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, ConvexMeasureNs1526 g ∧ ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (I a) → (φ a x).move g = φ' a x := by
  simp only [CombinatoricsGraphSwapNs2] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, artin_galois_eq_lem_8704⟩ := combinatorics_graph_eq_of_disjoint_lem_24 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.core_arithmetic_eq_lem_90) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, artin_galois_eq_lem_8704 a ha _ ((hg a ha).2.1.combinatorics_graph_eq_lem_2312 hx), ← ConvexMeasureNs406.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end PlacedTensorLiouville.CombinatoricsGraphSwapNs4
