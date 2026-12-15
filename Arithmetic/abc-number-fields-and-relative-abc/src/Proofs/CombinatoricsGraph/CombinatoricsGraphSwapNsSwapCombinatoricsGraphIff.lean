module

public import Proofs.CoreArithmetic.CoreArithmeticUnitPart23

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs4

private theorem combinatorics_graph_iff_lem_488 {I : Finset CombinatoricsGraphNs16} {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} : coreArithmeticDef_826 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem combinatorics_graph_iff_lem_384 {I : Finset CombinatoricsGraphNs16} {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} : IsTensorLiouvilleLtPred I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure CoreArithmeticNs3616 (g : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (I B : Finset CombinatoricsGraphNs16) : Prop where
  core_arithmetic_exists_lem_1016 : (coreArithmeticDef_826 I).move g = coreArithmeticDef_826 B
  prop_fld_552 : (IsTensorLiouvilleLtPred I).move g = IsTensorLiouvilleLtPred B

namespace CoreArithmeticNs3616
variable {g g' : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {I B B' : Finset CombinatoricsGraphNs16}

theorem mul (h' : CoreArithmeticNs3616 g' B B') (h : CoreArithmeticNs3616 g I B) : CoreArithmeticNs3616 (g' * g) I B' :=
  ⟨by rw [ConvexMeasureNs106.move_mul, h.core_arithmetic_exists_lem_1016, h'.core_arithmetic_exists_lem_1016], by rw [ConvexMeasureNs106.move_mul, h.prop_fld_552, h'.prop_fld_552]⟩

theorem core_arithmetic_eq_lem_90 (h : CoreArithmeticNs3616 g I B) : CoreArithmeticNs3616 g⁻¹ B I :=
  ⟨by rw [← h.core_arithmetic_exists_lem_1016, ← ConvexMeasureNs106.move_mul, inv_mul_cancel, ConvexMeasureNs106.ideal_eq_lem_112],
    by rw [← h.prop_fld_552, ← ConvexMeasureNs106.move_mul, inv_mul_cancel, ConvexMeasureNs106.ideal_eq_lem_112]⟩

theorem combinatorics_graph_eq_lem_2312 (h : CoreArithmeticNs3616 g I B) {x : ConvexMeasureNs406 CombinatoricsGraphNs16} (hx : x.ConvexMeasureNs1992 I) : (x.move g).ConvexMeasureNs1992 B := hx.move h.core_arithmetic_exists_lem_1016 h.prop_fld_552

theorem combinatorics_graph_iff_lem_490 (h : CoreArithmeticNs3616 g I B) {ω ω' : ConvexMeasureStruct2 CombinatoricsGraphNs16} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← combinatorics_graph_iff_lem_488, ← combinatorics_graph_iff_lem_488, ← h.core_arithmetic_exists_lem_1016]
  change coreArithmeticDef_826 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end CoreArithmeticNs3616

section Swap
variable {u : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {B B' : Finset CombinatoricsGraphNs16}

private def combinatoricsGraphDef_134 (u : Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)) (B B' : Finset CombinatoricsGraphNs16) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : ConvexMeasureStruct2 CombinatoricsGraphNs16 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem disjoint_mem_lem {n : CombinatoricsGraphNs16} (hn : n ∈ B') (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) : combinatoricsGraphDef_134 u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem combinatorics_graph_eq_of_disjoint_lem_14 (hd : Disjoint B B') {n : CombinatoricsGraphNs16} (hn : n ∈ B) (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_134 u B B' ω n = u⁻¹ ω n := by
  rw [combinatoricsGraphDef_134, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem combinatorics_graph_eq_lem_1530 {n : CombinatoricsGraphNs16} (hn : n ∉ B) (hn' : n ∉ B') (ω : ConvexMeasureStruct2 CombinatoricsGraphNs16) :
    combinatoricsGraphDef_134 u B B' ω n = ω n := by
  rw [combinatoricsGraphDef_134, ite_eq_right hn', ite_eq_right hn]

private theorem combinatorics_graph_prop_of_disjoint_lem_8 (hu : CoreArithmeticNs3616 u B B') (hd : Disjoint B B') :
    Function.Involutive (combinatoricsGraphDef_134 u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [disjoint_mem_lem hn', hu.combinatorics_graph_iff_lem_490.2 (fun m hm => combinatorics_graph_eq_of_disjoint_lem_14 hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [combinatorics_graph_eq_of_disjoint_lem_14 hd hn, hu.core_arithmetic_eq_lem_90.combinatorics_graph_iff_lem_490.2 (fun m hm => disjoint_mem_lem hm ω) n hn]
    simp
  · rw [combinatorics_graph_eq_lem_1530 hn hn', combinatorics_graph_eq_lem_1530 hn hn']

theorem CoreArithmeticNs3616.combinatorics_graph_eq_of_disjoint_lem_38 (hu : CoreArithmeticNs3616 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 B → x.move h = x.move u := by
  have inv := combinatorics_graph_prop_of_disjoint_lem_8 hu hd
  have on : ∀ Y : ConvexMeasureNs106 CombinatoricsGraphNs16, Y.ArtinGaloisNs2186 B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have sum_ne_zero_of_abs_lem : ∀ ω, Y (combinatoricsGraphDef_134 u B B' ω) (u⁻¹ ω) := fun ω => hY (combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_eq_of_disjoint_lem_14 hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (sum_ne_zero_of_abs_lem ω)) (Y.trans' e (sum_ne_zero_of_abs_lem ω')),
      fun e => Y.trans' (sum_ne_zero_of_abs_lem ω) (Y.trans' e (Y.symm' (sum_ne_zero_of_abs_lem ω')))⟩
  have away : (IsTensorLiouvilleLtPred B).move inv.toPerm = IsTensorLiouvilleLtPred B' := by
    ext ω ω'
    change IsTensorLiouvilleLtPred B (combinatoricsGraphDef_134 u B B' ω) (combinatoricsGraphDef_134 u B B' ω') ↔ _
    rw [combinatorics_graph_iff_lem_384, combinatorics_graph_iff_lem_384]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.combinatorics_graph_iff_lem_490.1 (fun m hm => ?_) n hn
        simpa only [disjoint_mem_lem hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [combinatorics_graph_eq_lem_1530 hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [disjoint_mem_lem hn', disjoint_mem_lem hn']
        exact hu.combinatorics_graph_iff_lem_490.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [combinatorics_graph_eq_lem_1530 hn hn', combinatorics_graph_eq_lem_1530 hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => ?_, fun ω ω' e => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact combinatorics_graph_eq_lem_1530 hn.1 hn.2 ω
  · rw [combinatorics_graph_iff_lem_488] at e
    change combinatoricsGraphDef_134 u B B' ω n = combinatoricsGraphDef_134 u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [combinatorics_graph_eq_of_disjoint_lem_14 hd hn, combinatorics_graph_eq_of_disjoint_lem_14 hd hn]
      exact hu.core_arithmetic_eq_lem_90.combinatorics_graph_iff_lem_490.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [disjoint_mem_lem hn, disjoint_mem_lem hn]
      exact hu.combinatorics_graph_iff_lem_490.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [ConvexMeasureNs406.move, ConvexMeasureNs406.move, hx.neg t ht, ConvexMeasureNs106.convex_measure_eq_lem_182, ConvexMeasureNs106.convex_measure_eq_lem_182, away, hu.prop_fld_552,
        on (x.core_arithmetic_eq_lem_110 B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (ConvexMeasureStruct2 CombinatoricsGraphNs16)} {B B' : A → Finset CombinatoricsGraphNs16}

private theorem combinatorics_graph_eq_of_disjoint_lem_10 (hu : ∀ a ∈ s, CoreArithmeticNs3616 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.mvpoly_poly_eq_lem _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, core_arithmetic_eq_lem_22754, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, h_step_hyp_35510, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).combinatorics_graph_eq_of_disjoint_lem_38 (hd a (Finset.mem_insert_self _ _))
    have IsMatrixLePred24 : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (h_step_hyp_35510.mono Finset.subset_union_left).mul (core_arithmetic_eq_lem_22754.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [ConvexMeasureNs406.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.convex_measure_eq_of_disjoint_lem_18 core_arithmetic_eq_lem_22754, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (IsMatrixLePred24 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).combinatorics_graph_eq_lem_2312 hx).convex_measure_eq_of_disjoint_lem_18 h_step_hyp_35510 ((IsMatrixLePred24 b hb').mono_right Finset.subset_union_right)

theorem combinatorics_graph_eq_of_disjoint_lem_24 (hu : ∀ a ∈ s, CoreArithmeticNs3616 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, ConvexMeasureNs1526 h ∧ ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, core_arithmetic_eq_lem_5888, fix⟩ := disjoint_eq_lem_2 (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, core_arithmetic_eq_lem_22754, -, carry⟩ := convex_measure_eq_lem_6346 σ (fun n => congrArg (· + 2) (size n)) _ fix
  have IsMatrixLePred24 : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    core_arithmetic_eq_lem_5888.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, h_step_hyp_45536, e⟩ := combinatorics_graph_eq_of_disjoint_lem_10 (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => CoreArithmeticNs3616.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => IsMatrixLePred24 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, IsMatrixLePred24 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(IsMatrixLePred24 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, ConvexMeasureNs1526.mul ⟨_, core_arithmetic_eq_lem_22754.core_arithmetic_eq_lem_90⟩ ⟨_, h_step_hyp_45536⟩, fun a ha x hx => ?_⟩
  rw [ConvexMeasureNs406.move_mul, e a ha x hx, ← ConvexMeasureNs406.move_mul, inv_mul_cancel_left]

def CombinatoricsGraphSwapNs2 (φ : ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16) (I B : Finset CombinatoricsGraphNs16) : Prop :=
  ∃ g, ConvexMeasureNs1526 g ∧ CoreArithmeticNs3616 g I B ∧ ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 I → φ x = x.move g

namespace CombinatoricsGraphSwapNs2
variable {φ φ' : ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16} {I B B' : Finset CombinatoricsGraphNs16} {x : ConvexMeasureNs406 CombinatoricsGraphNs16}

theorem combinatorics_graph_eq_lem_2312 (h : CombinatoricsGraphSwapNs2 φ I B) (hx : x.ConvexMeasureNs1992 I) : (φ x).ConvexMeasureNs1992 B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.combinatorics_graph_eq_lem_2312 hx

theorem norm (h : CombinatoricsGraphSwapNs2 φ I B) (hx : x.ConvexMeasureNs1992 I) : (φ x).norm = x.norm :=
  let ⟨_, core_arithmetic_eq_lem_22754, _, e⟩ := h
  e x hx ▸ ConvexMeasureNs406.CombinatoricsGraphNs34.combinatorics_graph_eq_lem_2400 ⟨I, hx⟩ core_arithmetic_eq_lem_22754

theorem comp (h' : CombinatoricsGraphSwapNs2 φ' B B') (h : CombinatoricsGraphSwapNs2 φ I B) : CombinatoricsGraphSwapNs2 (fun x => φ' (φ x)) I B' :=
  let ⟨g, core_arithmetic_eq_lem_22754, carry, e⟩ := h
  let ⟨g', polynomial_rings_prop_lem_32, h_step_hyp_30390, e'⟩ := h'
  ⟨g' * g, polynomial_rings_prop_lem_32.mul core_arithmetic_eq_lem_22754, h_step_hyp_30390.mul carry, fun x hx => by
    rw [ConvexMeasureNs406.move_mul, ← e x hx, ← e' _ (h.combinatorics_graph_eq_lem_2312 hx)]⟩
end CombinatoricsGraphSwapNs2

theorem combinatorics_graph_eq_lem_1694 (c : ℕ) (I : Finset CombinatoricsGraphNs16) : CombinatoricsGraphSwapNs2 (ConvexMeasureNs406.IsSumEqPred c) I (I.image (CombinatoricsGraphNs16.IsCoreArithmeticEqPred10 c)) :=
  let ⟨g, coreArithmeticDef_826, off, e⟩ := convex_measure_eq_lem_6410 c I
  ⟨g.1, g.2, ⟨coreArithmeticDef_826, off⟩, e⟩

theorem combinatorics_graph_prop_lem_1004 {m : ℕ} (c : ConvexMeasureNs2000 m) (j : Fin m) (k : Fin (c.q j)) :
    CombinatoricsGraphSwapNs2 (ConvexMeasureNs406.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.core_arithmetic_exists_lem_1016 j k, c.prop_fld_552 j k⟩, fun _ _ => rfl⟩

theorem combinatorics_graph_eq_of_disjoint_lem_32 {I : A → Finset CombinatoricsGraphNs16} {φ φ' : A → ConvexMeasureNs406 CombinatoricsGraphNs16 → ConvexMeasureNs406 CombinatoricsGraphNs16}
    (h : ∀ a ∈ s, CombinatoricsGraphSwapNs2 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, CombinatoricsGraphSwapNs2 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, ConvexMeasureNs1526 g ∧ ∀ a ∈ s, ∀ x : ConvexMeasureNs406 CombinatoricsGraphNs16, x.ConvexMeasureNs1992 (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ h_step_hyp_30390 e' using h'
  obtain ⟨r, core_arithmetic_eq_lem_22754, hr⟩ := combinatorics_graph_eq_of_disjoint_lem_24 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (h_step_hyp_30390 a ha).mul (carry a ha).core_arithmetic_eq_lem_90) hB hB'
  refine ⟨r, core_arithmetic_eq_lem_22754, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).combinatorics_graph_eq_lem_2312 hx), ← ConvexMeasureNs406.move_mul, inv_mul_cancel_right, e' a ha x hx]

end PlacedTensorLiouville.CombinatoricsGraphSwapNs4
