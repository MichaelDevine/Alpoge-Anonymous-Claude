module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs
open CombinatoricsGraphNs422
set_option linter.unusedSectionVars false
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {I I' : Finset N} {g : Equiv.Perm (ConvexMeasureStruct2 N)}

abbrev CombinatoricsGraphStruct16 (I : Finset N) : Type := (n : I) → Fin (ConvexMeasureTypeclass.size (n : N))

def core_arithmetic_prop_of_inj_lem (I : Finset N) (ω : ConvexMeasureStruct2 N) : CombinatoricsGraphStruct16 I := fun n => ω n

def IsCombinatoricsGraphIffPred2 (I : Finset N) (ω : ConvexMeasureStruct2 N) (a : CombinatoricsGraphStruct16 I) : ConvexMeasureStruct2 N :=
  fun n => if h : n ∈ I then a ⟨n, h⟩ else ω n

theorem combinatorics_graph_iff_lem_80 {ω ω' : ConvexMeasureStruct2 N} : coreArithmeticDef_826 I ω ω' ↔ core_arithmetic_prop_of_inj_lem I ω = core_arithmetic_prop_of_inj_lem I ω' := Iff.rfl

theorem combinatorics_graph_eq_lem_5244 (ω : ConvexMeasureStruct2 N) (a : CombinatoricsGraphStruct16 I) : core_arithmetic_prop_of_inj_lem I (IsCombinatoricsGraphIffPred2 I ω a) = a :=
  funext fun n => by simp [core_arithmetic_prop_of_inj_lem, IsCombinatoricsGraphIffPred2]

theorem combinatorics_graph_eq_lem_4876 (ω : ConvexMeasureStruct2 N) (a : CombinatoricsGraphStruct16 I) : IsTensorLiouvilleLtPred I (IsCombinatoricsGraphIffPred2 I ω a) ω :=
  combinatorics_graph_iff_lem_384.2 fun n hn => by simp [IsCombinatoricsGraphIffPred2, hn]

theorem combinatorics_graph_eq_lem_4112 (a : CombinatoricsGraphStruct16 I) : core_arithmetic_prop_of_inj_lem I (extend_2 I a) = a :=
  funext fun n => by simp [core_arithmetic_prop_of_inj_lem, extend_2]

theorem combinatorics_graph_eq_lem_3080 (a b : CombinatoricsGraphStruct16 I) : IsTensorLiouvilleLtPred I (extend_2 I a) (extend_2 I b) :=
  combinatorics_graph_iff_lem_384.2 fun n hn => by simp [extend_2, hn]

theorem combinatorics_graph_eq_lem_3164 (ω : ConvexMeasureStruct2 N) : coreArithmeticDef_826 I (extend_2 I (core_arithmetic_prop_of_inj_lem I ω)) ω :=
  combinatorics_graph_iff_lem_80.2 (combinatorics_graph_eq_lem_4112 _)

theorem disjoint_le_lem_6 {ω ω' : ConvexMeasureStruct2 N} (h : coreArithmeticDef_826 I ω ω') (h' : IsTensorLiouvilleLtPred I ω ω') : ω = ω' := by
  funext n
  by_cases hn : n ∈ I
  exacts [combinatorics_graph_iff_lem_488.1 h n hn, combinatorics_graph_iff_lem_384.1 h' n hn]

theorem combinatorics_graph_le_of_disjoint_lem_6 (hd : Disjoint I I') : IsTensorLiouvilleLtPred I ≤ coreArithmeticDef_826 I' :=
  fun _ _ e => combinatorics_graph_iff_lem_488.2 fun n hn => combinatorics_graph_iff_lem_384.1 e n (Finset.disjoint_right.1 hd hn)

def polynomial_rings_prop_of_val_lem (I : Finset N) (g : Equiv.Perm (ConvexMeasureStruct2 N)) (a : CombinatoricsGraphStruct16 I) : CombinatoricsGraphStruct16 I :=
  core_arithmetic_prop_of_inj_lem I (g (extend_2 I a))

theorem inj_eq_lem_10 (hg : Renaming g I) (ω : ConvexMeasureStruct2 N) : core_arithmetic_prop_of_inj_lem I (g ω) = polynomial_rings_prop_of_val_lem I g (core_arithmetic_prop_of_inj_lem I ω) :=
  (hg.2 _ _ (combinatorics_graph_eq_lem_3164 ω)).symm

theorem inj_eq_lem_132 (hg : Renaming g I) : Function.Injective (polynomial_rings_prop_of_val_lem I g) := by
  intro a b e
  have hoff : IsTensorLiouvilleLtPred I (g (extend_2 I a)) (g (extend_2 I b)) :=
    (IsTensorLiouvilleLtPred I).trans (hg.1 _) ((IsTensorLiouvilleLtPred I).trans (combinatorics_graph_eq_lem_3080 a b) ((IsTensorLiouvilleLtPred I).symm (hg.1 _)))
  have := g.injective (disjoint_le_lem_6 (combinatorics_graph_iff_lem_80.2 e) hoff)
  rw [← combinatorics_graph_eq_lem_4112 a, this, combinatorics_graph_eq_lem_4112]

theorem combinatorics_graph_eq_lem_4170 {g' : Equiv.Perm (ConvexMeasureStruct2 N)} (hg : Renaming g I) (hg' : Renaming g' I)
    (e : polynomial_rings_prop_of_val_lem I g = polynomial_rings_prop_of_val_lem I g') : g = g' := by
  ext1 ω
  refine disjoint_le_lem_6 (combinatorics_graph_iff_lem_80.2 ?_) ((IsTensorLiouvilleLtPred I).trans (hg.1 ω) ((IsTensorLiouvilleLtPred I).symm (hg'.1 ω)))
  rw [inj_eq_lem_10 hg, inj_eq_lem_10 hg', e]

theorem combinatorics_graph_prop_lem_1578 (hg : Renaming g I) : Renaming g.symm I := by
  refine ⟨fun ω => ?_, fun ω ω' e => inj_eq_lem_132 hg ?_⟩
  · simpa using (IsTensorLiouvilleLtPred I).symm (hg.1 (g.symm ω))
  · change polynomial_rings_prop_of_val_lem I g (core_arithmetic_prop_of_inj_lem I _) = polynomial_rings_prop_of_val_lem I g (core_arithmetic_prop_of_inj_lem I _)
    rw [← inj_eq_lem_10 hg, ← inj_eq_lem_10 hg, g.apply_symm_apply, g.apply_symm_apply]
    exact e

def bijDef_8 (hg : Renaming g I) : Equiv.Perm (CombinatoricsGraphStruct16 I) :=
  Equiv.ofBijective (polynomial_rings_prop_of_val_lem I g) (inj_eq_lem_132 hg).bijective_of_finite

theorem combinatorics_graph_prop_lem_948 (hg : Renaming g I) (a : CombinatoricsGraphStruct16 I) :
    coreArithmeticDef_826 I (extend_2 I (bijDef_8 hg a)) (g (extend_2 I a)) := combinatorics_graph_eq_lem_3164 _

theorem combinatorics_graph_eq_lem_4280 (e : Equiv.Perm (CombinatoricsGraphStruct16 I)) (ω : ConvexMeasureStruct2 N) :
    IsCombinatoricsGraphIffPred2 I (IsCombinatoricsGraphIffPred2 I ω (e (core_arithmetic_prop_of_inj_lem I ω))) (e.symm (core_arithmetic_prop_of_inj_lem I (IsCombinatoricsGraphIffPred2 I ω (e (core_arithmetic_prop_of_inj_lem I ω))))) = ω := by
  refine disjoint_le_lem_6 (I := I) (combinatorics_graph_iff_lem_80.2 ?_) ((IsTensorLiouvilleLtPred I).trans (combinatorics_graph_eq_lem_4876 _ _) (combinatorics_graph_eq_lem_4876 _ _))
  rw [combinatorics_graph_eq_lem_5244, combinatorics_graph_eq_lem_5244, e.symm_apply_apply]

def combinatoricsGraphDef_566 (I : Finset N) (e : Equiv.Perm (CombinatoricsGraphStruct16 I)) : Equiv.Perm (ConvexMeasureStruct2 N) where
  toFun ω := IsCombinatoricsGraphIffPred2 I ω (e (core_arithmetic_prop_of_inj_lem I ω))
  invFun ω := IsCombinatoricsGraphIffPred2 I ω (e.symm (core_arithmetic_prop_of_inj_lem I ω))
  left_inv := combinatorics_graph_eq_lem_4280 e
  right_inv := combinatorics_graph_eq_lem_4280 e.symm

theorem combinatorics_graph_eq_lem_5356 (e : Equiv.Perm (CombinatoricsGraphStruct16 I)) (ω : ConvexMeasureStruct2 N) :
    core_arithmetic_prop_of_inj_lem I (combinatoricsGraphDef_566 I e ω) = e (core_arithmetic_prop_of_inj_lem I ω) := combinatorics_graph_eq_lem_5244 _ _

theorem combinatorics_graph_iff_lem_212 (e : Equiv.Perm (CombinatoricsGraphStruct16 I)) : Renaming (combinatoricsGraphDef_566 I e) I := by
  refine ⟨fun ω => combinatorics_graph_eq_lem_4876 _ _, fun ω ω' h => combinatorics_graph_iff_lem_80.2 ?_⟩
  rw [combinatorics_graph_eq_lem_5356, combinatorics_graph_eq_lem_5356, combinatorics_graph_iff_lem_80.1 h]

theorem convex_measure_iff_lem_140 {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) {a a' b b' : ConvexMeasureStruct2 N} (ha : coreArithmeticDef_826 I a a') (hb : coreArithmeticDef_826 I b b') :
    Y a b ↔ Y a' b' :=
  ⟨fun e => Y.trans (Y.symm (hY ha)) (Y.trans e (hY hb)), fun e => Y.trans (hY ha) (Y.trans e (Y.symm (hY hb)))⟩

theorem combinatorics_graph_eq_lem_2218 (hg : Renaming g I) {Y : ConvexMeasureNs106 N} (hY : Y.ArtinGaloisNs2186 I) : artinGaloisDef_934 I (Y.move g) = artinGaloisDef_934 I Y := by
  classical
  have hg' := combinatorics_graph_prop_lem_1578 hg
  unfold artinGaloisDef_934
  refine Fintype.expect_equiv (bijDef_8 hg') _ _ fun a => ?_
  simp only [Finset.dens]
  congr 5
  refine Finset.card_equiv (bijDef_8 hg') fun b => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (convex_measure_iff_lem_140 hY (combinatorics_graph_prop_lem_948 hg' a) (combinatorics_graph_prop_lem_948 hg' b)).symm

theorem combinatorics_graph_eq_of_card_lem_10 {X α : Type} [Fintype X] [DecidableEq α] (f f' : X → α)
    (h : ∀ a, (Finset.univ.filter fun b => f b = a).card = (Finset.univ.filter fun b => f' b = a).card) :
    ∃ e : Equiv.Perm X, ∀ b, f' (e b) = f b := by
  have fib (a : α) : {b // f b = a} ≃ {b // f' b = a} :=
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, h])
  exact ⟨Equiv.ofFiberEquiv fib, Equiv.ofFiberEquiv_map fib⟩

end PlacedTensorLiouville.CombinatoricsGraphSwapNs
