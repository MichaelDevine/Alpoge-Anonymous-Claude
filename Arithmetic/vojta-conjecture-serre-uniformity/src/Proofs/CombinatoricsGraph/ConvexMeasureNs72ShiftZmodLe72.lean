module

public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLe
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72CardAbsLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {q q' : ℕ}

theorem zmod_le_lem_72 (q l : ℕ) : DependsOn (artinGaloisDef_50 q l) (({val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun ω ω' h => by simp only [artinGaloisDef_50, h (val_iff_lem_8 q l) (by simp)]

def coreArithmeticDef_646 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (ConvexMeasureTypeclass.size (val_iff_lem_8 q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zmodDef_224 q)
theorem combinatorics_graph_le_lem_650 [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : towerBound) : artinGaloisDef_50 q l ω = coreArithmeticDef_646 h l (ω (val_iff_lem_8 q l)) := rfl

theorem combinatorics_graph_eq_lem_2120 [NeZero q] (h : 2 ≤ q) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_50 q l) :=
  (convex_measure_eq_lem_5760 h (σ := Unit) ⟨fun _ => l, fun _ _ _ => rfl⟩).comp (convex_measure_eq_lem_4216 (Equiv.funUnique Unit _))

theorem combinatorics_graph_le_lem_1764 {l l' : ℕ} (ne : val_iff_lem_8 q l ≠ val_iff_lem_8 q' l') : Indep (artinGaloisDef_50 q l) (artinGaloisDef_50 q' l') :=
  convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 q l) (zmod_le_lem_72 q' l') (by simpa using ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (val_fld_4726 : ℕ) (q' val_fld_2586 : ℕ)

def combinatoricsGraphDef_10 (v : ℤ) (ω : towerBound) : towerBound :=
  Function.update ω (val_iff_lem_8 q val_fld_4726) ((coreArithmeticDef_646 h val_fld_4726).symm (artinGaloisDef_50 q val_fld_4726 ω - (v * (artinGaloisDef_50 q' val_fld_2586 ω).val : ℤ)))

theorem combinatorics_graph_eq_lem_5208 (v : ℤ) (ω : towerBound) :
    artinGaloisDef_50 q val_fld_4726 (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω) = artinGaloisDef_50 q val_fld_4726 ω - (v * (artinGaloisDef_50 q' val_fld_2586 ω).val : ℤ) := by
  rw [combinatorics_graph_le_lem_650 h, combinatoricsGraphDef_10, Function.update_self, Equiv.apply_symm_apply]
theorem combinatorics_graph_eq_lem_4156 (v : ℤ) (ω : towerBound) {n : CombinatoricsGraphNs16} (hn : n ≠ val_iff_lem_8 q val_fld_4726) : combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω n = ω n :=
  Function.update_of_ne hn _ _
theorem combinatorics_graph_ne_lem_62 (ω : towerBound) : combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 0 ω = ω := by
  simp [combinatoricsGraphDef_10, combinatorics_graph_le_lem_650 h]

variable {val_fld_4726 q' val_fld_2586} (ne : val_iff_lem_8 q val_fld_4726 ≠ val_iff_lem_8 q' val_fld_2586)
include ne
theorem combinatorics_graph_eq_lem_4998 (v : ℤ) (ω : towerBound) : artinGaloisDef_50 q' val_fld_2586 (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω) = artinGaloisDef_50 q' val_fld_2586 ω := by
  rw [artinGaloisDef_50, combinatorics_graph_eq_lem_4156 _ _ _ _ _ _ ne.symm, artinGaloisDef_50]
theorem combinatorics_graph_eq_lem_2780 (v v' : ℤ) (ω : towerBound) :
    combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v' ω) = combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 (v + v') ω := by
  rw [combinatoricsGraphDef_10, combinatorics_graph_eq_lem_5208, combinatorics_graph_eq_lem_4998 h ne, combinatoricsGraphDef_10, Function.update_idem, combinatoricsGraphDef_10]
  congr 2
  push_cast
  ring

def combinatoricsGraphDef_646 (v : ℤ) : Equiv.Perm towerBound where
  toFun := combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v
  invFun := combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 (-v)
  left_inv ω := by rw [combinatorics_graph_eq_lem_2780 h ne, neg_add_cancel, combinatorics_graph_ne_lem_62]
  right_inv ω := by rw [combinatorics_graph_eq_lem_2780 h ne, add_neg_cancel, combinatorics_graph_ne_lem_62]

theorem combinatorics_graph_eq_lem_2804 (v : ℤ) : Renaming (combinatoricsGraphDef_646 h ne v) {val_iff_lem_8 q val_fld_4726, val_iff_lem_8 q' val_fld_2586} := by
  refine ⟨fun ω => funext fun n => combinatorics_graph_eq_lem_4156 _ _ _ _ _ _ fun e => n.2 (by simp [e]),
    fun ω ω' e => funext fun n => ?_⟩
  have zmodDef_180 : ω (val_iff_lem_8 q val_fld_4726) = ω' (val_iff_lem_8 q val_fld_4726) := congrFun e ⟨val_iff_lem_8 q val_fld_4726, by simp⟩
  have zmodDef_270 : ω (val_iff_lem_8 q' val_fld_2586) = ω' (val_iff_lem_8 q' val_fld_2586) := congrFun e ⟨val_iff_lem_8 q' val_fld_2586, by simp⟩
  change combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω n = combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω' n
  by_cases hn : n.1 = val_iff_lem_8 q val_fld_4726
  · obtain ⟨n, hI⟩ := n
    subst hn
    simp only [combinatoricsGraphDef_10, Function.update_self, artinGaloisDef_50, zmodDef_180, zmodDef_270]
  · rw [combinatorics_graph_eq_lem_4156 _ _ _ _ _ _ hn, combinatorics_graph_eq_lem_4156 _ _ _ _ _ _ hn]
    exact congrFun e n

def combinatoricsGraphDef_266 (v : ℤ) : convexMeasureDef_312 := ⟨combinatoricsGraphDef_646 h ne v, _, combinatorics_graph_eq_lem_2804 h ne v⟩
theorem combinatorics_graph_eq_lem_4796 (v v' : ℤ) : combinatoricsGraphDef_266 h ne (v + v') = combinatoricsGraphDef_266 h ne v * combinatoricsGraphDef_266 h ne v' :=
  Subtype.ext (Equiv.ext fun ω => (combinatorics_graph_eq_lem_2780 h ne v v' ω).symm)
theorem combinatorics_graph_eq_lem_6000 (v : ℤ) :
    convex_measure_eq_lem_1760 (combinatoricsGraphDef_266 h ne v) (artinGaloisDef_50 q val_fld_4726) = fun ω => artinGaloisDef_50 q val_fld_4726 ω + (v * (artinGaloisDef_50 q' val_fld_2586 ω).val : ℤ) :=
  funext fun ω => (combinatorics_graph_eq_lem_5208 h val_fld_4726 q' val_fld_2586 (-v) ω).trans (by push_cast; ring)
theorem combinatorics_graph_eq_lem_2360 (v : ℤ) : convex_measure_eq_lem_1760 (combinatoricsGraphDef_266 h ne v) (artinGaloisDef_50 q' val_fld_2586) = artinGaloisDef_50 q' val_fld_2586 :=
  funext fun ω => combinatorics_graph_eq_lem_4998 h ne (-v) ω
end Shift

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72
