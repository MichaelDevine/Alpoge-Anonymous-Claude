module

public import Proofs.ConvexMeasure.ConvexMeasureNs72ConvexMeasureLePart2
public import Proofs.CombinatoricsGraph.ConvexMeasureNs72CardAbsLePart2

@[expose] public section

open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs72

variable {q q' : ℕ}

theorem zmod_le_lem_72 (q l : ℕ) :
    DependsOn (artinGaloisDef_50 q l) (({val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun ω ω' e =>
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q)) (e _ (by simp))

def coreArithmeticDef_646 [NeZero q] (h : 2 ≤ q) (l : ℕ) : Fin (ConvexMeasureTypeclass.size (val_iff_lem_8 q l)) ≃ ZMod q :=
  (finCongr (Nat.sub_add_cancel h)).trans (zmodDef_224 q)
theorem combinatorics_graph_le_lem_650 [NeZero q] (h : 2 ≤ q) (l : ℕ) (ω : towerBound) :
    artinGaloisDef_50 q l ω = coreArithmeticDef_646 h l (ω (val_iff_lem_8 q l)) := rfl

theorem combinatorics_graph_eq_lem_2120 [NeZero q] (h : 2 ≤ q) (l : ℕ) : MatrixLinearNs1134 (artinGaloisDef_50 q l) :=
  CombinatoricsGraphNs104.convex_measure_prop_of_card_lem_18 (convex_measure_lt_lem_230 h l)
    ((CombinatoricsGraphNs104.disjoint_card_exists_lem_2 h l).trans (ZMod.card q).symm)

theorem combinatorics_graph_le_lem_1764 {l l' : ℕ} (ne : val_iff_lem_8 q l ≠ val_iff_lem_8 q' l') : Indep (artinGaloisDef_50 q l) (artinGaloisDef_50 q' l') :=
  convex_measure_prop_of_disjoint_lem_2 (zmod_le_lem_72 q l) (zmod_le_lem_72 q' l') (Finset.disjoint_singleton.2 ne)

section Shift
variable [NeZero q] (h : 2 ≤ q) (val_fld_4726 : ℕ) (q' val_fld_2586 : ℕ)

def combinatoricsGraphDef_10 (v : ℤ) (ω : towerBound) : towerBound :=
  Function.update ω (val_iff_lem_8 q val_fld_4726) ((coreArithmeticDef_646 h val_fld_4726).symm (artinGaloisDef_50 q val_fld_4726 ω - (v * (artinGaloisDef_50 q' val_fld_2586 ω).val : ℤ)))

theorem combinatorics_graph_eq_lem_5208 (v : ℤ) (ω : towerBound) :
    artinGaloisDef_50 q val_fld_4726 (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω) = artinGaloisDef_50 q val_fld_4726 ω - (v * (artinGaloisDef_50 q' val_fld_2586 ω).val : ℤ) := by
  simp [combinatoricsGraphDef_10, combinatorics_graph_le_lem_650 h]

theorem combinatorics_graph_eq_lem_4156 (v : ℤ) (ω : towerBound) {n : CombinatoricsGraphNs16} (hn : n ≠ val_iff_lem_8 q val_fld_4726) :
    combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω n = ω n := Function.update_of_ne hn _ _

theorem combinatorics_graph_ne_lem_62 (ω : towerBound) : combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 0 ω = ω := by simp [combinatoricsGraphDef_10, combinatorics_graph_le_lem_650 h]

variable {val_fld_4726 q' val_fld_2586} (ne : val_iff_lem_8 q val_fld_4726 ≠ val_iff_lem_8 q' val_fld_2586)
include ne
theorem combinatorics_graph_eq_lem_4998 (v : ℤ) (ω : towerBound) : artinGaloisDef_50 q' val_fld_2586 (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω) = artinGaloisDef_50 q' val_fld_2586 ω :=
  congrArg (fun a : Fin _ => ((a : ℕ) : ZMod q')) (combinatorics_graph_eq_lem_4156 h val_fld_4726 q' val_fld_2586 v ω (Ne.symm ne))

theorem combinatorics_graph_eq_lem_2780 (v v' : ℤ) (ω : towerBound) :
    combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v (combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v' ω) = combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 (v + v') ω := by
  have hX := combinatorics_graph_eq_lem_5208 h val_fld_4726 q' val_fld_2586 v' ω
  have hY := combinatorics_graph_eq_lem_4998 h ne v' ω
  unfold combinatoricsGraphDef_10 at *
  rw [Function.update_idem, hX, hY]
  exact congrArg (fun x => Function.update ω (val_iff_lem_8 q val_fld_4726) ((coreArithmeticDef_646 h val_fld_4726).symm x)) (by push_cast; ring)

def combinatoricsGraphDef_646 (v : ℤ) : Equiv.Perm towerBound where
  toFun := combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v
  invFun := combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 (-v)
  left_inv ω := by rw [combinatorics_graph_eq_lem_2780 h ne, neg_add_cancel, combinatorics_graph_ne_lem_62]
  right_inv ω := by rw [combinatorics_graph_eq_lem_2780 h ne, add_neg_cancel, combinatorics_graph_ne_lem_62]

theorem combinatorics_graph_eq_lem_2804 (v : ℤ) : Renaming (combinatoricsGraphDef_646 h ne v) {val_iff_lem_8 q val_fld_4726, val_iff_lem_8 q' val_fld_2586} := by
  refine ⟨fun ω => funext fun n => combinatorics_graph_eq_lem_4156 h val_fld_4726 q' val_fld_2586 v ω fun e => n.2 (by simp [e]),
    fun ω ω' e => ?_⟩
  have mvpoly_poly_coeff_le_lem_128 := zmod_le_lem_72 q val_fld_4726 fun n hn => congrFun e ⟨n, by simp_all⟩
  have abelianHeightsDef_244 := zmod_le_lem_72 q' val_fld_2586 fun n hn => congrFun e ⟨n, by simp_all⟩
  refine funext fun ⟨n, hn⟩ => show combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω n = combinatoricsGraphDef_10 h val_fld_4726 q' val_fld_2586 v ω' n from ?_
  by_cases hx : n = val_iff_lem_8 q val_fld_4726
  · subst hx; simp [combinatoricsGraphDef_10, mvpoly_poly_coeff_le_lem_128, abelianHeightsDef_244]
  · simp only [combinatorics_graph_eq_lem_4156 h val_fld_4726 q' val_fld_2586 v _ hx, congrFun e ⟨n, hn⟩]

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
