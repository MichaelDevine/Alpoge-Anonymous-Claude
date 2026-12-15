module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs104CombinatoricsGraphIff

public import Proofs.CoreArithmetic.MatrixLinearNs370AbsSumMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (Is polynomial_rings_iff_lem_290 move mvpoly_poly_eq_lem_14 matrix_linear_eq_lem_3086 top)
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (convex_measure_eq_zero_of_disjoint_lem convex_measure_le_lem_2758 polynomialRingsDef_42)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_eq_lem_6710 convex_measure_prop_lem_880)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22 (core_arithmetic_prop_lem_1546)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (CombinatoricsGraphNs372 convex_measure_eq_lem_5068 closed_disjoint_abs_exists_lem convex_measure_lt_lem_230 convex_measure_eq_lem_4306 convex_measure_eq_lem_5010)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_of_disjoint_lem_66 convex_measure_eq_lem_360 disjoint_eq_lem_12 convex_measure_iff_lem_316)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372 (box core_arithmetic_prop_lem_1546 core_arithmetic_eq_of_matrix_lem_476 smul)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs372
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26 (mono)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134 (convex_measure_eq_lem_1760)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs1134
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem polynomial_rings_le_lem_14 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev matrixLinearDef_1116 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : towerBound → ZMod (p ^ (j + 1)) := sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)

private theorem combinatorics_graph_eq_lem_746 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) :
    matrixLinearDef_1116 ι g l = convex_measure_eq_lem_1760 (rho _ ι g) (artinGaloisDef_50 _ (ι l)) :=
  (core_arithmetic_eq_of_zmod_lem_76 (polynomial_rings_le_lem_14 p j) ι g l).symm

private theorem combinatorics_graph_iff_lem_426 (m : ℕ) (ω ω' : towerBound) :
    artinGaloisDef_50 (p ^ (j + 1)) m ω = artinGaloisDef_50 _ m ω' ↔ ω (val_iff_lem_8 (p ^ (j + 1)) m) = ω' (val_iff_lem_8 _ m) := by
  have lt : ∀ ω : towerBound, (ω (val_iff_lem_8 (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (polynomial_rings_le_lem_14 p j))
  rw [artinGaloisDef_50, artinGaloisDef_50, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem combinatorics_graph_eq_lem_2252 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => artinGaloisDef_50 q (ι l) ω) ↑(s.image fun l => val_iff_lem_8 q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem core_arithmetic_eq_lem_1048 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => matrixLinearDef_1116 ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := MatrixLinearNs1134.convex_measure_eq_lem_1760 (convex_measure_eq_lem_5760 (polynomial_rings_le_lem_14 p j) (i.trans ι)) (rho _ ι g)
  convert h using 1; funext ω α; exact congrFun (combinatorics_graph_eq_lem_746 ι g (i α)) ω

theorem core_arithmetic_eq_lem_23982 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) : MatrixLinearNs1134 fun ω (l : s) => matrixLinearDef_1116 ι g l ω :=
  core_arithmetic_eq_lem_1048 ι g (Function.Embedding.subtype _)

theorem core_arithmetic_eq_lem_2434 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (matrixLinearDef_1116 ι g l) :=
  (convex_measure_iff_lem_316.1 (core_arithmetic_eq_lem_1048 ι g (Function.Embedding.punit l))).1 ()

theorem core_arithmetic_eq_lem_6690 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 ι g l).Is (matrixLinearDef_1116 ι g l) := by
  have h := convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j) (ι l)
  unfold WittSubspaceNs122.Is at h ⊢; rw [combinatorics_graph_eq_lem_746, convex_measure_eq_lem_5010, h]; rfl

theorem disjoint_eq_lem_74 (g' : MatrixLinearNs806 p j) (l : ℕ) : convex_measure_eq_lem_1760 (rho _ ι g') (matrixLinearDef_1116 ι g l) = matrixLinearDef_1116 ι (g' * g) l :=
  zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j) g' _

theorem core_arithmetic_eq_of_disjoint_lem_18 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => matrixLinearDef_1116 ι g l ω) fun ω (l : t) => matrixLinearDef_1116 ι g l ω := by
  have key := Indep.convex_measure_eq_lem_1760 (convex_measure_prop_of_disjoint_lem_2 (combinatorics_graph_eq_lem_2252 (p ^ (j + 1)) ι s)
    (combinatorics_graph_eq_lem_2252 (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (core_arithmetic_iff_lem_1022.1 e)).2 h))
    (rho _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (combinatorics_graph_eq_lem_746 ι g l) ω

theorem core_arithmetic_eq_lem_10082 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I z)
    (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I) (g : MatrixLinearNs806 p j) : rho _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  refine h _ _ (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem matrix_linear_prop_lem_1618 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (convexMeasureDef_594 ι g l).ArtinGaloisNs2186 z) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d) z := by
  have h1 := ConvexMeasureConeNs26.mono (I := {val_iff_lem_8 (p ^ (j + 1)) (ι l)}) (y := (rho _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using ConvexMeasureConeNs26.renaming h1 (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)

def ArtinGaloisNs1492 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) : Set W.M.F :=
  {z | ∀ l, CoreArithmeticNs3666.ConvexMeasureNs1122 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) z}

theorem core_arithmetic_eq_lem_9846 : ConvexMeasureConeNs22 (ArtinGaloisNs1492 W ι g) := by
  have o l := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) (convexMeasureDef_594 ι g l)
  refine ⟨fun l => by simp [CoreArithmeticNs3666.ConvexMeasureNs1122, CoreArithmeticNs3666.convex_measure_eq_zero_lem_578], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).convex_measure_iff_lem_44.1 ((o l).convex_measure_eq_lem_3316 ((o l).convex_measure_iff_lem_44.2 (hz l)) c)
  · exact (o l).convex_measure_iff_lem_44.1
      ((o l).convex_measure_eq_lem_6714 ((o l).convex_measure_iff_lem_44.2 (hx l)) ((o l).convex_measure_iff_lem_44.2 (hy l)))

private theorem combinatorics_graph_eq_lem_3014 {a : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (h : Renaming a.1 I) :
    a • convexMeasureDef_424 W I = convexMeasureDef_424 W I :=
  (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨a, I⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 I) h.convex_measure_eq_lem_6970.2).trans (one_smul _ _)

theorem core_arithmetic_eq_lem_17492 {a : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (h : Renaming a.1 I) :
    a • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ∧ a • convexMeasureDef_424 W I = convexMeasureDef_424 W I := by
  refine ⟨?_, combinatorics_graph_eq_lem_3014 h⟩
  rw [convex_measure_eq_lem_5350 a ⟨I, CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I⟩]
  refine convex_measure_eq_lem_5488 (fun _ _ e => (CombinatoricsGraphNs104.convex_measure_prop_lem_880 h (CombinatoricsGraphNs104.convex_measure_eq_lem_6710 I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm towerBound).symm ω) ((↑a : Equiv.Perm towerBound).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem core_arithmetic_eq_lem_892 (a : convexMeasureDef_312) (n n' : W.M.F) (b : ℝ) : a • core_arithmetic_eq_of_matrix_lem_476 n n' b = core_arithmetic_eq_of_matrix_lem_476 (a • n) (a • n') b := by
  unfold core_arithmetic_eq_of_matrix_lem_476; rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_360, convex_measure_eq_lem_360]

theorem supp_subset_lem_52 (g' : MatrixLinearNs806 p j) : rho _ ι g' • ConvexMeasureNs86 W ι g β = ConvexMeasureNs86 W ι (g' * g) β := by
  unfold ConvexMeasureNs86; rw [abs_eq_lem_178]; refine convex_measure_eq_lem_5068 fun l _ => ?_
  have hB : convexMeasureDef_594 ι (g' * g) l = WittSubspaceNs122.move (rho (p ^ (j + 1)) ι g') (convexMeasureDef_594 ι g l) := by
    simp [convexMeasureDef_594, WittSubspaceNs122.move, map_mul]
  rw [hB, (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1, (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).2, core_arithmetic_eq_lem_892]

theorem core_arithmetic_prop_of_supp_lem_2 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d) (ConvexMeasureNs86 W ι g β) := by
  have hc := (closed_disjoint_abs_exists_lem (X := W.M.F) (IsZmodLePred12 (p ^ (j + 1)) ι d)).1
  unfold ConvexMeasureNs86; refine ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 hc fun l hl => ?_
  have h_diff_hyp_84 : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) (convexMeasureDef_594 ι g l)
  exact hc.box _ (hc.smul _ _ (matrix_linear_prop_lem_1618 hg h_diff_hyp_84 ht)) _ (hc.smul _ _ (matrix_linear_prop_lem_1618 hg h_diff_hyp_84 hn))

theorem supp_subset_lem_14 (W : primeZmodDef_40 p) (j d : ℕ) : ∃ τ : convexMeasureDef_312, ∀ (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ),
    MatrixLinearDigitsNs.ArtinGaloisNs846 g d → β.support ⊆ Finset.range d → τ • ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_400 g β := by
  obtain ⟨τ, hc, hm⟩ := zmod_lt_lem_24 (polynomial_rings_le_lem_14 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold ConvexMeasureNs86; rw [abs_eq_lem_178]; refine convex_measure_eq_lem_5068 fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : WittSubspaceNs122.move τ (convexMeasureDef_594 convexMeasureDef_470 g l) = ⟨rho _ convexMeasureDef_400 g * τ, {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 l)}⟩ := by
    simp [convexMeasureDef_594, WittSubspaceNs122.move, hc g hg]
  have ht : (WittSubspaceNs122.move τ (convexMeasureDef_594 convexMeasureDef_470 g l)).top W = (convexMeasureDef_594 convexMeasureDef_400 g l).top W := by
    rw [hB]; unfold WittSubspaceNs122.top WittSubspaceNs122.polynomialRingsDef_42; simp [convexMeasureDef_594, Subgroup.coe_mul, ConvexMeasureNs106.move_mul, h1]
  have hn : (WittSubspaceNs122.move τ (convexMeasureDef_594 convexMeasureDef_470 g l)).mvpoly_poly_eq_lem_14 W = (convexMeasureDef_594 convexMeasureDef_400 g l).mvpoly_poly_eq_lem_14 W := by
    refine WittSubspaceNs122.convex_measure_eq_lem_6070 ?_
    rw [hB]; unfold WittSubspaceNs122.polynomial_rings_iff_lem_290; simp [convexMeasureDef_594, Subgroup.coe_mul, ConvexMeasureNs106.move_mul, h2]
  rw [core_arithmetic_eq_lem_892, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).2, ht, hn]

variable [W.IsDense]

private theorem combinatorics_graph_prop_lem_1602 {I : Finset CombinatoricsGraphNs16} {x : W.M.F} (h : ConvexMeasureConeNs26 I x) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x :=
  (disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 h.polynomial_rings_prop_lem_2038

private theorem combinatorics_graph_prop_of_disjoint_lem_14 {I J : Finset CombinatoricsGraphNs16} {x : W.M.F} (h : ConvexMeasureConeNs26 J x) (hd : Disjoint I J) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) (convexMeasureDef_424 W I) x :=
  (disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 fun t => convex_measure_eq_lem_4306 (h.IsTensorLiouvilleLtPred hd t)

omit [W.IsDense] in
private theorem combinatorics_graph_prop_lem_82 (r : convexMeasureDef_312) {a b z : W.M.F} (hp : CoreArithmeticNs3666.ConvexMeasureNs1122 a b (r⁻¹ • z)) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (r • a) (r • b) z := by
  unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hp ⊢; rw [← smul_inv_smul r z, convex_measure_eq_lem_3466, convex_measure_eq_lem_3466]; exact hp

theorem core_arithmetic_mem_lem_1194 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I ((rho _ ι g)⁻¹ • z))
    (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {val_iff_lem_8 (p ^ (j + 1)) (ι l)}) : z ∈ ArtinGaloisNs1492 W ι g := by
  intro l; rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem]; apply combinatorics_graph_prop_lem_82
  rcases hI l with hn | hsub
  · exact combinatorics_graph_prop_of_disjoint_lem_14 h (Finset.disjoint_singleton_left.2 hn)
  · exact combinatorics_graph_prop_lem_1602 (ConvexMeasureConeNs26.mono h hsub)

theorem core_arithmetic_mem_lem_1132 {m : ℕ} {z : W.M.F} (h : (convexMeasureDef_594 ι g m).ArtinGaloisNs2186 z) : z ∈ ArtinGaloisNs1492 W ι g := by
  refine core_arithmetic_mem_lem_1194 (I := {val_iff_lem_8 (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : val_iff_lem_8 (p ^ (j + 1)) (ι l) = val_iff_lem_8 (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem core_arithmetic_mem_lem_656 {m : ℕ} {z : W.M.F} (h : ConvexMeasureConeNs2 (matrixLinearDef_1116 ι g m) z) : z ∈ ArtinGaloisNs1492 W ι g := by
  refine core_arithmetic_mem_lem_1132 (m := m) ?_
  have h' := ConvexMeasureConeNs2.smul h (rho _ ι g)⁻¹
  rw [combinatorics_graph_eq_lem_746, ← witt_subspace_eq_lem_1874, inv_mul_cancel] at h'
  exact h'.convex_measure_prop_lem_1182 (core_arithmetic_exists_lem_612 (Finset.mem_singleton_self _))

theorem core_arithmetic_mem_lem_72 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I z)
    (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I) (g : MatrixLinearNs806 p j) : z ∈ ArtinGaloisNs1492 W ι g :=
  core_arithmetic_mem_lem_1194 (I := I) (by rwa [inv_smul_eq_iff.2 (core_arithmetic_eq_lem_10082 h hI g).symm])
    fun l => Or.inl (hI l)

theorem core_arithmetic_eq_lem_12976 (l : ℕ) (b : ℝ) :
    CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (core_arithmetic_eq_of_matrix_lem_476 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) b)
      fun z => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) := by
  obtain ⟨h1, h2⟩ := WittSubspaceNs122.matrix_linear_eq_lem_3086 (W := W) (convexMeasureDef_594 ι g l)
  exact CombinatoricsGraphNs372.core_arithmetic_eq_of_matrix_lem_476 core_arithmetic_eq_lem_9846 (core_arithmetic_mem_lem_1132 h1) (core_arithmetic_mem_lem_1132 h2) (fun z hz => hz l) b

theorem core_arithmetic_eq_lem_15524 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) : CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (ConvexMeasureNs86 W ι g β)
    fun z => β.sum fun l b => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) :=
  (CombinatoricsGraphNs372.core_arithmetic_prop_lem_1546 core_arithmetic_eq_lem_9846 fun l _ => core_arithmetic_eq_lem_12976 l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem core_arithmetic_eq_zero_lem_246 : ConvexMeasureNs86 W ι g 0 = 0 := by simp [ConvexMeasureNs86]

theorem core_arithmetic_eq_lem_3904 : ConvexMeasureNs86 W ι g (β + β') = ConvexMeasureNs86 W ι g β ⊞₂ ConvexMeasureNs86 W ι g β' :=
  (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 (CombinatoricsGraphNs372.box core_arithmetic_eq_lem_9846 (core_arithmetic_eq_lem_15524 ι g β) (core_arithmetic_eq_lem_15524 ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem core_arithmetic_eq_lem_10344 (c : ℝ≥0) : ConvexMeasureNs86 W ι g ((c : ℝ) • β) = c • ConvexMeasureNs86 W ι g β := by
  refine (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 (CombinatoricsGraphNs372.smul core_arithmetic_eq_lem_9846 (core_arithmetic_eq_lem_15524 ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem core_arithmetic_eq_lem_19420 (l : ℕ) (b : ℝ) :
    ConvexMeasureNs86 W ι g (Finsupp.single l b) = core_arithmetic_eq_of_matrix_lem_476 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) b :=
  (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 (core_arithmetic_eq_lem_12976 l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem sum_mem_lem_1868 (l : ℕ) (c : ℝ≥0) :
    ConvexMeasureNs86 W ι g (Finsupp.single l c) = c • IsMvpolyPolyIdealEqZeroPred12 W (matrixLinearDef_1116 ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [core_arithmetic_eq_lem_19420, (core_arithmetic_eq_lem_6690 ι g l).top]; simp [core_arithmetic_eq_of_matrix_lem_476, h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

theorem sum_mem_lem_1668 (s : Finset ℕ) :
    ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) =
        rho _ ι g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l))) ∧
      ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        rho _ ι g • convexMeasureDef_424 W (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
      rw [← convex_measure_eq_zero_lem_312 (W := W) ()]
      exact convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : convexMeasureDef_424 W (∅ : Finset CombinatoricsGraphNs16) = 0 := by
      have := disjoint_eq_lem_36 (W := W) (∅ : Finset CombinatoricsGraphNs16)
      rwa [FilteredRingGrading.ConvexMeasureShiftNs, h0, convex_measure_eq_lem_2438] at this
    simp [h0, h1, convex_measure_eq_zero_lem_972, core_arithmetic_eq_zero_lem_246]
  | insert a s ha ih =>
    have hd : Disjoint {val_iff_lem_8 (p ^ (j + 1)) (ι a)} (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (core_arithmetic_iff_lem_1022.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, core_arithmetic_eq_lem_3904, core_arithmetic_eq_lem_3904, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, disjoint_eq_lem_12 hd, convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814,
      core_arithmetic_eq_lem_19420, core_arithmetic_eq_lem_19420]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [core_arithmetic_eq_of_matrix_lem_476, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem, WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_594, hm, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]

theorem sum_mem_lem_1650 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    ConvexMeasureNs86 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) ι d)) ∧
    ConvexMeasureNs86 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) ι d) := by
  have hr := core_arithmetic_eq_lem_17492 (W := W) (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)
  exact ⟨(sum_mem_lem_1668 _).1.trans hr.1, (sum_mem_lem_1668 _).2.trans hr.2⟩

theorem sum_mem_lem_1016 (s : Finset ℕ) :
    ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) = IsMvpolyPolyIdealEqZeroPred12 W fun ω (l : s) => matrixLinearDef_1116 ι g l ω := by
  rw [(sum_mem_lem_1668 s).1, convex_measure_eq_lem_5350 _ ⟨_, CombinatoricsGraphNs104.convex_measure_eq_lem_6710 _⟩]
  refine convex_measure_eq_lem_5488 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [combinatorics_graph_eq_lem_746, convex_measure_eq_lem_1760] at this ⊢
    exact (combinatorics_graph_iff_lem_426 _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [combinatorics_graph_eq_lem_746, convex_measure_eq_lem_1760] at this ⊢
    exact (combinatorics_graph_iff_lem_426 _ _ _).2 this

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
