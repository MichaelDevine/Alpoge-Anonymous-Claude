module

public import Proofs.CoreArithmetic.CoreArithmeticNs962WittSubspaceEq
public import Proofs.CombinatoricsGraph.MatrixLinearNs370AbsSumMem

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : MatrixLinearNs806 p j} {d : ℕ} {β β' : ℕ →₀ ℝ}

theorem polynomial_rings_le_lem_14 (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)

abbrev matrixLinearDef_1116 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : towerBound → ZMod (p ^ (j + 1)) := sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)

theorem core_arithmetic_eq_lem_1048 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    MatrixLinearNs1134 fun ω α => matrixLinearDef_1116 ι g (i α) ω := by
  have := (convex_measure_eq_lem_5760 (polynomial_rings_le_lem_14 p j) (i.trans ι)).convex_measure_eq_lem_1760 (rho _ ι g)
  simp only [← core_arithmetic_eq_of_zmod_lem_76 (polynomial_rings_le_lem_14 p j)]
  exact this
theorem core_arithmetic_eq_lem_23982 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) : MatrixLinearNs1134 fun ω (l : s) => matrixLinearDef_1116 ι g l ω :=
  core_arithmetic_eq_lem_1048 ι g (Function.Embedding.subtype _)
theorem core_arithmetic_eq_lem_2434 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (matrixLinearDef_1116 ι g l) :=
  (convex_measure_iff_lem_316.1 (core_arithmetic_eq_lem_23982 ι g {l})).1 ⟨l, Finset.mem_singleton_self l⟩
theorem core_arithmetic_eq_lem_6690 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 ι g l).Is (matrixLinearDef_1116 ι g l) := by
  rw [WittSubspaceNs122.Is, matrixLinearDef_1116, ← core_arithmetic_eq_of_zmod_lem_76 (polynomial_rings_le_lem_14 p j), convex_measure_eq_lem_5010, convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j)]
  rfl
theorem disjoint_eq_lem_74 (g' : MatrixLinearNs806 p j) (l : ℕ) : convex_measure_eq_lem_1760 (rho _ ι g') (matrixLinearDef_1116 ι g l) = matrixLinearDef_1116 ι (g' * g) l :=
  zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j) g' _
theorem core_arithmetic_eq_of_disjoint_lem_18 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => matrixLinearDef_1116 ι g l ω) fun ω (l : t) => matrixLinearDef_1116 ι g l ω := by
  have dep : ∀ s : Finset ℕ, DependsOn (fun ω (l : s) => artinGaloisDef_50 (p ^ (j + 1)) (ι l) ω)
      ((s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := fun s _ _ e =>
    funext fun l => core_arithmetic_exists_lem_612 (Finset.mem_image_of_mem (fun l => val_iff_lem_8 _ (ι l)) l.2) e
  have := (convex_measure_prop_of_disjoint_lem_2 (dep s) (dep t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (core_arithmetic_iff_lem_1022.1 e)).2 h)).convex_measure_eq_lem_1760 (rho _ ι g)
  simp only [← core_arithmetic_eq_of_zmod_lem_76 (polynomial_rings_le_lem_14 p j)]
  exact this

theorem core_arithmetic_eq_lem_10082 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I z) (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I)
    (g : MatrixLinearNs806 p j) : rho _ ι g • z = z :=
  let ⟨d, hd⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  h _ _ (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hd) (disjoint_eq_lem_44 hI d)
theorem matrix_linear_prop_lem_1618 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (convexMeasureDef_594 ι g l).ArtinGaloisNs2186 z) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d) z := by
  have := (ConvexMeasureConeNs26.mono h (Finset.singleton_subset_iff.2 (core_arithmetic_iff_lem_872.2 ⟨l, hl, rfl⟩))).renaming
    (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)
  exact smul_inv_smul (rho _ ι g) z ▸ this

def ArtinGaloisNs1492 (W : primeZmodDef_40 p) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) : Set W.M.F :=
  {z | ∀ l, CoreArithmeticNs3666.ConvexMeasureNs1122 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) z}
theorem core_arithmetic_eq_lem_9846 : ConvexMeasureConeNs22 (ArtinGaloisNs1492 W ι g) :=
  ⟨fun _ => convex_measure_eq_zero_lem_1000 _ _, fun c _ h l => (h l).smul c, fun _ hx _ hy l => (hx l).box (WittSubspaceNs122.matrix_linear_eq_lem_3368 _) (hy l)⟩

theorem core_arithmetic_eq_lem_17492 {a : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (h : Renaming a.1 I) :
    a • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ∧ a • convexMeasureDef_424 W I = convexMeasureDef_424 W I :=
  ⟨(WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem ⟨a, I⟩).symm.trans (congrArg (fun Y => W.F (ConvexMeasureNs406.F Y)) h.convex_measure_eq_lem_6970.1),
    (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨a, I⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 I) h.convex_measure_eq_lem_6970.2).trans (one_smul _ _)⟩
theorem core_arithmetic_eq_lem_892 (a : convexMeasureDef_312) (n n' : W.M.F) (b : ℝ) : a • core_arithmetic_eq_of_matrix_lem_476 n n' b = core_arithmetic_eq_of_matrix_lem_476 (a • n) (a • n') b := by
  rw [core_arithmetic_eq_of_matrix_lem_476, convex_measure_eq_lem_3814, smul_comm, smul_comm a, core_arithmetic_eq_of_matrix_lem_476]
theorem supp_subset_lem_52 (g' : MatrixLinearNs806 p j) : rho _ ι g' • ConvexMeasureNs86 W ι g β = ConvexMeasureNs86 W ι (g' * g) β := by
  rw [ConvexMeasureNs86, abs_eq_lem_178]
  refine convex_measure_eq_lem_5068 fun l _ => ?_
  rw [core_arithmetic_eq_lem_892, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).2, convexMeasureDef_594, convexMeasureDef_594, map_mul]
  rfl
theorem core_arithmetic_prop_of_supp_lem_2 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) ι d) (ConvexMeasureNs86 W ι g β) :=
  have cone := (closed_disjoint_abs_exists_lem (X := W.M.F) (IsZmodLePred12 (p ^ (j + 1)) ι d)).1
  cone.core_arithmetic_prop_lem_1546 fun _ hl => have hl' := Finset.mem_range.1 (hβ hl)
    cone.box _ (cone.smul _ _ (matrix_linear_prop_lem_1618 hg hl' (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).1)) _
      (cone.smul _ _ (matrix_linear_prop_lem_1618 hg hl' (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2))
theorem supp_subset_lem_14 (W : primeZmodDef_40 p) (j d : ℕ) : ∃ τ : convexMeasureDef_312, ∀ (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ), MatrixLinearDigitsNs.ArtinGaloisNs846 g d →
    β.support ⊆ Finset.range d → τ • ConvexMeasureNs86 W convexMeasureDef_470 g β = ConvexMeasureNs86 W convexMeasureDef_400 g β := by
  obtain ⟨τ, comm, move⟩ := zmod_lt_lem_24 (polynomial_rings_le_lem_14 p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  rw [ConvexMeasureNs86, abs_eq_lem_178]
  refine convex_measure_eq_lem_5068 fun l hl => ?_
  obtain ⟨e, e'⟩ := move l (Finset.mem_range.1 (hβ hl))
  have var : ((convexMeasureDef_594 convexMeasureDef_470 g l).move τ).polynomialRingsDef_42 = (convexMeasureDef_594 convexMeasureDef_400 g l).polynomialRingsDef_42 := by
    rw [WittSubspaceNs122.polynomialRingsDef_42, WittSubspaceNs122.move, convexMeasureDef_594, comm g hg, Subgroup.coe_mul, ConvexMeasureNs106.move_mul, e]; rfl
  have polynomial_rings_iff_lem_290 : ((convexMeasureDef_594 convexMeasureDef_470 g l).move τ).polynomial_rings_iff_lem_290 = (convexMeasureDef_594 convexMeasureDef_400 g l).polynomial_rings_iff_lem_290 := by
    rw [WittSubspaceNs122.polynomial_rings_iff_lem_290, WittSubspaceNs122.move, convexMeasureDef_594, comm g hg, Subgroup.coe_mul, ConvexMeasureNs106.move_mul, e']; rfl
  rw [core_arithmetic_eq_lem_892, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1, ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).2, WittSubspaceNs122.convex_measure_eq_lem_6070 polynomial_rings_iff_lem_290, WittSubspaceNs122.top, var, ← WittSubspaceNs122.top]

variable [W.IsDense]
theorem core_arithmetic_mem_lem_1194 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I ((rho _ ι g)⁻¹ • z))
    (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {val_iff_lem_8 (p ^ (j + 1)) (ι l)}) : z ∈ ArtinGaloisNs1492 W ι g := fun l =>
  ((WittSubspaceNs122.matrix_linear_eq_lem_3368 _).polynomial_rings_iff_lem_330 z).1 ((hI l).elim
    (fun hl => WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (h.IsTensorLiouvilleLtPred (Finset.disjoint_singleton_left.2 hl))) fun hl => WittSubspaceNs122.convex_measure_eq_lem_4804 (h.mono hl))
theorem core_arithmetic_mem_lem_1132 {m : ℕ} {z : W.M.F} (h : (convexMeasureDef_594 ι g m).ArtinGaloisNs2186 z) : z ∈ ArtinGaloisNs1492 W ι g :=
  core_arithmetic_mem_lem_1194 h fun l => (eq_or_ne l m).elim (fun e => .inr (e ▸ subset_rfl))
    fun hl => .inl fun e => hl (ι.injective (core_arithmetic_iff_lem_1022.1 (Finset.mem_singleton.1 e)))
theorem core_arithmetic_mem_lem_656 {m : ℕ} {z : W.M.F} (h : ConvexMeasureConeNs2 (matrixLinearDef_1116 ι g m) z) : z ∈ ArtinGaloisNs1492 W ι g :=
  core_arithmetic_mem_lem_1132 (h.on (core_arithmetic_eq_lem_6690 ι g m).ge)
theorem core_arithmetic_mem_lem_72 {I : Finset CombinatoricsGraphNs16} {z : W.M.F} (h : ConvexMeasureConeNs26 I z) (hI : ∀ l, val_iff_lem_8 (p ^ (j + 1)) (ι l) ∉ I)
    (g : MatrixLinearNs806 p j) : z ∈ ArtinGaloisNs1492 W ι g :=
  core_arithmetic_mem_lem_1194 (I := I) (by rwa [← map_inv, core_arithmetic_eq_lem_10082 h hI]) fun l => .inl (hI l)

theorem core_arithmetic_eq_lem_12976 (l : ℕ) (b : ℝ) : CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (core_arithmetic_eq_of_matrix_lem_476 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) b)
    fun z => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) :=
  CombinatoricsGraphNs372.core_arithmetic_eq_of_matrix_lem_476 core_arithmetic_eq_lem_9846 (core_arithmetic_mem_lem_1132 (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).1) (core_arithmetic_mem_lem_1132 (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2) (fun _ hz => hz l) b
theorem core_arithmetic_eq_lem_15524 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) : CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (ConvexMeasureNs86 W ι g β)
    fun z => β.sum fun l b => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) :=
  CombinatoricsGraphNs372.core_arithmetic_prop_lem_1546 core_arithmetic_eq_lem_9846 fun l _ => core_arithmetic_eq_lem_12976 l (β l)

omit [W.IsDense] in
theorem core_arithmetic_eq_zero_lem_246 : ConvexMeasureNs86 W ι g 0 = 0 := convex_measure_eq_zero_lem_830 _
theorem core_arithmetic_eq_lem_3904 : ConvexMeasureNs86 W ι g (β + β') = ConvexMeasureNs86 W ι g β ⊞₂ ConvexMeasureNs86 W ι g β' :=
  (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 ((core_arithmetic_eq_lem_15524 ι g β).box core_arithmetic_eq_lem_9846 (core_arithmetic_eq_lem_15524 ι g β')) fun _ _ =>
    Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
theorem core_arithmetic_eq_lem_10344 (c : ℝ≥0) : ConvexMeasureNs86 W ι g ((c : ℝ) • β) = c • ConvexMeasureNs86 W ι g β :=
  (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 ((core_arithmetic_eq_lem_15524 ι g β).smul core_arithmetic_eq_lem_9846 c) fun _ _ => by
    rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
    simp only [smul_eq_mul, mul_assoc]
theorem core_arithmetic_eq_lem_19420 (l : ℕ) (b : ℝ) :
    ConvexMeasureNs86 W ι g (Finsupp.single l b) = core_arithmetic_eq_of_matrix_lem_476 ((convexMeasureDef_594 ι g l).top W) ((convexMeasureDef_594 ι g l).mvpoly_poly_eq_lem_14 W) b :=
  (core_arithmetic_eq_lem_15524 ι g _).convex_measure_mem_lem_14 (core_arithmetic_eq_lem_12976 l b) fun _ _ => Finsupp.sum_single_index (zero_mul _)
theorem sum_mem_lem_1868 (l : ℕ) (c : ℝ≥0) : ConvexMeasureNs86 W ι g (Finsupp.single l c) = c • IsMvpolyPolyIdealEqZeroPred12 W (matrixLinearDef_1116 ι g l) := by
  rw [core_arithmetic_eq_lem_19420, core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_coe, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22,
    convex_measure_eq_lem_2852, (core_arithmetic_eq_lem_6690 ι g l).top]

theorem sum_mem_lem_1668 (s : Finset ℕ) :
    ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) = rho _ ι g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l))) ∧
    ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l (-1)) = rho _ ι g • convexMeasureDef_424 W (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have top : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 ∅) = 0 :=
      (convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (convex_measure_eq_zero_lem_312 ())
    have neg : convexMeasureDef_424 W ∅ = 0 := by simpa [FilteredRingGrading.ConvexMeasureShiftNs, top] using disjoint_eq_lem_36 (W := W) ∅
    simp [core_arithmetic_eq_zero_lem_246, top, neg, convex_measure_eq_zero_lem_972]
  | insert a s ha ih =>
    have hd : Disjoint {val_iff_lem_8 (p ^ (j + 1)) (ι a)} (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l)) := by
      simpa [core_arithmetic_iff_lem_1022] using ha
    rw [Finset.sum_insert ha, Finset.sum_insert ha, core_arithmetic_eq_lem_3904, core_arithmetic_eq_lem_3904, ih.1, ih.2, core_arithmetic_eq_lem_19420, core_arithmetic_eq_lem_19420,
      Finset.image_insert, Finset.insert_eq, disjoint_eq_lem_12 hd, convex_measure_eq_of_disjoint_lem_66 hd, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem]
    simp [core_arithmetic_eq_of_matrix_lem_476, convexMeasureDef_594, WittSubspaceNs122.mvpoly_poly_eq_lem_14, Real.toNNReal_of_nonpos]
theorem sum_mem_lem_1650 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    ConvexMeasureNs86 W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) ι d)) ∧
    ConvexMeasureNs86 W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) ι d) :=
  have fixed := core_arithmetic_eq_lem_17492 (W := W) (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)
  ⟨(sum_mem_lem_1668 _).1.trans fixed.1, (sum_mem_lem_1668 _).2.trans fixed.2⟩
theorem sum_mem_lem_1016 (s : Finset ℕ) :
    ConvexMeasureNs86 W ι g (∑ l ∈ s, Finsupp.single l 1) = IsMvpolyPolyIdealEqZeroPred12 W fun ω (l : s) => matrixLinearDef_1116 ι g l ω := by
  have names : IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (s.image fun l => val_iff_lem_8 (p ^ (j + 1)) (ι l))) =
      IsMvpolyPolyIdealEqZeroPred12 W fun ω (l : s) => artinGaloisDef_50 (p ^ (j + 1)) (ι l) ω := by
    refine convex_measure_eq_lem_5488 (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l =>
      core_arithmetic_exists_lem_612 (Finset.mem_image_of_mem (fun l => val_iff_lem_8 _ (ι l)) l.2) fun n hn => congrFun e ⟨n, hn⟩
    obtain ⟨_, hn⟩ := n
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have statement_type_bridge : Setoid.ker (artinGaloisDef_50 (p ^ (j + 1)) (ι l)) ω ω' := congrFun e ⟨l, hl⟩
    rw [convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j)] at statement_type_bridge
    exact congrFun statement_type_bridge ⟨_, Finset.mem_singleton_self _⟩
  rw [(sum_mem_lem_1668 s).1, names]
  simp only [← core_arithmetic_eq_of_zmod_lem_76 (polynomial_rings_le_lem_14 p j)]
  exact convex_measure_eq_lem_5350 _ (convex_measure_eq_lem_5760 (polynomial_rings_le_lem_14 p j) ((Function.Embedding.subtype _).trans ι)).1

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
