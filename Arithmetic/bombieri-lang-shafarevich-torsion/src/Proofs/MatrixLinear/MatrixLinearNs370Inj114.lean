module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
abbrev injDef_114 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CombinatoricsGraphNs16 := s.image fun l => val_iff_lem_8 q (ι l)
theorem inj_disjoint_eq_lem (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => val_iff_lem_8 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)
theorem disjoint_supp_zmod_subset_lem {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (injDef_114 q ι s) (injDef_114 q ι t) :=
  (Finset.disjoint_image (inj_disjoint_eq_lem q ι)).2 h
theorem matrix_linear_prop_of_supp_zmod_lem {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ} (h : a.support ⊆ s) :
    DependsOn (sum_eq_lem_32 q ι a) (injDef_114 q ι s : Set CombinatoricsGraphNs16) := fun ω ω' e =>
  Finsupp.sum_congr fun l hl => by
    rw [artinGaloisDef_50, artinGaloisDef_50, e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]
theorem combinatorics_graph_eq_lem_6060 {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) : IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩
theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) := fun _ _ e => funext fun n => e n n.2
theorem matrix_linear_eq_lem_13914 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).top W = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := rfl
theorem matrix_linear_iff_lem_1050 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W I := one_smul _ _
theorem matrix_linear_iff_lem_1192 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y ↔ ConvexMeasureConeNs26 I y := by
  rw [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul]
theorem matrix_linear_eq_lem_4366 {γ : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (h : Renaming γ.1 I) :
    γ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ∧ γ • convexMeasureDef_424 W I = convexMeasureDef_424 W I := by
  refine ⟨?_, (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨γ, I⟩) (B' := .core_arithmetic_le_lem_6 I) h.convex_measure_eq_lem_6970.2).trans (matrix_linear_iff_lem_1050 I)⟩
  rw [← WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem ⟨γ, I⟩, WittSubspaceNs122.top, WittSubspaceNs122.polynomialRingsDef_42, h.convex_measure_eq_lem_6970.1]
  rfl

theorem matrix_linear_eq_lem_5686 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : MatrixLinearNs1134 (sum_eq_lem_32 _ ι a)) :
    rho _ ι g • x (sum_eq_lem_32 _ ι a) = x (sum_eq_lem_32 _ ι (g.1 a)) := by rw [hx _ _ ha, zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j)]
theorem matrix_linear_eq_lem_3944 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [← zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j), matrix_linear_eq_lem_716]
  exact ((convex_measure_iff_lem_316.1 (convex_measure_eq_lem_5760 (polynomial_rings_le_lem_14 p j) ⟨fun _ : Unit => ι l, fun _ _ _ => rfl⟩)).1 ()).convex_measure_eq_lem_1760 _
theorem matrix_linear_eq_lem_4274 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 ι g l).top W = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [← matrix_linear_eq_lem_5686 convex_measure_eq_zero_lem_496 ι g (a := convexMeasureDef_40 l) (matrix_linear_eq_lem_3944 ι 1 l), matrix_linear_eq_lem_716, ← (convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j) (ι l)).top,
    ← (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1, WittSubspaceNs122.move, WittSubspaceNs122.core_arithmetic_le_lem_6, mul_one, convexMeasureDef_594]
theorem matrix_linear_eq_lem_1900 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 q ι s)) = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 q (ι l)}) := by
  have list : ∀ t : List ℕ, t.Nodup →
      IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 q ι t.toFinset)) = (t.map fun l => IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 q (ι l)})).foldr (· ⊞₂ ·) 0 := fun t ht => by
    induction t with
    | nil => exact (convex_measure_eq_lem_5488 (fun _ _ _ => funext fun n => absurd n.2 (by simp)) fun _ _ _ => rfl).trans (convex_measure_eq_zero_lem_312 ())
    | cons a t ih =>
      obtain ⟨ha, ht⟩ := List.nodup_cons.1 ht
      rw [List.toFinset_cons, Finset.insert_eq, injDef_114, Finset.image_union, disjoint_eq_lem_12 (disjoint_supp_zmod_subset_lem (by simpa using ha)),
        ih ht, injDef_114, Finset.image_singleton]
      rfl
  have := list _ s.nodup_toList
  rwa [Finset.toList_toFinset] at this
theorem matrix_linear_eq_lem_3336 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    rho _ ι g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) ι s)) = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [matrix_linear_eq_lem_1900, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun l _ => ((convexMeasureDef_594 ι g l).convex_measure_eq_zero_of_disjoint_lem.symm).trans (matrix_linear_eq_lem_4274 ι g l)
theorem matrix_linear_eq_lem_8422 (ι : ℕ ↪ ℕ) {g : MatrixLinearNs806 p j} {d : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) ι d)) = core_arithmetic_prop_lem_1546 (Finset.range d) fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [← matrix_linear_eq_lem_3336, ← (matrix_linear_eq_lem_4366 (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)).1]
  rfl
theorem matrix_linear_eq_lem_4270 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    ConvexMeasureNs86 W ι g β = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  have supp : β.support = s := by
    ext i
    simp [hβ]
  rw [ConvexMeasureNs86, supp]
  exact convex_measure_eq_lem_5068 fun l hl => by simp [core_arithmetic_eq_of_matrix_lem_476, hβ, hl, matrix_linear_eq_lem_4274, Real.toNNReal_of_nonpos]

variable [W.IsDense]
theorem matrix_linear_prop_lem_840 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {x : W.M.F} (hx : ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x) :
    ConvexMeasureFlatNs E x (IsMvpolyPolyIdealEqZeroPred12 W E) := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  refine ⟨hx.1, convex_measure_eq_lem_3042 hE.1, ?_, hx.2, convex_measure_eq_lem_6708 hE.1⟩
  simpa [hB.top] using (convex_measure_prop_lem_938 B.matrix_linear_eq_lem_3368 ⟨B.coreArithmeticDef_824.1, B.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩ ⟨B.coreArithmeticDef_824.2, B.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩ hx.1
    (WittSubspaceNs122.convex_measure_eq_lem_4804 (hx.2.on hB.ge)) 1).1

variable {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : towerBound → ZMod (p ^ (j + 1))}
include h hG
theorem matrix_linear_eq_lem_1246 (hL : MatrixLinearNs1134 L) : ConvexMeasureFlatNs L (IsConvexMeasureExistsPred2 G c L) (IsConvexMeasureExistsPred2 G c' L) := by
  have absDef_574 : ConvexMeasureConeNs14 (convexMeasureDef_394 G L ⊞₂ G.up (j + 1) L) := by simpa using (hG.convex_measure_prop_lem_636 h hL).2.2 1 1
  refine ⟨(artin_galois_mem_lem_414 h hG hL).1, (artin_galois_mem_lem_414 h hG hL).1, ?_, (artin_galois_mem_lem_414 h hG hL).2, (artin_galois_mem_lem_414 h hG hL).2⟩
  by_cases e : c ↔ c'
  · rw [show IsConvexMeasureExistsPred2 G c' L = IsConvexMeasureExistsPred2 G c L from if_congr e.symm rfl rfl]
    exact (convex_measure_mem_lem_460 (artin_galois_mem_lem_414 h hG hL).1 (artin_galois_mem_lem_414 h hG hL).2).box
  · by_cases hc : c
    · rwa [matrix_linear_eq_lem_11336 G hc, matrix_linear_eq_lem_232 G (by tauto)]
    · rwa [matrix_linear_eq_lem_232 G hc, matrix_linear_eq_lem_11336 G (by tauto), convex_measure_eq_lem_5090]
theorem convex_measure_eq_zero_lem_606 (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (IsConvexMeasureExistsPred2 G c L) (IsConvexMeasureExistsPred2 G c' L) = j * absDef_16 η + if c ∧ c' then Real.log p else 0 := by
  have absDef_574 := (hG.convex_measure_prop_lem_636 h hL).1
  by_cases hc : c <;> by_cases hc' : c' <;> simp only [IsConvexMeasureExistsPred2, hc, hc', ite_true, ite_false, and_true, and_false]
  · rw [convex_measure_eq_zero_lem_266, (hG.log_eq_lem_234 h hL).2, add_comm]
  · rw [absDef_574, add_zero]
  · rw [convex_measure_eq_lem_500, absDef_574, add_zero]
  · rw [convex_measure_eq_zero_lem_266, hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ)), add_zero]
theorem log_card_sum_lt_lem (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (IsConvexMeasureExistsPred2 G c L) (IsMvpolyPolyIdealEqZeroPred12 W L) = j * absDef_16 η + if c then Real.log p else 0 := by
  by_cases hc : c <;> simp only [IsConvexMeasureExistsPred2, hc, ite_true, ite_false]
  · rw [convex_measure_eq_lem_500, (hG.log_eq_lem_234 h hL).1, add_comm]
  · rw [convex_measure_eq_lem_500, (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem card_sum_mem_lem_72 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  simp [Finset.sum_add_distrib, Finset.inter_eq_right.2 hs]

theorem matrix_linear_eq_of_supp_lem_8 (g : MatrixLinearNs806 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c] {t : Finset ℕ}
    (ht : ∀ i ∈ s, (matrix_linear_exists_lem g i).support ⊆ t) : ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  ⟨(sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g s) fun i _ => matrix_linear_eq_lem_1246 (c' := True) h hG (matrix_linear_eq_lem_2208 g i)).1,
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i hi =>
      (artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i)).2.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (ht i hi)))⟩
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ}
include h hG
theorem MatrixLinearNs2036.matrix_linear_eq_lem_810 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : convexMeasureDef_100 G d = submoduleZmodDef G g ∅ d :=
  matrix_linear_eq_of_submodule_zmod_lem_2 h hG (submodule_zmod_lt_lem_2 hg) (submodule_zmod_lt_lem_2 (matrix_linear_le_lem_66 d))
theorem matrix_linear_le_lem_1788 : zmodZmodDef_114 G ⊥ d = convexMeasureDef_100 G d := (matrix_linear_exists_lem_874 h hG (submodule_zmod_lt_lem_2 (matrix_linear_le_lem_66 d))).trans rfl
theorem matrix_linear_eq_lem_5720 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) : zmodZmodDef_114 G ComplexAnalyticNs18 (d + 1) = zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d)) := by
  obtain ⟨g, s, ha⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  rw [matrix_linear_exists_lem_874 h hG ha, matrix_linear_exists_lem_874 h hG (ha.mono d.le_succ), matrix_linear_mem_lem_286, Finset.range_add_one,
    (matrix_linear_eq_lem_14068 h hG g _ _).matrix_linear_prop_lem_14 Finset.notMem_range_self, convex_measure_eq_lem_5090,
    matrix_linear_eq_lem_232 G fun hd => Finset.notMem_range_self (ha.2.1 hd), matrix_linear_exists_lem, ha.1.1 d le_rfl, matrix_linear_mem_lem_286]
theorem matrix_linear_le_lem_966 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ConvexMeasureConeNs14 (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ ∀ u, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) u := by
  obtain ⟨g, s, ha⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  have basic := matrix_linear_eq_of_supp_lem_8 h hG g (Finset.range d) (· ∈ s) fun i hi => ha.1.2 i (Finset.mem_range.1 hi)
  rw [matrix_linear_exists_lem_874 h hG ha]
  refine ⟨basic.1, basic.2, fun u hu => ?_⟩
  rw [convex_measure_eq_lem_500]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (abs_sum_le_lem_160 u _ _)
  rw [convex_measure_eq_lem_500]
  exact convex_measure_le_lem_1746 (zmod_eq_lem_508 (c := i ∈ s) h hG) (tot_deg_le_lem_52 h hG id) (matrix_linear_eq_lem_2208 g i) hu
theorem matrix_linear_eq_lem_968 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hB' : ∀ a, zmodZmodDef_66 a ∈ ComplexAnalyticNs18 ↔ zmodZmodDef_66 (g.1 a) ∈ h_submodule_hyp_56) :
    rho _ convexMeasureDef_470 g • zmodZmodDef_114 G ComplexAnalyticNs18 d = zmodZmodDef_114 G h_submodule_hyp_56 d := by
  obtain ⟨k, s, ha⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  rw [matrix_linear_exists_lem_874 h hG ha, matrix_linear_exists_lem_874 h hG (ha.move hg hB'), matrix_linear_mem_lem_286, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ => matrix_linear_eq_lem_5686 (zmod_eq_lem_508 h hG).eqv convexMeasureDef_470 g (matrix_linear_eq_lem_2208 k i)
theorem finrank_submodule_log_eq_lem (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) : tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d) =
    d * (j * absDef_16 η) + Module.finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) * Real.log p ∧
    zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) d := by
  obtain ⟨g, s, s', a, a', sup, inf⟩ := combinatorics_graph_exists_of_submodule_zmod_lem_2 (j := j) hB hB'
  have prod := fun t t' : Finset ℕ => sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g (Finset.range d))
    fun i _ => matrix_linear_eq_lem_1246 (c := i ∈ t) (c' := i ∈ t') h hG (matrix_linear_eq_lem_2208 g i)
  rw [matrix_linear_exists_lem_874 h hG a, matrix_linear_exists_lem_874 h hG a', matrix_linear_exists_lem_874 h hG sup, matrix_linear_exists_lem_874 h hG inf, matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, (prod s s').2.1,
    (prod s s').2.2, (prod _ _).2.2, inf.finrank_card_zmod_le_lem, ← card_sum_mem_lem_72 inf.2.1]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_, convex_measure_eq_lem_5068 fun i _ => ?_⟩
  · simp only [convex_measure_eq_zero_lem_606 h hG (matrix_linear_eq_lem_2208 g i), Finset.mem_inter]
  · by_cases hi : i ∈ s <;> by_cases hi' : i ∈ s' <;> simp [IsConvexMeasureExistsPred2, hi, hi', convex_measure_eq_lem_5090]
theorem MatrixLinearNs2036.matrix_linear_eq_lem_8780 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) : tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) =
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d) := by
  rw [matrixLinearDef_644, (finrank_submodule_log_eq_lem h hG hB le_rfl).1, inf_eq_left.2 hB]
  obtain ⟨g, s, a⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  rw [matrix_linear_exists_lem_874 h hG a, matrix_linear_eq_lem_8422 convexMeasureDef_470 a.1, matrix_linear_mem_lem_286, a.finrank_card_zmod_le_lem, ← card_sum_mem_lem_72 a.2.1,
    (sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g (Finset.range d))
      fun i _ => matrix_linear_prop_lem_840 (matrix_linear_eq_lem_2208 g i) (artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i))).2.1]
  exact Finset.sum_congr rfl fun i _ => log_card_sum_lt_lem h hG (matrix_linear_eq_lem_2208 g i)
theorem matrix_linear_eq_of_supp_lem_6 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := combinatorics_graph_exists_of_supp_lem hB ha matrix_det_le_of_cont_lem
  rw [matrix_linear_exists_lem_874 h hG ad, matrix_linear_mem_lem_286, ← matrix_linear_eq_lem_232 G not_false, (convex_measure_eq_lem_6024 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g _)
    (fun i _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i)) (Finset.mem_range.2 hi) (matrix_linear_eq_lem_1246 h hG (matrix_linear_eq_lem_2208 g i))).1,
    convex_measure_eq_zero_lem_606 h hG (matrix_linear_eq_lem_2208 g i)]
  simp
theorem MatrixLinearNs2036.matrix_linear_eq_of_supp_lem_30 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := combinatorics_graph_exists_of_supp_lem (ComplexAnalyticNs18 := ⊥) bot_le ha matrix_det_le_of_cont_lem
  have u := matrix_linear_eq_lem_2208 g
  rw [matrix_linear_eq_lem_8422 convexMeasureDef_470 ad.1, ← matrix_linear_eq_lem_232 G not_false, (convex_measure_eq_lem_6024 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g _)
    (fun i _ => ⟨convex_measure_eq_lem_3042 (u i).1, convex_measure_eq_lem_6708 (u i).1⟩) (Finset.mem_range.2 hi) (matrix_linear_prop_lem_840 (u i) (artin_galois_mem_lem_414 h hG (u i))).symm).1,
    convex_measure_eq_lem_500, log_card_sum_lt_lem h hG (u i)]
  simp
theorem submodule_zmod_eq_of_supp_lem {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    convexMeasureDef_394 G (artinGaloisDef_1418 a) ⊞₂ convexMeasureDef_100 G d = zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 a}) d ⊞₂ G.up (j + 1) (artinGaloisDef_1418 a) := by
  obtain ⟨g, s, i, ad, hi, rfl⟩ := combinatorics_graph_exists_of_supp_lem (ComplexAnalyticNs18 := ⊥) bot_le ha matrix_det_le_of_cont_lem
  have prod := fun (t : Finset ℕ) (c : Prop) [Decidable c] => (convex_measure_eq_lem_6024 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g _)
    (fun i _ => artin_galois_mem_lem_414 (c := i ∈ t) h hG (matrix_linear_eq_lem_2208 g i)) (Finset.mem_range.2 hi)
    (matrix_linear_eq_lem_1246 (c' := c) h hG (matrix_linear_eq_lem_2208 g i))).2
  rw [matrix_linear_exists_lem_874 h hG (submodule_zmod_prop_lem ad.1 hi), matrix_linear_eq_lem_810 h hG ad.1, convex_measure_eq_lem_5090, ← matrix_linear_eq_lem_11336 G trivial, ← matrix_linear_eq_lem_232 G not_false,
    matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, prod, prod]
  refine convex_measure_eq_lem_5068 fun i' _ => ?_
  by_cases e : i' = i <;> simp [IsConvexMeasureExistsPred2, e, convex_measure_eq_lem_5090]

end PlacedTensorLiouville.MatrixLinearNs370
