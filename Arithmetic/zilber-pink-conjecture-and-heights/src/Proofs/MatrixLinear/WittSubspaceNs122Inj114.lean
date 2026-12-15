module

public import Proofs.MatrixLinear.MatrixLinearNs2036ConvexMeasureExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (Is coreArithmeticDef_824 matrix_linear_eq_lem_3086 top convex_measure_eq_zero_of_disjoint_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is (core_arithmetic_eq_lem_236 top)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122.Is
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs956 sum_eq_zero_of_submodule_card_lem propIndicator convex_measure_lt_lem_230 disjoint_eq_lem_12 matrix_linear_eq_of_lin_indep_zmod_lem_12)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (ConvexMeasureFlatNs convex_measure_mem_lem_460 matrix_linear_le_lem_66 sum_mem_lem_718 convex_measure_eq_lem_6024)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

abbrev injDef_114 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset CombinatoricsGraphNs16 := s.image fun l => val_iff_lem_8 q (ι l)

theorem inj_disjoint_eq_lem (q : ℕ) (ι : ℕ ↪ ℕ) : Function.Injective fun l => val_iff_lem_8 q (ι l) :=
  fun _ _ e => ι.injective (congrArg Prod.snd e)

theorem disjoint_supp_zmod_subset_lem {q : ℕ} {ι : ℕ ↪ ℕ} {s t : Finset ℕ} (h : Disjoint s t) :
    Disjoint (injDef_114 q ι s) (injDef_114 q ι t) :=
  (Finset.disjoint_image (inj_disjoint_eq_lem q ι)).2 h

theorem matrix_linear_prop_of_supp_zmod_lem {q : ℕ} (ι : ℕ ↪ ℕ) {a : ℕ →₀ ZMod q} {s : Finset ℕ}
    (h : a.support ⊆ s) : DependsOn (sum_eq_lem_32 q ι a) (injDef_114 q ι s : Set CombinatoricsGraphNs16) := fun _ _ e =>
  Finsupp.sum_congr fun l hl => by
    simp only [artinGaloisDef_50]; rw [e _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (h hl)))]

theorem combinatorics_graph_eq_lem_6060 {Γ : Type} {Z : towerBound → Γ} {I : Finset CombinatoricsGraphNs16} (h : DependsOn Z (I : Set CombinatoricsGraphNs16)) :
    IsConvexMeasureEqPred184 Z (IsPrimeLePred116 I) :=
  fun _ _ e => h fun n hn => congrFun e ⟨n, hn⟩

theorem convex_measure_eq_lem_6710 (I : Finset CombinatoricsGraphNs16) : DependsOn (IsPrimeLePred116 I) (I : Set CombinatoricsGraphNs16) :=
  fun _ _ e => funext fun n => e n n.2

theorem matrix_linear_eq_lem_13914 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).top W = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) := rfl

theorem matrix_linear_iff_lem_1050 (I : Finset CombinatoricsGraphNs16) : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).mvpoly_poly_eq_lem_14 W = convexMeasureDef_424 W I :=
  one_smul _ _

theorem matrix_linear_iff_lem_1192 {I : Finset CombinatoricsGraphNs16} {y : W.M.F} : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).ArtinGaloisNs2186 y ↔ ConvexMeasureConeNs26 I y := by
  show ConvexMeasureConeNs26 I ((1 : convexMeasureDef_312)⁻¹ • y) ↔ _
  rw [inv_one, one_smul]

theorem matrix_linear_eq_lem_4366 {γ : convexMeasureDef_312} {I : Finset CombinatoricsGraphNs16} (h : Renaming γ.1 I) :
    γ • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) ∧ γ • convexMeasureDef_424 W I = convexMeasureDef_424 W I :=
  ⟨(WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem ⟨γ, I⟩).symm.trans (congrArg (fun Y => W.F (ConvexMeasureNs406.F Y)) h.convex_measure_eq_lem_6970.1),
    (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨γ, I⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 I) h.convex_measure_eq_lem_6970.2).trans (one_smul _ _)⟩

theorem matrix_linear_eq_lem_5686 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j}
    (ha : MatrixLinearNs1134 (sum_eq_lem_32 _ ι a)) : rho _ ι g • x (sum_eq_lem_32 _ ι a) = x (sum_eq_lem_32 _ ι (g.1 a)) := by
  rw [hx _ _ ha, zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j)]

theorem matrix_linear_eq_lem_3944 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) : MatrixLinearNs1134 (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) :=
  (convex_measure_iff_lem_316.1 (matrix_linear_eq_of_lin_indep_zmod_lem_12 ι (fun _ : Unit => matrix_linear_exists_lem g l)
    (linearIndependent_unique_iff.2 (matrix_linear_ne_zero_lem_426 g l)))).1 ()

theorem matrix_linear_eq_lem_4274 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (l : ℕ) :
    (convexMeasureDef_594 ι g l).top W = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  have hc := convex_measure_lt_lem_230 (polynomial_rings_le_lem_14 p j) (ι l)
  rw [WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem]; show rho _ ι g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 (p ^ (j + 1)) (ι l)}) = _
  rw [(matrix_linear_eq_lem_13914 (W := W) _).symm.trans (WittSubspaceNs122.Is.top hc), convex_measure_eq_lem_5350 _ (WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 hc),
    ← matrix_linear_eq_lem_716, zmod_le_lem_22 ι (polynomial_rings_le_lem_14 p j)]

private theorem abs_eq_lem_920 {K : Type} [Field K] {W : ConvexMeasureNs210 K} (q : ℕ) (ι : ℕ ↪ ℕ) :
    ∀ L : List ℕ, L.Nodup → IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (L.toFinset.image fun l => val_iff_lem_8 q (ι l))) =
      (L.map fun l => IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 q (ι l)})).foldr (fun a b => box a b) 0
  | [], _ => by
    rw [List.toFinset_nil, Finset.image_empty, ← convex_measure_eq_zero_lem_312 (W := W) ()]
    exact convex_measure_eq_lem_5488 (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
  | a :: L, hn => by
    have hd : Disjoint ({val_iff_lem_8 q (ι a)} : Finset CombinatoricsGraphNs16) (L.toFinset.image fun l => val_iff_lem_8 q (ι l)) :=
      Finset.disjoint_singleton_left.2 fun hm => by
        obtain ⟨x, hx, e⟩ := Finset.mem_image.1 hm
        exact (List.nodup_cons.1 hn).1 (inj_disjoint_eq_lem q ι e ▸ List.mem_toFinset.1 hx)
    rw [List.toFinset_cons, Finset.image_insert, Finset.insert_eq, disjoint_eq_lem_12 hd,
      abs_eq_lem_920 q ι L (List.nodup_cons.1 hn).2]
    rfl

theorem matrix_linear_eq_lem_1900 (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 q ι s)) = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 {val_iff_lem_8 q (ι l)}) := by
  have := abs_eq_lem_920 (W := W) q ι s.toList s.nodup_toList
  rwa [Finset.toList_toFinset] at this

theorem matrix_linear_eq_lem_3336 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (s : Finset ℕ) :
    rho _ ι g • IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) ι s)) = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [matrix_linear_eq_lem_1900, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun l _ => by rw [← matrix_linear_eq_lem_4274, WittSubspaceNs122.convex_measure_eq_zero_of_disjoint_lem]; rfl

theorem matrix_linear_eq_lem_8422 (ι : ℕ ↪ ℕ) {g : MatrixLinearNs806 p j} {d : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) ι d)) =
      core_arithmetic_prop_lem_1546 (Finset.range d) fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  rw [← (matrix_linear_eq_lem_4366 (W := W) (matrix_linear_eq_of_zmod_lem_96 ι (polynomial_rings_le_lem_14 p j) hg)).1]
  exact matrix_linear_eq_lem_3336 ι g (Finset.range d)

theorem matrix_linear_eq_lem_4270 (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) {s : Finset ℕ} {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    ConvexMeasureNs86 W ι g β = core_arithmetic_prop_lem_1546 s fun l => IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g l)) := by
  have e : β.support = s := by ext i; simp [Finsupp.mem_support_iff, hβ]
  rw [ConvexMeasureNs86, e]
  refine convex_measure_eq_lem_5068 fun l hl => ?_
  rw [hβ, ite_eq_left hl, matrix_linear_eq_lem_4274]
  simp [core_arithmetic_eq_of_matrix_lem_476]
  rw [Real.toNNReal_of_nonpos (by norm_num), CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852]

variable [W.IsDense]

theorem matrix_linear_prop_lem_840 {Γ : Type} [Fintype Γ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) {x : W.M.F}
    (hx : ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x) : ConvexMeasureFlatNs E x (IsMvpolyPolyIdealEqZeroPred12 W E) := by
  obtain ⟨_, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  have htop : WittSubspaceNs122.top W B = IsMvpolyPolyIdealEqZeroPred12 W E := WittSubspaceNs122.Is.top hB
  rw [← htop]
  refine ⟨hx.1, (WittSubspaceNs122.coreArithmeticDef_824 B).1, ?_, hx.2, htop ▸ convex_measure_eq_lem_6708 (WittSubspaceNs122.Is.core_arithmetic_eq_lem_236 hB)⟩
  simpa using (convex_measure_prop_lem_938 (WittSubspaceNs122.matrix_linear_eq_lem_3368 B) ⟨(WittSubspaceNs122.coreArithmeticDef_824 B).1, (WittSubspaceNs122.matrix_linear_eq_lem_3086 B).1.convex_measure_eq_lem_4508⟩
    ⟨(WittSubspaceNs122.coreArithmeticDef_824 B).2, (WittSubspaceNs122.matrix_linear_eq_lem_3086 B).2.convex_measure_eq_lem_4508⟩ hx.1 (WittSubspaceNs122.convex_measure_eq_lem_4804 (hx.2.on (le_of_eq hB.symm))) 1).1

variable {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {c c' : Prop} [Decidable c] [Decidable c'] {L : towerBound → ZMod (p ^ (j + 1))}

include h hG

omit h hG in
private theorem convex_measure_le_lem_882 (hL : MatrixLinearNs1134 L) : MatrixLinearNs1134 (zmodZmodDef p j ∘ L) := by
  convert hL.comp (convex_measure_prop_of_surj_lem_8 (ZMod.castHom (pow_dvd_pow p j.le_succ)
    (ZMod (p ^ j))).toAddMonoidHom (ZMod.ringHom_surjective _)) using 1
  funext ω
  exact (ZMod.cast_eq_val (L ω)).symm

theorem matrix_linear_eq_lem_1246 (hL : MatrixLinearNs1134 L) : ConvexMeasureFlatNs L (IsConvexMeasureExistsPred2 G c L) (IsConvexMeasureExistsPred2 G c' L) := by
  have hf := artin_galois_mem_lem_414 h hG (c := True) hL
  have hg := artin_galois_mem_lem_414 h hG (c := False) hL
  have hb := (hG.convex_measure_prop_lem_636 h hL).2.2 1 1
  rw [one_smul, one_smul] at hb
  have hd : ConvexMeasureFlatNs L (convexMeasureDef_394 G L) (G.up (j + 1) L) := ⟨hf.1, hg.1, hb, hf.2, hg.2⟩
  unfold IsConvexMeasureExistsPred2; split_ifs
  exacts [convex_measure_mem_lem_460 hf.1 hf.2, hd, hd.symm, convex_measure_mem_lem_460 hg.1 hg.2]

theorem convex_measure_eq_zero_lem_606 (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (IsConvexMeasureExistsPred2 G c L) (IsConvexMeasureExistsPred2 G c' L) = j * absDef_16 η + if c ∧ c' then Real.log p else 0 := by
  have := (hG.convex_measure_prop_lem_636 h hL).1
  unfold IsConvexMeasureExistsPred2; split_ifs <;> simp_all [convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 (G.up _ _), (hG.log_eq_lem_234 h hL).2,
    hG.finrank_abs_zmod_eq_lem h (convex_measure_le_lem_882 hL)] <;> ring

theorem log_card_sum_lt_lem (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (IsConvexMeasureExistsPred2 G c L) (IsMvpolyPolyIdealEqZeroPred12 W L) = j * absDef_16 η + if c then Real.log p else 0 := by
  unfold IsConvexMeasureExistsPred2; split_ifs
  · rw [convex_measure_eq_lem_500, (hG.log_eq_lem_234 h hL).1, add_comm]
  · rw [convex_measure_eq_lem_500, (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 L hL, add_zero]

omit h hG [W.IsDense] in
theorem card_sum_mem_lem_72 {d : ℕ} {s : Finset ℕ} (hs : s ⊆ Finset.range d) (a b : ℝ) :
    ∑ i ∈ Finset.range d, (a + if i ∈ s then b else 0) = d * a + s.card * b := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hs, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]

theorem matrix_linear_eq_of_supp_lem_8 (g : MatrixLinearNs806 p j) (s : Finset ℕ) (c : ℕ → Prop) [DecidablePred c]
    {t : Finset ℕ} (ht : ∀ i ∈ s, (matrix_linear_exists_lem g i).support ⊆ t) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  have hm := fun i => artin_galois_mem_lem_414 h hG (c := c i) (matrix_linear_eq_lem_2208 g i)
  refine ⟨(sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g s)
    fun i _ => convex_measure_mem_lem_460 (hm i).1 (hm i).2).1, ?_⟩
  exact (closed_abs_mem_lem_4 _).1.core_arithmetic_prop_lem_1546 fun i hi =>
    (hm i).2.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (ht i hi)))

end MatrixLinearNs2036

open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d : ℕ}

include h hG

omit h hG [W.IsDense] in
private theorem log_card_subset_lem (G : ConvexMeasureNs1340 W j) (d : ℕ) : convexMeasureDef_100 G d = submoduleZmodDef G 1 ∅ d :=
  convex_measure_eq_lem_5068 fun l _ => by simp

private theorem log_card_eq_lem_14 (g : MatrixLinearNs806 p j) {s s' : Finset ℕ} (hs : s ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (submoduleZmodDef G g s d) (submoduleZmodDef G g s' d) = d * (j * absDef_16 η) + (s ∩ s').card * Real.log p := by
  rw [matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, (sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g _)
      fun i _ => matrix_linear_eq_lem_1246 h hG (c := i ∈ s) (c' := i ∈ s') (matrix_linear_eq_lem_2208 g i)).2.1,
    ← card_sum_mem_lem_72 (Finset.inter_subset_left.trans hs)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [convex_measure_eq_zero_lem_606 h hG (matrix_linear_eq_lem_2208 g i)]
  simp [Finset.mem_inter]

theorem MatrixLinearNs2036.matrix_linear_eq_lem_810 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : convexMeasureDef_100 G d = submoduleZmodDef G g ∅ d := by
  rw [log_card_subset_lem, ← matrix_linear_exists_lem_874 h hG (submodule_zmod_lt_lem_2 (matrix_linear_le_lem_66 d)), matrix_linear_exists_lem_874 h hG (submodule_zmod_lt_lem_2 hg)]

theorem matrix_linear_le_lem_1788 : zmodZmodDef_114 G ⊥ d = convexMeasureDef_100 G d :=
  (matrix_linear_exists_lem_874 h hG (submodule_zmod_lt_lem_2 (matrix_linear_le_lem_66 d))).trans (log_card_subset_lem G d).symm

theorem matrix_linear_eq_lem_5720 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    zmodZmodDef_114 G ComplexAnalyticNs18 (d + 1) = zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d)) := by
  obtain ⟨g, s, hA⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hB
  rw [matrix_linear_exists_lem_874 h hG (hA.mono (Nat.le_succ d)), matrix_linear_exists_lem_874 h hG hA, matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, Finset.range_add_one,
    (matrix_linear_eq_lem_14068 h hG g (insert d (Finset.range d)) (· ∈ s)).matrix_linear_prop_lem_14 (by simp), convex_measure_eq_lem_5090]
  have hd : d ∉ s := fun hs => by simpa using hA.2.1 hs
  rw [matrix_linear_eq_lem_232 G hd, show matrix_linear_exists_lem g d = convexMeasureDef_40 d from hA.1.1 d le_rfl]

theorem matrix_linear_le_lem_966 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ConvexMeasureConeNs14 (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧
      ∀ u, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) u := by
  obtain ⟨g, s, hA⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hB
  rw [matrix_linear_exists_lem_874 h hG hA, matrix_linear_mem_lem_286]
  obtain ⟨hN, h_step_hyp_43650⟩ := matrix_linear_eq_of_supp_lem_8 h hG g (Finset.range d) (· ∈ s)
    fun i hi => hA.1.2 i (Finset.mem_range.1 hi)
  refine ⟨hN, h_step_hyp_43650, fun u hu => ?_⟩
  rw [convex_measure_eq_lem_500]
  refine le_trans (Finset.sum_nonneg fun i _ => ?_) (abs_sum_le_lem_160 u _ _)
  rw [convex_measure_eq_lem_500]
  exact convex_measure_le_lem_1746 (zmod_eq_lem_508 h hG) (tot_deg_le_lem_52 h hG id) (matrix_linear_eq_lem_2208 g i) hu

theorem matrix_linear_eq_lem_968 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d)
    (hB' : ∀ a, zmodZmodDef_66 a ∈ ComplexAnalyticNs18 ↔ zmodZmodDef_66 (g.1 a) ∈ h_submodule_hyp_56) : rho _ convexMeasureDef_470 g • zmodZmodDef_114 G ComplexAnalyticNs18 d = zmodZmodDef_114 G h_submodule_hyp_56 d := by
  obtain ⟨g₀, s, hA⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hB
  rw [matrix_linear_exists_lem_874 h hG hA, matrix_linear_exists_lem_874 h hG (hA.move hg hB'), matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ => matrix_linear_eq_lem_5686 (zmod_eq_lem_508 h hG).eqv convexMeasureDef_470 g (matrix_linear_eq_lem_2208 g₀ i)

theorem finrank_submodule_log_eq_lem (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) : tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d) =
    d * (j * absDef_16 η) + Module.finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) * Real.log p ∧
    zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56) d := by
  obtain ⟨g, s, s', h1, h2, h3, h4⟩ := combinatorics_graph_exists_of_submodule_zmod_lem_2 hB hB'
  rw [matrix_linear_exists_lem_874 h hG h1, matrix_linear_exists_lem_874 h hG h2, matrix_linear_exists_lem_874 h hG h3, matrix_linear_exists_lem_874 h hG h4, h4.finrank_card_zmod_le_lem]
  refine ⟨log_card_eq_lem_14 h hG g h1.2.1, ?_⟩
  have P := fun (s s' : Finset ℕ) => (sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g (.range d))
    fun i _ => matrix_linear_eq_lem_1246 h hG (c := i ∈ s) (c' := i ∈ s') (matrix_linear_eq_lem_2208 g i)).2.2
  simp only [matrix_linear_mem_lem_286]
  rw [P, P]
  refine convex_measure_eq_lem_5068 fun i _ => ?_
  unfold IsConvexMeasureExistsPred2
  by_cases ha : i ∈ s <;> by_cases hb : i ∈ s' <;> simp [ha, hb, convex_measure_eq_lem_5090]

theorem MatrixLinearNs2036.matrix_linear_eq_lem_8780 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) = tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d) := by
  obtain ⟨g, s, hA⟩ := combinatorics_graph_exists_of_submodule_zmod_lem hB
  rw [show matrixLinearDef_644 G d = zmodZmodDef_114 G (MatrixLinearNs2008 p d) d from rfl, matrix_linear_exists_lem_874 h hG hA, matrix_linear_exists_lem_874 h hG (combinatorics_graph_eq_lem_5020 hA.1),
    log_card_eq_lem_14 h hG g hA.2.1, matrix_linear_eq_lem_8422 convexMeasureDef_470 hA.1, matrix_linear_mem_lem_286,
    (sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g _) fun i _ =>
      matrix_linear_prop_lem_840 (matrix_linear_eq_lem_2208 g i) (artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g i))).2.1,
    Finset.inter_eq_left.2 hA.2.1, ← card_sum_mem_lem_72 hA.2.1]
  exact Finset.sum_congr rfl fun i _ => log_card_sum_lt_lem h hG (matrix_linear_eq_lem_2208 g i)

theorem matrix_linear_eq_of_supp_lem_6 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0)
    (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) : tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := combinatorics_graph_exists_of_supp_lem hB ha matrix_det_le_of_cont_lem
  rw [matrix_linear_exists_lem_874 h hG hA, matrix_linear_mem_lem_286, ← hga, ← matrix_linear_eq_lem_232 G (Finset.notMem_empty i),
    (convex_measure_eq_lem_6024 (lin_indep_zmod_eq_lem_8 g _)
      (fun k _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g k)) (Finset.mem_range.2 hi)
      (matrix_linear_eq_lem_1246 h hG (matrix_linear_eq_lem_2208 g i))).1,
    convex_measure_eq_zero_lem_606 h hG (matrix_linear_eq_lem_2208 g i)]
  simp

theorem MatrixLinearNs2036.matrix_linear_eq_of_supp_lem_30 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) (G.up (j + 1) (artinGaloisDef_1418 a)) = j * absDef_16 η := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := combinatorics_graph_exists_of_supp_lem (ComplexAnalyticNs18 := ⊥) bot_le ha matrix_det_le_of_cont_lem
  have hD := fun k => matrix_linear_prop_lem_840 (matrix_linear_eq_lem_2208 g k) (artin_galois_mem_lem_414 h hG (c := False) (matrix_linear_eq_lem_2208 g k))
  have hU := hG.zmod_lt_lem_36 h j.le_succ
  rw [matrix_linear_eq_lem_8422 convexMeasureDef_470 hA.1, ← hga,
    (convex_measure_eq_lem_6024 (lin_indep_zmod_eq_lem_8 g _)
      (fun k _ => ⟨(hD k).val_fld_2454, (hD k).fix'⟩) (Finset.mem_range.2 hi)
      (matrix_linear_prop_lem_840 (matrix_linear_eq_lem_2208 g i) ⟨hU.1.coreArithmeticDef_824 _ (matrix_linear_eq_lem_2208 g i), hU.1.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_2208 g i)⟩).symm).1]
  exact hU.2.2.2.2.1 _ (matrix_linear_eq_lem_2208 g i)

theorem submodule_zmod_eq_of_supp_lem {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (matrix_det_le_of_cont_lem : a.support ⊆ Finset.range d) :
    convexMeasureDef_394 G (artinGaloisDef_1418 a) ⊞₂ convexMeasureDef_100 G d = zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 a}) d ⊞₂ G.up (j + 1) (artinGaloisDef_1418 a) := by
  obtain ⟨g, s, i, hA, hi, hga⟩ := combinatorics_graph_exists_of_supp_lem (ComplexAnalyticNs18 := ⊥) bot_le ha matrix_det_le_of_cont_lem
  have hA1 := submodule_zmod_prop_lem hA.1 hi
  rw [hga] at hA1
  have P := fun (s : Finset ℕ) (c : Prop) [Decidable c] => (convex_measure_eq_lem_6024
    (x := fun k => IsConvexMeasureExistsPred2 G (k ∈ s) (artinGaloisDef_1418 (matrix_linear_exists_lem g k))) (lin_indep_zmod_eq_lem_8 g _)
    (fun k _ => artin_galois_mem_lem_414 h hG (matrix_linear_eq_lem_2208 g k)) (Finset.mem_range.2 hi)
    (matrix_linear_eq_lem_1246 h hG (c := i ∈ s) (c' := c) (matrix_linear_eq_lem_2208 g i))).2
  rw [matrix_linear_exists_lem_874 h hG hA1, matrix_linear_eq_lem_810 h hG hA.1, matrix_linear_mem_lem_286, matrix_linear_mem_lem_286, convex_measure_eq_lem_5090 (convexMeasureDef_394 G _), ← hga,
    ← matrix_linear_eq_lem_11336 G (Finset.mem_singleton_self i), ← matrix_linear_eq_lem_232 G (Finset.notMem_empty i), P, P]
  refine convex_measure_eq_lem_5068 fun k _ => ?_
  unfold IsConvexMeasureExistsPred2
  by_cases hk : k = i
  · subst hk; simp [convex_measure_eq_lem_5090]
  · simp [hk]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
