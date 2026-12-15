module

public import Proofs.MatrixLinear.WittSubspaceNs122Inj114

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs1540 tensor_liouville_prop_lem_126 closed_disjoint_abs_exists_lem matrix_linear_prop_of_supp_zmod_lem_2 convex_measure_eq_lem_5168)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (convex_measure_eq_zero_lem_830 convex_measure_mem_lem_64)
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
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j d : ℕ}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
theorem matrix_linear_ne_lem_40 (q l l' : ℕ) : val_iff_lem_8 q (convexMeasureDef_470 l) ≠ val_iff_lem_8 q (convexMeasureDef_400 l') := by
  intro e
  have h : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem matrix_linear_eq_lem_1840 {q : ℕ} (l : ℕ) : val_iff_lem_8 q (convexMeasureDef_400 l) ∉ IsZmodLePred12 q convexMeasureDef_470 d := by
  intro hm
  obtain ⟨m, -, e⟩ := Finset.mem_image.1 hm
  exact matrix_linear_ne_lem_40 q m l e
omit [Fact p.Prime] in
theorem matrix_linear_eq_of_supp_lem_32 {σ : convexMeasureDef_312} (hσ : IsConvexMeasureLtPred28 p j d σ) {a : IsSubmoduleIffPred42 p j} (ha : a.support ⊆ Finset.range d) :
    convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 a) = (fun ω => artinGaloisDef_1418 a ω + sum_eq_lem_32 _ convexMeasureDef_400 a ω) ∧ convex_measure_eq_lem_1760 σ (sum_eq_lem_32 _ convexMeasureDef_400 a) = sum_eq_lem_32 _ convexMeasureDef_400 a := by
  refine ⟨funext fun ω => ?_, funext fun ω => ?_⟩ <;>
    simp only [convex_measure_eq_lem_1760, sum_eq_lem_32, Function.comp_apply, ← Finsupp.sum_add, ← mul_add] <;>
    refine Finsupp.sum_congr fun l hl => congrArg (a l * ·) ?_
  exacts [congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).1 ω,
    congrFun (hσ.2 l (Finset.mem_range.1 (ha hl))).2 ω]
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_13872 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) :
    Indep (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) := by
  exact convex_measure_prop_of_disjoint_lem_2 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 Finsupp.support_single_subset) (convex_measure_eq_lem_6710 _)
    (disjoint_supp_zmod_subset_lem (Finset.disjoint_singleton_left.2 ha))
theorem supp_mem_lem_54 (s : Finset ℕ) :
    ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 := by
  exact ⟨Finsupp.indicator s fun _ _ => 1, Finsupp.support_indicator_subset _ _, fun i => by
    simp [Finsupp.indicator_apply]⟩
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {g : MatrixLinearNs806 p j}
omit h hG in
theorem matrix_linear_prop_lem_710 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) u)
    (hσ : ∀ σ, IsConvexMeasureLtPred28 p j d σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) :
    IsConvexMeasureEqPred d g β u := by
  exact ⟨⟨_, hu, fun l => matrix_linear_eq_lem_1840 l⟩, hu.polynomial_rings_prop_lem_2038, hσ⟩
include h hG
theorem matrix_linear_eq_lem_5458 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsConvexMeasureEqPred d g (Finsupp.single i 1) (IsConvexMeasureExistsPred2 G c (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (IsConvexMeasureExistsPred2 G c (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single i 1)) := by
  have sup := hg.2 i hi
  have hL := matrix_linear_eq_lem_3944 convexMeasureDef_470 g i
  have mvpolyPolyDef_720 (ι : ℕ ↪ ℕ) : ConvexMeasureNs86 W ι g (.single i 1) = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g i)) := by
    rw [matrix_linear_eq_lem_4270 ι g (s := {i}) fun k => by simp [Finsupp.single_apply, eq_comm],
      MatrixLinearNs2036.convex_measure_mem_lem_64]
  have e (y) (hy : ConvexMeasureFlatNs (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (IsConvexMeasureExistsPred2 G (i ∈ (∅ : Finset ℕ)) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) y) :
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) y = tensorLiouvilleDef_126 (IsConvexMeasureExistsPred2 G (i ∈ (∅ : Finset ℕ)) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) y := by
    rw [matrix_linear_eq_lem_810 h hG hg, matrix_linear_mem_lem_286]
    exact (convex_measure_eq_lem_6024 (Z := fun l => artinGaloisDef_1418 (matrix_linear_exists_lem g l)) (lin_indep_zmod_eq_lem_8 g _)
      (fun l _ => artin_galois_mem_lem_414 (c := l ∈ (∅ : Finset ℕ)) h hG (matrix_linear_eq_lem_3944 convexMeasureDef_470 g l))
      (Finset.mem_range.2 hi) hy).1
  refine ⟨matrix_linear_prop_lem_710 ((artin_galois_mem_lem_414 h hG hL).2.convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 sup)) fun σ hσ => ?_, ?_⟩
  · have := matrix_linear_eq_of_supp_lem_32 hσ sup
    rw [mvpolyPolyDef_720, convex_measure_eq_lem_3814, (zmod_eq_lem_508 (c := c) h hG).eqv σ _ hL, convex_measure_eq_lem_5350 σ (matrix_linear_eq_lem_3944 convexMeasureDef_400 g i).1, this.1,
      this.2]
    exact matrix_linear_eq_lem_412 h hG _ _ (convex_measure_iff_lem_102.2 ⟨hL, matrix_linear_eq_lem_3944 convexMeasureDef_400 g i, convex_measure_prop_of_disjoint_lem_2
      (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 sup) (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_400 sup) (Finset.disjoint_right.2 fun _ hn =>
        let ⟨l, _, e⟩ := Finset.mem_image.1 hn; e ▸ matrix_linear_eq_lem_1840 l)⟩)
  · rw [mvpolyPolyDef_720, e _ (matrix_linear_eq_lem_1246 h hG hL), e _ (matrix_linear_prop_lem_840 hL (artin_galois_mem_lem_414 h hG hL))]
    simp [convex_measure_eq_zero_lem_606 h hG hL, log_card_sum_lt_lem h hG hL]
theorem matrix_linear_eq_lem_12168 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ}
    (hs : s ⊆ Finset.range d) {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) :
    IsConvexMeasureEqPred d g β (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  obtain rfl : β = ∑ i ∈ s, .single i 1 := by
    ext
    simp [hβ, Finsupp.single_apply]
  clear hβ
  induction s using Finset.induction_on with
  | empty =>
    have t0 (ι) : ConvexMeasureNs86 W ι g 0 = 0 := MatrixLinearNs2036.convex_measure_eq_zero_lem_830 _
    rw [Finset.sum_empty, MatrixLinearNs2036.convex_measure_eq_zero_lem_830, t0]
    exact ⟨matrix_linear_prop_lem_710 (closed_disjoint_abs_exists_lem _).1.zero fun σ _ => by rw [t0, convex_measure_eq_lem_2438, convex_measure_eq_zero_lem_972], rfl⟩
  | @insert a s ha ih =>
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.1 hs
    obtain ⟨p₀, e₀⟩ := matrix_linear_eq_lem_5458 h hG hg (Finset.mem_range.1 h₁) (c a)
    obtain ⟨p₁, e₁⟩ := ih h₂
    rw [Finset.sum_insert ha, (matrix_linear_eq_lem_14068 h hG g _ c).matrix_linear_prop_lem_14 ha]
    exact (core_arithmetic_eq_lem_23272 h hG hg (by simpa using h₁) (Finsupp.support_finsetSum.trans
      (Finset.biUnion_subset.2 fun i hi => by simpa using h₂ hi)) p₀ p₁ e₀ e₁).imp_right And.left
theorem matrix_linear_eq_of_submodule_zmod_lem_6 {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    IsConvexMeasureEqPred d' g β (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d') (zmodZmodDef_114 G ComplexAnalyticNs18 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d') (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  obtain ⟨g', s, ha⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := fun i => by simpa using hβ i
  have mvpolyPolyDef_720 (ι) : ConvexMeasureNs86 W ι g' β = ConvexMeasureNs86 W ι g β := by
    rw [matrix_linear_eq_lem_4270 ι g' hβ', matrix_linear_eq_lem_4270 ι g hβ', ← matrix_linear_eq_lem_8422 ι ha.1, ← matrix_linear_eq_lem_8422 ι hg]
  obtain ⟨hp, e⟩ := matrix_linear_eq_lem_12168 h hG (abs_eq_lem_326 ha.1 hd) (· ∈ s) (Finset.range_subset_range.2 hd) hβ'
  rw [matrix_linear_exists_lem_874 h hG ha, matrix_linear_mem_lem_286]
  refine ⟨?_, e.trans (by rw [mvpolyPolyDef_720])⟩
  unfold IsConvexMeasureEqPred at hp ⊢
  rwa [← mvpolyPolyDef_720]
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}
include h hG
theorem matrix_linear_eq_lem_6380 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    IsConvexMeasureEqPred d g β (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  exact matrix_linear_eq_of_submodule_zmod_lem_6 h hG hB hg hβ le_rfl
theorem matrix_linear_eq_lem_2746 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d) := by
  obtain ⟨β, hs, hβ⟩ := supp_mem_lem_54 (Finset.range d)
  have u (B) (hB : B ≤ MatrixLinearNs2008 p d) := matrix_linear_eq_lem_6380 h hG hB (matrix_linear_le_lem_66 d) β fun i => by simpa using hβ i
  exact (core_arithmetic_eq_lem_23272 h hG (matrix_linear_le_lem_66 d) hs hs (u _ hB).1 (u _ hB').1 (u _ hB).2 (u _ hB').2).2.2
theorem matrix_linear_eq_lem_4468 {d₀ : ℕ} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : ConvexMeasureNs1540 (convexMeasureDef_100 G) (zmodZmodDef_114 G ComplexAnalyticNs18) := by
  refine tensor_liouville_prop_lem_126 (y := zmodZmodDef_114 G ComplexAnalyticNs18 d₀) (y' := convexMeasureDef_100 G d₀) ((eventually_ge_atTop d₀).mono fun d hd => ?_)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have h_step_hyp_16512 := hB.trans (supp_iff_lem_18 hd)
    have hw := artin_galois_mem_lem_414 (c := False) (L := artinGaloisDef_1418 (convexMeasureDef_40 d)) h hG (submodule_zmod_eq_lem_20 (by simp [zmod_eq_lem_800]))
    rw [matrix_linear_eq_lem_232 G not_false] at hw
    have matrixLinearDef_580 := (matrix_linear_le_lem_966 h hG h_step_hyp_16512).2.1
    have h_eq_hyp_2014 := (matrix_linear_le_lem_966 h hG (bot_le (a := MatrixLinearNs2008 p d))).2.1
    rw [matrix_linear_eq_lem_5720 h hG h_step_hyp_16512, ← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_5720 h hG bot_le, convex_measure_eq_lem_5168 _ _ _ (by
      rw [convex_measure_eq_zero_lem_192 (matrix_linear_eq_lem_13872 (by simp)) hw.1 hw.2 matrixLinearDef_580, convex_measure_eq_zero_lem_192 (matrix_linear_eq_lem_13872 (by simp)) hw.1 hw.2 h_eq_hyp_2014,
        convex_measure_eq_zero_lem_192 (matrix_linear_eq_lem_13872 (by simp)) hw.1 hw.2 ((closed_abs_eq_lem_2 _).1.box _ matrixLinearDef_580 _ h_eq_hyp_2014), add_zero]),
      matrix_linear_le_lem_1788 h hG, ih]
theorem matrix_linear_eq_lem_4078 (g : MatrixLinearNs806 p j) (i : ℕ) : ConvexMeasureNs1540 (convexMeasureDef_100 G) fun d => convexMeasureDef_164 G g ((Finset.range d).erase i) := by
  apply tensor_liouville_prop_lem_126
  filter_upwards [matrix_linear_eventually_lem_128 h hG g, eventually_gt_atTop i] with d hd hi
  have fl : ConvexMeasureFlatNs2 (Finset.range d) fun l => G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) :=
    matrix_linear_eq_lem_14068 h hG g _ fun _ => False
  rw [hd.2, convexMeasureDef_164, convexMeasureDef_164, fl.erase (Finset.mem_range.2 hi)]
  simpa using convex_measure_eq_lem_5168 _ 0 _ (by simp)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
