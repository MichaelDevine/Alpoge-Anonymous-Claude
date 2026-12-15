module

public import Proofs.MatrixLinear.MatrixLinearNs370Inj114

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j d : ℕ}

namespace MatrixLinearNs2036
theorem matrix_linear_ne_lem_40 (q l l' : ℕ) : val_iff_lem_8 q (convexMeasureDef_470 l) ≠ val_iff_lem_8 q (convexMeasureDef_400 l') := fun e => by
  have : 2 * l = 2 * l' + 1 := congrArg Prod.snd e
  omega
theorem matrix_linear_eq_lem_1840 {q : ℕ} (l : ℕ) : val_iff_lem_8 q (convexMeasureDef_400 l) ∉ IsZmodLePred12 q convexMeasureDef_470 d := fun h =>
  let ⟨l', _, e⟩ := Finset.mem_image.1 h
  matrix_linear_ne_lem_40 q l' l e
omit [Fact p.Prime] in
theorem matrix_linear_eq_of_supp_lem_32 {σ : convexMeasureDef_312} (hσ : IsConvexMeasureLtPred28 p j d σ) {a : IsSubmoduleIffPred42 p j} (ha : a.support ⊆ Finset.range d) :
    convex_measure_eq_lem_1760 σ (artinGaloisDef_1418 a) = (fun ω => artinGaloisDef_1418 a ω + sum_eq_lem_32 _ convexMeasureDef_400 a ω) ∧ convex_measure_eq_lem_1760 σ (sum_eq_lem_32 _ convexMeasureDef_400 a) = sum_eq_lem_32 _ convexMeasureDef_400 a := by
  have coords := fun l hl => hσ.2 l (Finset.mem_range.1 (ha hl))
  refine ⟨funext fun ω => Eq.trans ?_ Finset.sum_add_distrib, funext fun ω => ?_⟩
  · exact Finset.sum_congr rfl fun l hl => (congrArg (a l * ·) (congrFun (coords l hl).1 ω)).trans (mul_add _ _ _)
  · exact Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (coords l hl).2 ω)
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_13872 {a : ℕ} {t : Finset ℕ} (ha : a ∉ t) : Indep (artinGaloisDef_1418 (convexMeasureDef_40 a : IsSubmoduleIffPred42 p j)) (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) :=
  convex_measure_prop_of_disjoint_lem_2 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (s := {a}) Finsupp.support_single_subset) (convex_measure_eq_lem_6710 _)
    (disjoint_supp_zmod_subset_lem (by simpa using ha))
theorem supp_mem_lem_54 (s : Finset ℕ) : ∃ β : ℕ →₀ ℝ, β.support ⊆ s ∧ ∀ i, β i = if i ∈ s then 1 else 0 :=
  ⟨Finsupp.onFinset s (fun i => if i ∈ s then 1 else 0) fun i => by simp, Finsupp.support_onFinset_subset,
    fun _ => rfl⟩

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j}
omit h hG in
theorem matrix_linear_prop_lem_710 {β : ℕ →₀ ℝ} {u : W.M.F} (hu : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) u)
    (hσ : ∀ σ, IsConvexMeasureLtPred28 p j d σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) : IsConvexMeasureEqPred d g β u :=
  ⟨⟨_, hu, matrix_linear_eq_lem_1840⟩, hu.polynomial_rings_prop_lem_2038, hσ⟩
include h hG
theorem matrix_linear_eq_lem_5458 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) (c : Prop) [Decidable c] :
    IsConvexMeasureEqPred d g (Finsupp.single i 1) (IsConvexMeasureExistsPred2 G c (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (IsConvexMeasureExistsPred2 G c (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single i 1)) := by
  have theta : ∀ ι, ConvexMeasureNs86 W ι g (Finsupp.single i 1) = IsMvpolyPolyIdealEqZeroPred12 W (sum_eq_lem_32 _ ι (matrix_linear_exists_lem g i)) := fun ι => by
    rw [matrix_linear_eq_lem_4270 ι g (s := {i}) fun i' => by simp [Finsupp.single_apply, eq_comm], convex_measure_mem_lem_64]
  have u := matrix_linear_eq_lem_2208 g i
  have u' := matrix_linear_eq_lem_3944 convexMeasureDef_400 g i
  have dep := fun ι => matrix_linear_prop_of_supp_zmod_lem_2 ι (hg.2 i hi)
  refine ⟨matrix_linear_prop_lem_710 ((artin_galois_mem_lem_414 h hG u).2.convex_measure_prop_lem_1182 (dep convexMeasureDef_470)) fun σ hσ => ?_, ?_⟩
  · have ind : Indep (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (sum_eq_lem_32 _ convexMeasureDef_400 (matrix_linear_exists_lem g i)) := convex_measure_prop_of_disjoint_lem_2 (dep convexMeasureDef_470) (dep convexMeasureDef_400)
      (Finset.disjoint_right.2 fun n hn => by
        obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hn
        exact matrix_linear_eq_lem_1840 l')
    rw [theta, convex_measure_eq_lem_3814, (zmod_eq_lem_508 h hG).eqv σ _ u, convex_measure_eq_lem_5350 σ u'.1, (matrix_linear_eq_of_supp_lem_32 hσ (hg.2 i hi)).1,
      (matrix_linear_eq_of_supp_lem_32 hσ (hg.2 i hi)).2]
    exact matrix_linear_eq_lem_412 h hG _ _ (convex_measure_iff_lem_102.2 ⟨u, u', ind⟩)
  · have prod := fun y => convex_measure_eq_lem_6024 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g (Finset.range d))
      (fun i _ => artin_galois_mem_lem_414 (c := i ∈ (∅ : Finset ℕ)) h hG (matrix_linear_eq_lem_2208 g i)) (Finset.mem_range.2 hi) (y := y)
    rw [theta, matrix_linear_eq_lem_810 h hG hg, matrix_linear_mem_lem_286, (prod _ (matrix_linear_eq_lem_1246 h hG u)).1, (prod _ (matrix_linear_prop_lem_840 u (artin_galois_mem_lem_414 h hG u))).1,
      convex_measure_eq_zero_lem_606 h hG u, log_card_sum_lt_lem h hG u]
    simp
theorem matrix_linear_eq_lem_12168 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (c : ℕ → Prop) [DecidablePred c] {s : Finset ℕ} (hs : s ⊆ Finset.range d)
    {β : ℕ →₀ ℝ} (hβ : ∀ i, β i = if i ∈ s then 1 else 0) : IsConvexMeasureEqPred d g β (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (core_arithmetic_prop_lem_1546 s fun i => IsConvexMeasureExistsPred2 G (c i) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  induction s using Finset.induction_on generalizing β with
  | empty =>
    rw [matrix_linear_eq_lem_4270 convexMeasureDef_470 g hβ, convex_measure_eq_zero_lem_830, convex_measure_eq_zero_lem_830]
    refine ⟨matrix_linear_prop_lem_710 (closed_disjoint_abs_exists_lem _).1.zero fun σ _ => ?_, rfl⟩
    rw [matrix_linear_eq_lem_4270 convexMeasureDef_400 g hβ, convex_measure_eq_zero_lem_830, convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_972]
  | insert a s ha ih =>
    obtain ⟨β', supp, hβ'⟩ := supp_mem_lem_54 s
    have hs' := (Finset.subset_insert a s).trans hs
    have matrix_det_le_of_cont_lem := hs (Finset.mem_insert_self a s)
    have e : β = Finsupp.single a 1 + β' := Finsupp.ext fun i => by
      rcases eq_or_ne i a with rfl | hi
      · simp [hβ, hβ', ha]
      · simp [hβ, hβ', hi]
    obtain ⟨p₁, i₁⟩ := matrix_linear_eq_lem_5458 h hG hg (Finset.mem_range.1 matrix_det_le_of_cont_lem) (c a)
    obtain ⟨p₂, i₂⟩ := ih hs' hβ'
    have := core_arithmetic_eq_lem_23272 h hG hg (Finsupp.support_single_subset.trans (by simpa using matrix_det_le_of_cont_lem)) (supp.trans hs') p₁ p₂ i₁ i₂
    rw [(matrix_linear_eq_lem_14068 h hG g _ c).matrix_linear_prop_lem_14 ha, e]
    exact ⟨this.1, this.2.1⟩
theorem matrix_linear_eq_of_submodule_zmod_lem_6 {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {β : ℕ →₀ ℝ}
    (hβ : ∀ i, β i = if i < d then 1 else 0) {d' : ℕ} (hd : d ≤ d') :
    IsConvexMeasureEqPred d' g β (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d') (zmodZmodDef_114 G ComplexAnalyticNs18 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d') (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  obtain ⟨k, s, ha⟩ := combinatorics_graph_exists_of_submodule_zmod_lem (j := j) hB
  have hβ' : ∀ i, β i = if i ∈ Finset.range d then 1 else 0 := by simpa using hβ
  have theta : ∀ ι, ConvexMeasureNs86 W ι g β = ConvexMeasureNs86 W ι k β := fun ι => by
    rw [matrix_linear_eq_lem_4270 ι g hβ', matrix_linear_eq_lem_4270 ι k hβ', ← matrix_linear_eq_lem_8422 ι hg, ← matrix_linear_eq_lem_8422 ι ha.1]
  rw [matrix_linear_exists_lem_874 h hG ha, IsConvexMeasureEqPred, theta, theta]
  exact matrix_linear_eq_lem_12168 h hG (abs_eq_lem_326 ha.1 hd) (· ∈ s) (Finset.range_mono hd) hβ'
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)}
include h hG
theorem matrix_linear_eq_lem_6380 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (β : ℕ →₀ ℝ)
    (hβ : ∀ i, β i = if i < d then 1 else 0) :
    IsConvexMeasureEqPred d g β (zmodZmodDef_114 G ComplexAnalyticNs18 d) ∧ tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (ConvexMeasureNs86 W convexMeasureDef_470 g β) :=
  matrix_linear_eq_of_submodule_zmod_lem_6 h hG hB hg hβ le_rfl
theorem matrix_linear_eq_lem_2746 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d) := by
  obtain ⟨β, supp, hβ⟩ := supp_mem_lem_54 (Finset.range d)
  obtain ⟨p₁, i₁⟩ := matrix_linear_eq_lem_6380 h hG hB (matrix_linear_le_lem_66 d) β (by simpa using hβ)
  obtain ⟨p₂, i₂⟩ := matrix_linear_eq_lem_6380 h hG hB' (matrix_linear_le_lem_66 d) β (by simpa using hβ)
  exact (core_arithmetic_eq_lem_23272 h hG (matrix_linear_le_lem_66 d) supp supp p₁ p₂ i₁ i₂).2.2

theorem matrix_linear_eq_lem_4468 {d₀ : ℕ} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) : ConvexMeasureNs1540 (convexMeasureDef_100 G) (zmodZmodDef_114 G ComplexAnalyticNs18) := by
  refine tensor_liouville_prop_lem_126 (y := zmodZmodDef_114 G ComplexAnalyticNs18 d₀) (y' := convexMeasureDef_100 G d₀) (eventually_atTop.2 ⟨d₀, fun d hd => ?_⟩)
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hd' := hB.trans (supp_iff_lem_18 hd)
    have mem := artin_galois_mem_lem_414 (c := False) h hG (matrix_linear_eq_lem_2208 1 d)
    rw [matrix_linear_eq_lem_232 G not_false] at mem
    have zero : ∀ y : W.M.F, ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) y → tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d))) y = 0 :=
      fun y => convex_measure_eq_zero_lem_192 (matrix_linear_eq_lem_13872 Finset.notMem_range_self) mem.1 mem.2
    have f₁ := (matrix_linear_le_lem_966 h hG hd').2.1
    have f₂ := (matrix_linear_le_lem_966 h hG (bot_le (a := MatrixLinearNs2008 p d))).2.1
    rw [← ih, ← matrix_linear_le_lem_1788 h hG, ← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_5720 h hG hd', matrix_linear_eq_lem_5720 h hG bot_le]
    refine convex_measure_eq_lem_5168 _ _ _ ?_
    rw [zero _ f₁, zero _ f₂, zero _ ((closed_abs_eq_lem_2 _).1.box _ f₁ _ f₂), add_zero]
theorem matrix_linear_eq_lem_4078 (g : MatrixLinearNs806 p j) (i : ℕ) : ConvexMeasureNs1540 (convexMeasureDef_100 G) fun d => convexMeasureDef_164 G g ((Finset.range d).erase i) := by
  refine tensor_liouville_prop_lem_126 (y := 0) (y' := G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ?_
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i] with d hg hi
  rw [matrix_linear_eq_lem_810 h hG hg, matrix_linear_mem_lem_286, (matrix_linear_eq_lem_14068 h hG g _ _).erase (Finset.mem_range.2 hi),
    ← convex_measure_eq_lem_5168 (convexMeasureDef_164 G g ((Finset.range d).erase i)) 0 _ (by simp), convex_measure_eq_lem_2438]
  rfl

end PlacedTensorLiouville.MatrixLinearNs370
