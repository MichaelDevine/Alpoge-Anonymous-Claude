module

public import Proofs.MatrixLinear.CoreArithmeticNs962ZmodEq400
import Proofs.CoreArithmetic.CoreArithmeticNs962ZmodMem34

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {g g' : MatrixLinearNs806 p j} {d : ℕ} {β β' : ℕ →₀ ℝ} {u u' : W.M.F}

theorem core_arithmetic_iff_lem_982 : IsConvexMeasureEqPred d g β u ↔ IsConvexMeasureExistsPred38 p j u ∧
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) (convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) u ∧
    ∀ σ, CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β := by
  simp only [IsConvexMeasureEqPred, core_arithmetic_iff_lem_784]
  exact and_congr_right fun _ => and_congr_left' ((disjoint_eq_lem_36 _).polynomial_rings_iff_lem_330 u)

theorem core_arithmetic_exists_lem_460 {τ : Type} {s : Finset τ} {z : τ → W.M.F} (h : ∀ i ∈ s, IsConvexMeasureExistsPred38 p j (z i)) :
    ∃ I, (∀ i ∈ s, ConvexMeasureConeNs26 I (z i)) ∧ ∀ l, val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_400 l) ∉ I := by
  choose! I on off using h
  exact ⟨s.biUnion I, fun i hi => (on i hi).mono (Finset.subset_biUnion_of_mem I hi),
    fun l hl => let ⟨i, hi, mem⟩ := Finset.mem_biUnion.1 hl; off i hi l mem⟩

omit [Fact p.Prime] in
theorem supp_eventually_lem_6 (g : MatrixLinearNs806 p j) (β : ℕ →₀ ℝ) :
    ∀ᶠ d in atTop, MatrixLinearDigitsNs.ArtinGaloisNs846 g d ∧ β.support ⊆ Finset.range d :=
  (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and ((eventually_gt_atTop (β.support.sup id)).mono fun _ h _ hl =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hl).trans_lt h))

theorem core_arithmetic_prop_of_supp_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) (hg' : MatrixLinearDigitsNs.ArtinGaloisNs846 g' d) (hu : IsConvexMeasureEqPred d g β u) :
    IsConvexMeasureEqPred d (g' * g) β (rho _ convexMeasureDef_470 g' • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := core_arithmetic_iff_lem_982.1 hu
  have core_arithmetic_eq_lem_22754 := matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 (polynomial_rings_le_lem_14 p j) hg'
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I ∪ IsZmodLePred12 _ convexMeasureDef_470 d, (on.mono Finset.subset_union_left).renaming
    (core_arithmetic_eq_lem_22754.mono Finset.subset_union_right), fun l hl => (Finset.mem_union.1 hl).elim (off l) (core_arithmetic_eq_lem_4026 d l)⟩, ?_,
    fun σ hσ => ?_⟩
  · rwa [CoreArithmeticNs3666.ConvexMeasureNs1122, ← convex_measure_eq_lem_3466 (rho _ convexMeasureDef_470 g'), ← convex_measure_eq_lem_3466 (rho _ convexMeasureDef_470 g') u, (core_arithmetic_eq_lem_17492 core_arithmetic_eq_lem_22754).1, (core_arithmetic_eq_lem_17492 core_arithmetic_eq_lem_22754).2] at par
  · have both : rho _ convexMeasureDef_470 g' • u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 (g' * g) β =
        (rho _ convexMeasureDef_470 g' * rho _ convexMeasureDef_400 g') • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) := by
      have supp : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_400 d) (ConvexMeasureNs86 W convexMeasureDef_400 (g' * g) β) := supp_subset_lem_52 (W := W) g' ▸
        (core_arithmetic_prop_of_supp_lem_2 hg hβ).renaming (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_400 (polynomial_rings_le_lem_14 p j) hg')
      rw [convex_measure_eq_lem_3814, mul_smul, mul_smul, core_arithmetic_eq_lem_10082 on off, supp_subset_lem_52, supp _ _ core_arithmetic_eq_lem_22754 (disjoint_mem_lem_2 d d).symm]
    rw [both, ← mul_smul, hσ.matrix_linear_mem_lem_14 (polynomial_rings_le_lem_14 p j) hg', mul_smul, fix σ hσ]

variable [W.IsDense]
theorem core_arithmetic_mem_lem_1084 (h : IsConvexMeasureExistsPred38 p j u) (g : MatrixLinearNs806 p j) : u ∈ ArtinGaloisNs1492 W convexMeasureDef_400 g :=
  let ⟨_, on, off⟩ := h
  core_arithmetic_mem_lem_72 on off g
theorem core_arithmetic_prop_of_disjoint_lem_2 {I J : Finset CombinatoricsGraphNs16} (h : ConvexMeasureConeNs26 I u) (hd : Disjoint J I) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 J)) (convexMeasureDef_424 W J) u :=
  ((disjoint_eq_lem_36 J).polynomial_rings_iff_lem_330 u).1 fun t => convex_measure_eq_lem_4306 (h.IsTensorLiouvilleLtPred hd t)
theorem matrix_linear_prop_lem_710 (h : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) u)
    (fix : ∀ σ, CombinatoricsGraphNs130 (p ^ (j + 1)) (Finset.range d) σ → σ • (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) :
    IsConvexMeasureEqPred d g β u :=
  core_arithmetic_iff_lem_982.2 ⟨⟨_, h, core_arithmetic_eq_lem_4026 d⟩, ((disjoint_eq_lem_36 _).polynomial_rings_iff_lem_330 u).1 h.polynomial_rings_prop_lem_2038, fix⟩

theorem core_arithmetic_le_of_supp_lem {x : ConvexMeasureNs1340 W (j + 1)} {m : ℝ} (hx : MatrixLinearNs2216 x m) (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d)
    (hu : IsConvexMeasureEqPred d g β u) : tensorLiouvilleDef_126 (V convexMeasureDef_470 x 1 (Finset.range d)) u ≤ (β.sum fun _ b => b) * m := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := core_arithmetic_iff_lem_982.1 hu
  obtain ⟨σ, hσ⟩ := core_arithmetic_exists_lem_902 (polynomial_rings_le_lem_14 p j) (Finset.range d)
  have level := core_arithmetic_eq_lem_15524 (W := W) convexMeasureDef_400 g β
  have abs_le_lem_984 := core_arithmetic_mem_lem_72 on off g
  have h_step_hyp_49036 : ConvexMeasureConeNs26 (IsZmodLePred12 _ convexMeasureDef_470 d) (V convexMeasureDef_470 x 1 (Finset.range d)) := matrix_linear_eq_lem_8062 hx hg ▸ matrix_linear_eq_lem_11914 hx.convex_measure_eq_lem_1910.eqv hg
  have h_step_hyp_62914 : ConvexMeasureConeNs26 (IsZmodLePred12 _ convexMeasureDef_400 d) (V convexMeasureDef_400 x g (Finset.range d)) := matrix_linear_eq_lem_11914 hx.convex_measure_eq_lem_1910.eqv hg
  have h_eq_hyp_8398 := core_arithmetic_prop_of_supp_lem_2 (W := W) (ι := convexMeasureDef_400) hg hβ
  have h₁ : tensorLiouvilleDef_126 (V convexMeasureDef_470 x 1 (Finset.range d)) u = tensorLiouvilleDef_126 (σ • V convexMeasureDef_470 x 1 (Finset.range d)) (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) := by
    rw [← fix σ hσ, convex_measure_eq_lem_3466, level.convex_measure_le_lem_3684 abs_le_lem_984 (core_arithmetic_mem_lem_72 h_step_hyp_49036 (core_arithmetic_eq_lem_4026 d) g),
      convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_mem_lem_2 d d) (matrix_linear_eq_lem_6704 hx.convex_measure_eq_lem_1910) h_step_hyp_49036 h_eq_hyp_8398, add_zero]
  have h₂ := convex_measure_le_lem_3684 (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) (σ • V convexMeasureDef_470 x 1 (Finset.range d)) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)))
  rw [matrix_linear_eq_lem_10944 hx hσ, matrix_linear_eq_lem_8062 (ι := convexMeasureDef_400) hx hg, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (disjoint_eq_lem_36 _) (core_arithmetic_prop_of_disjoint_lem_2 h_step_hyp_62914 (disjoint_mem_lem_2 d d))
    (par.box (disjoint_eq_lem_36 _) (core_arithmetic_prop_of_disjoint_lem_2 h_eq_hyp_8398 (disjoint_mem_lem_2 d d)))] at h₂
  have h₃ : tensorLiouvilleDef_126 (V convexMeasureDef_400 x g (Finset.range d)) (u ⊞₂ ConvexMeasureNs86 W convexMeasureDef_400 g β) = (β.sum fun _ b => b) * m := by
    rw [level.convex_measure_le_lem_3684 abs_le_lem_984 (matrix_linear_mem_lem_2768 hx.convex_measure_eq_lem_1910.eqv), convex_measure_eq_zero_of_disjoint_lem_2 (disjoint_eq_lem_44 off d).symm (matrix_linear_eq_lem_6704 hx.convex_measure_eq_lem_1910) h_step_hyp_62914 on, zero_add,
      matrix_linear_eq_of_supp_lem_4 hx hβ]
  rw [h₁, ← h₃, convex_measure_eq_lem_500, convex_measure_eq_lem_500 (V convexMeasureDef_400 x g _)]
  linarith

theorem core_arithmetic_eq_lem_23272 (hu : IsConvexMeasureEqPred d g β u) (hu' : IsConvexMeasureEqPred d g β' u') : IsConvexMeasureEqPred d g (β + β') (u ⊞₂ u') := by
  obtain ⟨off, par, fix⟩ := core_arithmetic_iff_lem_982.1 hu
  obtain ⟨h_ne_zero_hyp_1162, par', fix'⟩ := core_arithmetic_iff_lem_982.1 hu'
  refine core_arithmetic_iff_lem_982.2 ⟨?_, par.box (disjoint_eq_lem_36 _) par', fun σ hσ => ?_⟩
  · obtain ⟨I, on, hI⟩ := off
    obtain ⟨I', val_fld_6358, hI'⟩ := h_ne_zero_hyp_1162
    exact ⟨I ∪ I', (closed_disjoint_abs_exists_lem _).1.box _ (on.mono Finset.subset_union_left) _ (val_fld_6358.mono Finset.subset_union_right),
      fun l hl => (Finset.mem_union.1 hl).elim (hI l) (hI' l)⟩
  · rw [core_arithmetic_eq_lem_3904, ← (core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β).convex_measure_eq_lem_5384 core_arithmetic_eq_lem_9846 (core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β') (core_arithmetic_mem_lem_1084 off g)
      (core_arithmetic_mem_lem_1084 h_ne_zero_hyp_1162 g), convex_measure_eq_lem_3814, fix σ hσ, fix' σ hσ]

theorem core_arithmetic_eq_lem_10726 (hu : IsConvexMeasureEqPred d g β u) (c : ℝ≥0) : IsConvexMeasureEqPred d g ((c : ℝ) • β) (c • u) := by
  obtain ⟨⟨I, on, off⟩, par, fix⟩ := core_arithmetic_iff_lem_982.1 hu
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, (closed_disjoint_abs_exists_lem I).1.smul c u on, off⟩, par.smul c, fun σ hσ => ?_⟩
  rw [core_arithmetic_eq_lem_10344, ← convex_measure_eq_lem_5054, smul_comm, fix σ hσ]

theorem core_arithmetic_prop_lem_1966 {z : ℕ → W.M.F} {N : ℕ} (off : ∀ i, IsConvexMeasureExistsPred38 p j (z i)) (hz : ∀ i ≤ N, IsConvexMeasureEqPred d g β (z i)) :
    IsConvexMeasureEqPred d g β (IsPolynomialRingsExistsPred102 z N) := by
  have mem := fun (z : ℕ → W.M.F) {𝒦} (h : ConvexMeasureConeNs22 𝒦 ∧ IsClosed 𝒦) => (convex_measure_le_of_sum_lem_12 z N).2.2.2 𝒦 (h.1.convex_measure_eq_of_closed_lem h.2)
  obtain ⟨I, on, hI⟩ := core_arithmetic_exists_lem_460 (s := Finset.Iic N) fun i _ => off i
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, mem z (closed_disjoint_abs_exists_lem I) fun i hi => on i (Finset.mem_Iic.2 hi), hI⟩,
    (convex_measure_le_of_sum_lem_12 z N).2.2.2 _ (abs_eq_zero_lem_22 (disjoint_eq_lem_36 _)) fun i hi => (core_arithmetic_iff_lem_982.1 (hz i hi)).2.1, fun σ hσ => ?_⟩
  rw [(core_arithmetic_eq_lem_15524 convexMeasureDef_400 g β).combinatorics_graph_eq_lem_2886 fun i => core_arithmetic_mem_lem_1084 (off i) g]
  exact mem _ (closed_abs_mem_lem_4 {σ}) (fun i hi _ e => e ▸ (core_arithmetic_iff_lem_982.1 (hz i hi)).2.2 σ hσ) σ rfl

theorem sum_mem_lem_826 {τ : Type} (ι : ℕ ↪ ℕ) (g : MatrixLinearNs806 p j) (C : Finset τ) (β : τ → ℕ →₀ ℝ) :
    CombinatoricsGraphNs372 (ArtinGaloisNs1492 W ι g) (ConvexMeasureNs86 W ι g (∑ v ∈ C, β v))
      fun z => ∑ v ∈ C, (β v).sum fun l b => b * tensorLiouvilleDef_126 z ((convexMeasureDef_594 ι g l).top W) :=
  (core_arithmetic_eq_lem_15524 ι g _).congr fun _ _ =>
    (Finsupp.sum_finsetSum_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).symm

theorem sum_mem_of_zmod_lem_10 {C : Finset (OnePoint (ZMod p))} {β : OnePoint (ZMod p) → ℕ →₀ ℝ} {z : OnePoint (ZMod p) → W.M.F}
    (hz : ∀ v ∈ C, IsConvexMeasureEqPred d g (β v) (z v)) (s) : IsConvexMeasureEqPred d g (∑ v ∈ C, β v) (zmodDef_6 p C z s) := by
  obtain ⟨I, on, hI⟩ := core_arithmetic_exists_lem_460 fun v core_arithmetic_eq_lem_15176 => (hz v core_arithmetic_eq_lem_15176).1
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, fun a I' ha hd => ?_, hI⟩,
    (core_arithmetic_mem_lem_646 (disjoint_eq_lem_36 _) fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.1).1, fun σ hσ => ?_⟩
  · rw [abs_mem_of_zmod_lem_2]
    exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => on v core_arithmetic_eq_lem_15176 a I' ha hd
  · rw [← core_arithmetic_eq_of_sum_zmod_lem core_arithmetic_eq_lem_9846 (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_mem_lem_72 (on v core_arithmetic_eq_lem_15176) hI g) (fun v => core_arithmetic_eq_lem_15524 convexMeasureDef_400 g (β v))
      (sum_mem_lem_826 convexMeasureDef_400 g C β), abs_mem_of_zmod_lem_2]
    exact convex_measure_eq_lem_7684 fun v core_arithmetic_eq_lem_15176 => (core_arithmetic_iff_lem_982.1 (hz v core_arithmetic_eq_lem_15176)).2.2 σ hσ

theorem core_arithmetic_eq_lem_19548 (h : MatrixLinearNs1824 p j u) : IsConvexMeasureEqPred d g 0 u := by
  obtain ⟨I, on, off⟩ := h
  refine core_arithmetic_iff_lem_982.2 ⟨⟨I, on, fun l => off _⟩, core_arithmetic_prop_of_disjoint_lem_2 on (disjoint_eq_lem_44 (fun l => off _) d).symm, fun σ hσ => ?_⟩
  rw [core_arithmetic_eq_zero_lem_246, convex_measure_eq_lem_2852]
  refine on σ _ hσ.1 (Finset.disjoint_right.2 fun n hn => ?_)
  obtain ⟨l, -, rfl | rfl⟩ := core_arithmetic_iff_lem_1056.1 hn <;> exact off _

theorem matrix_linear_eq_lem_5458 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) : IsConvexMeasureEqPred d g (Finsupp.single i ϱ) (x (matrixLinearDef_1116 convexMeasureDef_470 g i)) := by
  have h_eq_hyp_6264 := matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 (hg.2 i hi)
  have deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (matrixLinearDef_1116 convexMeasureDef_470 g i) (matrixLinearDef_1116 convexMeasureDef_400 g i)) := convex_measure_iff_lem_102.2 ⟨core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i, core_arithmetic_eq_lem_2434 convexMeasureDef_400 g i,
    convex_measure_prop_of_disjoint_lem_2 h_eq_hyp_6264 (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_400 (hg.2 i hi)) (disjoint_mem_lem_2 d d)⟩
  refine matrix_linear_prop_lem_710 ((hx.polynomial_rings_exists_lem (core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i)).convex_measure_prop_lem_1182 h_eq_hyp_6264) fun σ hσ => ?_
  rw [sum_mem_lem_1868, convex_measure_eq_lem_3814, hx _ _ (core_arithmetic_eq_lem_2434 convexMeasureDef_470 g i), smul_comm, convex_measure_eq_lem_5350 _ (core_arithmetic_eq_lem_2434 convexMeasureDef_400 g i).1,
    hσ.core_arithmetic_eq_of_supp_zmod_lem (hg.2 i hi), hσ.zmod_le_of_supp_lem (hg.2 i hi)]
  exact hle _ _ deriv_norm_eventually_lem

theorem core_arithmetic_eq_of_supp_lem (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) (hβ : β.support ⊆ Finset.range d) : IsConvexMeasureEqPred d g β (ConvexMeasureNs86 W convexMeasureDef_470 g β) := by
  have add : ∀ a b, IsConvexMeasureEqPred d g a (ConvexMeasureNs86 W convexMeasureDef_470 g a) → IsConvexMeasureEqPred d g b (ConvexMeasureNs86 W convexMeasureDef_470 g b) →
      IsConvexMeasureEqPred d g (a + b) (ConvexMeasureNs86 W convexMeasureDef_470 g (a + b)) := fun a b ha hb => core_arithmetic_eq_lem_3904 (W := W) ▸ core_arithmetic_eq_lem_23272 ha hb
  have zero : IsConvexMeasureEqPred d g 0 (ConvexMeasureNs86 W convexMeasureDef_470 g 0) :=
    core_arithmetic_eq_lem_19548 ⟨∅, fun a _ _ _ => by rw [core_arithmetic_eq_zero_lem_246, convex_measure_eq_zero_lem_972], fun _ => Finset.notMem_empty _⟩
  have pos : ∀ l < d, ∀ c : ℝ≥0, IsConvexMeasureEqPred d g (Finsupp.single l c) (ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single l c)) := fun l hl c => by
    rw [sum_mem_lem_1868]
    exact matrix_linear_eq_lem_5458 hg hl (x := fun E => c • IsMvpolyPolyIdealEqZeroPred12 W E) (fun a E hE => by rw [smul_comm, convex_measure_eq_lem_5350 a hE.1]) (convex_measure_eq_lem_2336.smul c)
  have neg : IsConvexMeasureEqPred d g (∑ l ∈ Finset.range d, Finsupp.single l (-1))
      (ConvexMeasureNs86 W convexMeasureDef_470 g (∑ l ∈ Finset.range d, Finsupp.single l (-1))) := by
    rw [(sum_mem_lem_1650 hg).2]
    refine matrix_linear_prop_lem_710 (by simpa [WittSubspaceNs122.ArtinGaloisNs2186, WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6] using (WittSubspaceNs122.core_arithmetic_le_lem_6 _).matrix_linear_eq_lem_3086.2) fun σ hσ => ?_
    rw [(sum_mem_lem_1650 hg).2, ← convex_measure_eq_of_disjoint_lem_66 (disjoint_mem_lem_2 d d)]
    exact (core_arithmetic_eq_lem_17492 hσ.1).2
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ∀ l, 0 ≤ β l + c := by
    obtain ⟨c, hc⟩ := β.finite_range.bddBelow
    exact ⟨(-c).toNNReal, fun l => by linarith [hc ⟨l, rfl⟩, Real.le_coe_toNNReal (-c)]⟩
  have split : β = ∑ l ∈ Finset.range d, Finsupp.single l (β l + c) +
      (c : ℝ) • ∑ l ∈ Finset.range d, Finsupp.single l (-1) := by
    ext l
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
      Finset.sum_ite_eq']
    split_ifs with hl
    · simp
    · simpa using Finsupp.notMem_support_iff.1 fun h => hl (hβ h)
  rw [split]
  exact add _ _ (Finset.sum_induction _ (fun a => IsConvexMeasureEqPred d g a (ConvexMeasureNs86 W convexMeasureDef_470 g a)) add zero
    fun l hl => pos l (Finset.mem_range.1 hl) ⟨_, hc l⟩) (core_arithmetic_eq_lem_10344 (W := W) c ▸ core_arithmetic_eq_lem_10726 neg c)

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs962
