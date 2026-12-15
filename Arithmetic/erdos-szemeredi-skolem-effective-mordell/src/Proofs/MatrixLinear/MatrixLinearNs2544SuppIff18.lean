module

public import Proofs.ConvexMeasure.MatrixLinearNs370SuppNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
open CoreArithmeticNs3666 CoreArithmeticNs176 Module
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

theorem supp_iff_lem_18 {d d' : ℕ} (h : d ≤ d') : MatrixLinearNs2008 p d ≤ MatrixLinearNs2008 p d' :=
  Finsupp.supported_mono (Finset.coe_subset.2 (Finset.range_mono h))
theorem supp_iff_lem_10 {d : ℕ} {v : ArtinGaloisStruct14 p} : v ∈ MatrixLinearNs2008 p d ↔ v.support ⊆ Finset.range d :=
  (Finsupp.mem_supported _ _).trans Finset.coe_subset
theorem supp_eventually_lem_2 {i d : ℕ} (h : i < d) : e p i ∈ MatrixLinearNs2008 p d :=
  Finsupp.single_mem_supported _ _ (by simpa using h)
theorem supp_eventually_lem_14 (v : ArtinGaloisStruct14 p) : ∀ᶠ d in atTop, v ∈ MatrixLinearNs2008 p d :=
  (eventually_gt_atTop (v.support.sup id)).mono fun _ hd => supp_iff_lem_10.2 fun _ hi =>
    Finset.mem_range.2 ((Finset.le_sup (f := id) hi).trans_lt hd)
instance h_step_hyp_41390 (d : ℕ) : Module.Finite (ZMod p) (MatrixLinearNs2008 p d) := by
  rw [MatrixLinearNs2008, Finsupp.supported_eq_span_single]
  exact .span_of_finite _ ((Finset.finite_toSet _).image _)
theorem matrix_linear_eq_of_submodule_zmod_lem_14 {d : ℕ} {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) {φ : PolynomialRingsNs232 p} {v : ArtinGaloisStruct14 p}
    (core_arithmetic_eq_lem_15176 : v ∈ ComplexAnalyticNs18) (hφ : φ v ≠ 0) : ComplexAnalyticNs18 ⊔ LinearMap.ker φ ⊓ MatrixLinearNs2008 p d = MatrixLinearNs2008 p d := by
  refine le_antisymm (sup_le hB inf_le_right) fun w hw => ?_
  have hc : (φ w / φ v) • v ∈ ComplexAnalyticNs18 := ComplexAnalyticNs18.smul_mem _ core_arithmetic_eq_lem_15176
  refine Submodule.mem_sup.2 ⟨_, hc, w - (φ w / φ v) • v, ⟨?_, sub_mem hw (hB hc)⟩, add_sub_cancel _ _⟩
  simp [hφ]
def finrankSubmoduleLogDef (ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : ℝ :=
  (finrank (ZMod p) ComplexAnalyticNs18 + finrank (ZMod p) h_submodule_hyp_56 - 2 * finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p))) *
    Real.log p

abbrev MatrixLinearNs1404 (j d : ℕ) (u : W.M.F) : Prop := ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) u
theorem MatrixLinearNs1404.mono {d d' : ℕ} {u : W.M.F} (h : MatrixLinearNs1404 j d u) (hd : d ≤ d') : MatrixLinearNs1404 j d' u :=
  ConvexMeasureConeNs2.mono h fun _ _ e => funext fun n => congrFun e ⟨n.1, Finset.image_subset_image (Finset.range_mono hd) n.2⟩
theorem MatrixLinearNs1404.box {d : ℕ} {u u' : W.M.F} (h : MatrixLinearNs1404 j d u) (h' : MatrixLinearNs1404 j d u') : MatrixLinearNs1404 j d (u ⊞₂ u') :=
  (closed_abs_eq_lem_2 _).1.box _ h _ h'
omit [Fact p.Prime] in
theorem matrix_linear_eq_lem_13872 (d : ℕ) : Indep (artinGaloisDef_1418 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p j)) (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  refine convex_measure_prop_of_disjoint_lem_2 (I := {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 d)}) (I' := IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) ?_ ?_ ?_
  · intro ω ω' e
    simp only [artinGaloisDef_1418, convexMeasureDef_40, matrix_linear_eq_lem_716, artinGaloisDef_50]
    rw [e _ (by simp)]
  · exact fun ω ω' e => funext fun n => e n n.2
  · refine Finset.disjoint_singleton_left.2 fun hd => ?_
    obtain ⟨i, hi, e⟩ := Finset.mem_image.1 hd
    exact (Finset.mem_range.1 hi).ne (convexMeasureDef_470.injective (congrArg Prod.snd e))
theorem matrix_linear_ne_zero_lem_162 (d : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p j) ≠ 0 := fun e =>
  (prime_zmod_iff_lem_2 (p := p) (n := j) 1).1 isUnit_one (by simpa [zmodZmodDef_66] using DFunLike.congr_fun e d)

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
  {ComplexAnalyticNs18 h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {d₀ d : ℕ}
include h hG
theorem matrix_linear_eq_lem_5464 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) : MatrixLinearNs1404 j d (zmodZmodDef_114 G ComplexAnalyticNs18 d) := (matrix_linear_le_lem_966 h hG hB).2.1
private theorem matrix_linear_eq_lem_382 (d : ℕ) : ConvexMeasureConeNs14 (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d))) ∧ ConvexMeasureConeNs2 (artinGaloisDef_1418 (convexMeasureDef_40 d : IsSubmoduleIffPred42 p j)) (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d))) :=
  have convex_measure_eq_lem_1910 := (hG.zmod_lt_lem_36 h j.le_succ).1
  ⟨convex_measure_eq_lem_1910.coreArithmeticDef_824 _ (submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 d)), convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 d))⟩

theorem matrix_linear_eq_lem_6446 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) {u : W.M.F} (hu : MatrixLinearNs1404 j d₀ u) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) u = tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) u := by
  induction d, hd using Nat.le_induction with
  | base => rfl
  | succ d hd ih =>
    have hB' := hB.trans (supp_iff_lem_18 hd)
    have hN := matrix_linear_eq_lem_382 h hG d
    have := (convex_measure_eq_lem_7626 (matrix_linear_eq_lem_13872 d) hN.1 (x' := 0) (fun q _ => (convex_measure_eq_zero_lem_578 q).le) (by simpa using hN.1) hN.2
      (closed_abs_eq_lem_2 _).1.zero (matrix_linear_eq_lem_5464 h hG hB') (hu.mono hd)).2.1
    rw [matrix_linear_eq_lem_5720 h hG hB', convex_measure_eq_lem_5090, ← ih]
    simpa using this

theorem matrix_linear_eq_lem_3880 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) {u u' : W.M.F} (hu : MatrixLinearNs1404 j d₀ u) (hu' : MatrixLinearNs1404 j d₀ u')
    (e : zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ u = zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ u') (hd : d₀ ≤ d) : zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ u = zmodZmodDef_114 G h_submodule_hyp_56 d ⊞₂ u' := by
  induction d, hd using Nat.le_induction with
  | base => exact e
  | succ d hd ih =>
    have hN := matrix_linear_eq_lem_382 h hG d
    have step : ∀ {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} {u : W.M.F}, ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀ → MatrixLinearNs1404 j d₀ u →
        zmodZmodDef_114 G ComplexAnalyticNs18 (d + 1) ⊞₂ u = G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d)) ⊞₂ (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ u) := fun hB hu => by
      have hB := hB.trans (supp_iff_lem_18 hd)
      rw [matrix_linear_eq_lem_5720 h hG hB, (convex_measure_eq_lem_3186 (matrix_linear_eq_lem_13872 d) hN.1 hN.2 (matrix_linear_eq_lem_5464 h hG hB) (hu.mono hd)).2,
        convex_measure_eq_lem_5090 (zmodZmodDef_114 G _ d)]
    rw [step hB hu, step hB' hu', ih]

theorem sqrt_eq_lem_8 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) : dist (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d) = √(finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56) := by
  rw [← Real.sqrt_sq (dist_nonneg (x := zmodZmodDef_114 G ComplexAnalyticNs18 d)), abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, (finrank_submodule_log_eq_lem h hG hB hB).1,
    (finrank_submodule_log_eq_lem h hG hB' hB').1, (finrank_submodule_log_eq_lem h hG hB hB').1, inf_idem, inf_idem, finrankSubmoduleLogDef]
  congr 1
  ring
omit [W.IsDense] h hG in
theorem zmod_le_lem_102 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d) : 0 ≤ finrankSubmoduleLogDef ComplexAnalyticNs18 h_submodule_hyp_56 := by
  have : Module.Finite (ZMod p) ComplexAnalyticNs18 := Submodule.finiteDimensional_of_le hB
  have : Module.Finite (ZMod p) h_submodule_hyp_56 := Submodule.finiteDimensional_of_le hB'
  have h₁ : (finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : ℝ) ≤ finrank (ZMod p) ComplexAnalyticNs18 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_left)
  have h₂ : (finrank (ZMod p) (ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 : Submodule (ZMod p) (ArtinGaloisStruct14 p)) : ℝ) ≤ finrank (ZMod p) h_submodule_hyp_56 :=
    Nat.cast_le.2 (Submodule.finrank_mono inf_le_right)
  exact mul_nonneg (by linarith) (Real.log_natCast_nonneg p)

theorem matrix_linear_le_lem_306 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) : tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) = d₀ * (j * absDef_16 η) := by
  rw [← matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_6446 h hG bot_le (matrix_linear_eq_lem_5464 h hG hB) hd, (finrank_submodule_log_eq_lem h hG bot_le hB).1]
  simp
theorem matrix_linear_eq_lem_7628 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀ ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d₀) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) := by
  rw [matrix_linear_le_lem_306 h hG hB hd, matrix_linear_le_lem_306 h hG hB' hd, ← matrix_linear_le_lem_1788 h hG,
    matrix_linear_eq_lem_6446 h hG bot_le ((matrix_linear_eq_lem_5464 h hG hB).box (matrix_linear_eq_lem_5464 h hG hB')) hd, matrix_linear_le_lem_1788 h hG, matrix_linear_eq_lem_2746 h hG hB hB',
    matrix_linear_le_lem_306 h hG hB le_rfl, matrix_linear_le_lem_306 h hG hB' le_rfl]
theorem matrix_linear_eq_lem_2452 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (norm_exists_of_closed_lem : ComplexAnalyticNs18 ⊓ h_submodule_hyp_56 = ⊥) (hd : d₀ ≤ d) :
    zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀ = zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ ⊞₂ convexMeasureDef_100 G d ∧
    tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) + tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) := by
  have hS := sup_le hB hB'
  have e : zmodZmodDef_114 G ComplexAnalyticNs18 d ⊞₂ zmodZmodDef_114 G h_submodule_hyp_56 d₀ = convexMeasureDef_100 G d ⊞₂ zmodZmodDef_114 G (ComplexAnalyticNs18 ⊔ h_submodule_hyp_56) d₀ := by
    rw [← matrix_linear_le_lem_1788 h hG]
    exact matrix_linear_eq_lem_3880 h hG hB bot_le (matrix_linear_eq_lem_5464 h hG hB') (matrix_linear_eq_lem_5464 h hG hS)
      (by rw [(finrank_submodule_log_eq_lem h hG hB hB').2, norm_exists_of_closed_lem, convex_measure_eq_lem_5090]) hd
  have self : ∀ x w : W.M.F, tensorLiouvilleDef_126 x (x ⊞₂ w) = tensorLiouvilleDef_126 x x + tensorLiouvilleDef_126 x w := fun x w => by
    rw [tensorLiouvilleDef_126, convex_measure_le_lem_3588, convex_measure_le_lem_3988, convex_measure_eq_zero_lem_266]; ring
  refine ⟨e.trans (convex_measure_eq_lem_5090 _ _), ?_⟩
  rw [e, self, matrix_linear_le_lem_306 h hG hS hd, matrix_linear_le_lem_306 h hG hB' hd, matrix_linear_le_lem_306 h hG (hB.trans (supp_iff_lem_18 hd)) le_rfl]
  nth_rw 2 [← matrix_linear_le_lem_1788 h hG]
  rw [matrix_linear_le_lem_306 h hG bot_le le_rfl]

omit [Fact p.Prime] h hG in
theorem supp_eq_zero_lem_10 (d : ℕ) : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) d :=
  ⟨fun _ _ => rfl, fun _ hl => Finsupp.support_single_subset.trans (by simpa using hl)⟩
theorem matrix_linear_eq_zero_lem_374 (d₀ : ℕ) : matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀ ⊞₂ matrixLinearDef_644 G d₀ = 0 :=
  (convex_measure_eq_lem_5090 _ _).trans (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1
theorem abs_lt_lem_34 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d₀) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (zmodZmodDef_114 G ComplexAnalyticNs18 d) := (supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).2.2.2.1 ComplexAnalyticNs18 d hB hd
theorem matrix_linear_le_lem_2182 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) : CoreArithmeticNs3666.ConvexMeasureNs1122 (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) (matrixLinearDef_644 G d₀) (zmodZmodDef_114 G ComplexAnalyticNs18 d) :=
  CoreArithmeticNs3666.ConvexMeasureNs1122.symm (((supp_ne_zero_lem_6 h hG (supp_eq_zero_lem_10 d₀)).1.polynomial_rings_iff_lem_330 _).1 (abs_lt_lem_34 h hG hB hd))
theorem matrix_linear_eq_lem_2058 (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d₀) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) =
      tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀) + tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) :=
  CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_374 h hG d₀) (matrix_linear_le_lem_2182 h hG hB' le_rfl) (matrix_linear_le_lem_2182 h hG hB hd)
theorem matrix_linear_eq_zero_lem_358 (hB : ComplexAnalyticNs18 ≤ h_submodule_hyp_56) (hB' : h_submodule_hyp_56 ≤ MatrixLinearNs2008 p d₀) (hd : d₀ ≤ d) :
    tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (zmodZmodDef_114 G h_submodule_hyp_56 d₀ ⊞₂ matrixLinearDef_200 D η l (1 : MatrixLinearNs806 p j) d₀) = 0 := by
  have hA := hB.trans hB'
  have par : _ + _ = (0 : ℝ) := matrix_linear_le_lem_2182 h hG hA hd
  rw [matrixLinearDef_644, matrix_linear_eq_lem_6446 h hG hA (matrix_linear_eq_lem_5464 h hG le_rfl) hd, (finrank_submodule_log_eq_lem h hG hA le_rfl).1, inf_eq_left.2 hA] at par
  rw [matrix_linear_eq_lem_2058 h hG hA hB' hd, matrix_linear_eq_lem_6446 h hG hA (matrix_linear_eq_lem_5464 h hG hB') hd, (finrank_submodule_log_eq_lem h hG hA hB').1, inf_eq_left.2 hB,
    add_comm, par]

end PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2544
