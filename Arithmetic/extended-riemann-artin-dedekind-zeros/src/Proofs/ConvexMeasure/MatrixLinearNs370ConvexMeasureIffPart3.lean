module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureNs2074Part2
public import Proofs.ConvexMeasure.FilteredRingGradingConvexMeasureMemPart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
open ConvexMeasureNs2026
open Set FilteredRingGrading.Flat

def IsConvexMeasureIffPred4 (R : ℕ) (x : ℝ) : ℤ := ⌊max (-(R : ℝ)) (min R x)⌋

theorem convex_measure_iff_lem_174 {R : ℕ} {x : ℝ} {k : ℤ} :
    k ≤ IsConvexMeasureIffPred4 R x ↔ (k : ℝ) ≤ -R ∨ (k : ℝ) ≤ R ∧ k ≤ x := by
  rw [IsConvexMeasureIffPred4, Int.le_floor, le_max_iff, le_min_iff]

theorem convex_measure_mem_lem_208 (R : ℕ) (x : ℝ) : IsConvexMeasureIffPred4 R x ∈ Finset.Icc (-(R : ℤ)) R := by
  refine Finset.mem_Icc.2 ⟨convex_measure_iff_lem_174.2 (.inl (by simp)), ?_⟩
  rw [IsConvexMeasureIffPred4, Int.floor_le_iff]
  push_cast
  exact (max_le (by linarith [R.cast_nonneg (α := ℝ)]) (min_le_left _ x)).trans_lt (lt_add_one _)

theorem measurable_eq_of_abs_lem {R : ℕ} {x : ℝ} (h : |x| ≤ R) : IsConvexMeasureIffPred4 R x = ⌊x⌋ := by
  rw [IsConvexMeasureIffPred4, min_eq_right (abs_le.1 h).2, max_eq_right (abs_le.1 h).1]

theorem measurable_eq_lem_192 (R : ℕ) : Measurable fun x => (IsConvexMeasureIffPred4 R x : ℝ) :=
  measurable_from_top.comp (measurable_const.max (measurable_const.min measurable_id)).floor

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  [IsFiniteMeasure ν] {Φ : FilteredRingGrading.Flat (M.Sub Unit) ν} {f : Ω → ℝ}

theorem convex_measure_iff_lem_134 {x : M.F} (hx : Φ.Rep f x) (R : ℕ) :
    Φ.Rep (fun ω => IsConvexMeasureIffPred4 R (f ω)) (convex_measure_eq_lem_3002 R x) := by
  have hm := (measurable_eq_lem_192 R).comp (Φ.measurable_exp_eq_of_cont_lem_2 hx)
  refine convex_measure_eq_of_measurable_lem_26 hm (.of_bound hm.aestronglyMeasurable R (ae_of_all _ fun ω => ?_)) fun a => ?_
  · rw [Real.norm_eq_abs]
    exact_mod_cast abs_le.2 (Finset.mem_Icc.1 (convex_measure_mem_lem_208 R (f ω)))
  simp only [convex_measure_eq_lem_3002, FilteredRingGrading.convex_measure_eq_lem_5548, FilteredRingGrading.convex_measure_le_lem_2954, zero_add, one_mul, sub_zero, div_one,
    NNReal.coe_natCast]
  split_ifs with h₁ h₂ <;> [refine Φ.convex_measure_eq_lem_4086.congr ?_; refine (convex_measure_eq_lem_2988 hx _).congr ?_;
    refine Φ.convex_measure_eq_lem_6810.congr ?_] <;> ext <;> simp [*, ← Int.ceil_le, convex_measure_iff_lem_174]

structure ConvexMeasureCellNs8 (Φ : FilteredRingGrading.Flat (M.Sub Unit) ν) (c : ConvexMeasureNs2026.ConvexMeasureNs20 M) (μ : Ω → ℤ) : Prop where
  z : ∀ t : ℝ, Φ.PolynomialRingsNs1928 {ω | t ≤ μ ω} (c.z.step t)
  z' : ∀ t : ℝ, Φ.PolynomialRingsNs1928 {ω | t ≤ -μ ω} (c.z'.step t)

theorem ConvexMeasureNs2074.polynomial_rings_prop_lem_952 {n n' : M.F} {κ : ℝ≥0} {θ : ℝ} {R : ℕ} {c : ConvexMeasureNs2026.ConvexMeasureNs20 M}
    (h : ConvexMeasureNs2074 n n' κ θ R c) (hn : Φ.Rep f n) (hn' : Φ.Rep (fun ω => -f ω) n') :
    ConvexMeasureCellNs8 Φ c fun ω => IsConvexMeasureIffPred4 R (κ * f ω + θ) := by
  have hz : Φ.Rep (fun ω => IsConvexMeasureIffPred4 R (κ * f ω + θ)) c.z := by
    rw [h.z]
    exact convex_measure_iff_lem_134 (FilteredRingGrading.Flat.convex_measure_eq_lem_126 (Φ.smul κ hn) θ) R
  obtain ⟨u, hu⟩ := Φ.ex (Φ.measurable_exp_eq_of_cont_lem_2 hz).neg (Φ.memLp hz).neg
  have hz' : c.z' = u := h.convex_measure_exists_lem_134 (FilteredRingGrading.Flat.matrix_linear_eq_lem_3368 hz hu) (FilteredRingGrading.Flat.polynomial_rings_prop_lem_2038 hn hn' hu)
  exact ⟨FilteredRingGrading.Flat.convex_measure_eq_lem_2988 hz, fun t => hz' ▸ FilteredRingGrading.Flat.convex_measure_eq_lem_2988 hu t⟩

variable {e c c' : ConvexMeasureNs2026.ConvexMeasureNs20 M} {μ φ ψ : Ω → ℤ}
theorem ConvexMeasureCellNs8.abs_exists_lem_108 (h : ConvexMeasureCellNs8 Φ e μ) (m : ℤ) : Φ.PolynomialRingsNs1928 {ω | μ ω = m} (abs_exists_lem_108 e m) := by
  refine ((h.z m).convex_measure_prop_lem_8 (h.z' (-m))).congr ?_
  ext
  simp [le_antisymm_iff, and_comm]

omit [IsFiniteMeasure ν] in
theorem ConvexMeasureCellNs8.shift (h : ConvexMeasureCellNs8 Φ c φ) (k : ℤ) : ConvexMeasureCellNs8 Φ (convexMeasureDef_248 c k) fun ω => φ ω + k := by
  refine ⟨fun t => (h.z _).congr ?_, fun t => (h.z' _).congr ?_⟩ <;>
    ext <;> simp only [mem_ofPred_eq] <;> push_cast <;> constructor <;> intro <;> linarith

private theorem abs_le_lem_480 (he : ConvexMeasureCellNs8 Φ e μ) (hμ : ∀ ω, μ ω ∈ IsMatrixLinearLePred72 e) {x : M.F} {xs : ℤ → M.F}
    (hx : FilteredRingGrading.WittSubspacePointsNs4 e.z e.z' x) {t : ℝ} (eq : ∀ m, x.step t ⊓ abs_exists_lem_108 e m = (xs m).step t ⊓ abs_exists_lem_108 e m)
    {g : ℤ → Ω → ℝ} (hg : ∀ m, Φ.PolynomialRingsNs1928 {ω | t ≤ g m ω} ((xs m).step t)) :
    Φ.PolynomialRingsNs1928 {ω | t ≤ g (μ ω) ω} (x.step t) := by
  rw [matrix_linear_eq_lem_712 (hx t), Finset.sup_congr rfl fun m _ => eq m]
  refine (PolynomialRingsNs1928.convex_measure_mem_lem _ fun m _ => (hg m).convex_measure_prop_lem_8 (he.abs_exists_lem_108 m)).congr ?_
  ext ω
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_prop]
  exact ⟨fun ⟨m, _, h₁, h₂⟩ => h₂ ▸ h₁, fun h₁ => ⟨μ ω, hμ ω, h₁, rfl⟩⟩

theorem ConvexMeasureNs876.polynomial_rings_prop_lem_952 {cs : ℤ → ConvexMeasureNs2026.ConvexMeasureNs20 M} (h : ConvexMeasureNs876 e c cs) (he : ConvexMeasureCellNs8 Φ e μ) (hμ : ∀ ω, μ ω ∈ IsMatrixLinearLePred72 e)
    {φ : ℤ → Ω → ℤ} (hcs : ∀ m, ConvexMeasureCellNs8 Φ (cs m) (φ m)) : ConvexMeasureCellNs8 Φ c fun ω => φ (μ ω) ω :=
  ⟨fun t => abs_le_lem_480 he hμ h.polynomial_rings_prop_lem_2038.1 (fun m => (h.eq m t).1) fun m => (hcs m).z t,
    fun t => abs_le_lem_480 he hμ h.polynomial_rings_prop_lem_2038.2 (fun m => (h.eq m t).2) fun m => (hcs m).z' t⟩

theorem ConvexMeasureCellNs8.convex_measure_le_of_measurable_lem_24 [Infinite K] {Λ : ConvexMeasureNs412 K} (h : ConvexMeasureCellNs8 Φ c φ) (h' : ConvexMeasureCellNs8 Φ c' ψ) {B : Set Ω}
    (hB : MeasurableSet B) (eq : ∀ ω ∉ B, φ ω = ψ ω) (ξ : ConvexMeasureNs1422 Λ M) (j : ℕ) (s : OnePoint K)
    (a : ℝ) : ConvexMeasureNs2062.convexMeasureDef_34 ((ξ.convexMeasureDef_436 j s c).step a) ((ξ.convexMeasureDef_436 j s c').step a) ≤ 4 * ν.real B := by
  obtain ⟨S, hS⟩ := Φ.convex_measure_exists_of_measurable_lem_2 hB.compl
  obtain ⟨T, hT⟩ := Φ.convex_measure_exists_of_measurable_lem_2 hB
  have hT' : Φ.PolynomialRingsNs1928 Bᶜᶜ T := hT.congr (compl_compl B).symm
  have off : ∀ {t : ℝ} {u v : Ω → ℝ} {U V}, Φ.PolynomialRingsNs1928 {ω | t ≤ u ω} U → Φ.PolynomialRingsNs1928 {ω | t ≤ v ω} V →
      (∀ ω ∉ B, u ω = v ω) → U ⊓ S = V ⊓ S := fun hU hV huv =>
    (hU.convex_measure_prop_lem_8 hS).convex_measure_mem_lem_14 ((hV.convex_measure_prop_lem_8 hS).congr (by ext ω; simp +contextual [huv ω]))
  refine (ξ.convex_measure_le_lem_3666 j s c c' (hS.convex_measure_prop_lem_14 hT') (fun a => ?_) (fun a => ?_) a).trans_eq ?_
  · exact ⟨hS.split hT' (h.z a), hS.split hT' (h.z' a), hS.split hT' (h'.z a),
      hS.split hT' (h'.z' a)⟩
  · exact ⟨off (h.z a) (h'.z a) fun ω hω => by simp [eq ω hω],
      off (h.z' a) (h'.z' a) fun ω hω => by simp [eq ω hω]⟩
  · rw [← ConvexMeasureNs826.convex_measure_eq_lem_1920, hT.matrix_linear_eq_lem_226]

end PlacedTensorLiouville.MatrixLinearNs370
