import Proofs.ComplexAnalytic.MatrixLinearNs116LengthPolynomialRingsLe

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116
open Hyperbolic (Space2 matrixNormSumDef)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : MatrixLinearNs626 X n} {f g : X → ℂ}

theorem polynomial_rings_prop_lem_960 {O O' : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ) (h_eq_hyp_4800 : IsOpen O') (hs : O' ⊆ O) :
    U.IsDiffOnDiffMemPred O' σ := ⟨h_eq_hyp_4800, h.2.1.mono hs, fun ξ hξ => h.2.2 ξ (hs hξ)⟩

theorem tendsto_prop_lem_10 {O : Set (Space2 n)} {σ : Space2 n → X} (h : U.IsDiffOnDiffMemPred O σ) {ξ : Space2 n} (hξ : ξ ∈ O) :
    Tendsto σ (𝓝 ξ) (𝓝[U.Ω] (σ ξ)) :=
  tendsto_nhdsWithin_iff.2 ⟨h.2.1.continuousAt (h.1.mem_nhds hξ),
    mem_of_superset (h.1.mem_nhds hξ) fun ζ hζ => (h.2.2 ζ hζ).1⟩

theorem mvpoly_poly_exists_lem_254 (hf : U.ComplexAnalyticNs154 f) (h : EqOn f g U.Ω) : U.ComplexAnalyticNs154 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h (hσ.2.2 ξ hξ).1).symm

theorem convex_measure_eq_lem_2010 (c : ℂ) : U.ComplexAnalyticNs154 fun _ => c := fun _ _ _ => differentiableOn_const c

theorem matrix_linear_eq_lem_4098 (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 fun x => f x + g x := fun O σ hσ => (hf O σ hσ).add (hg O σ hσ)

theorem convex_measure_eq_lem_2720 (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 fun x => f x - g x := fun O σ hσ => (hf O σ hσ).sub (hg O σ hσ)

theorem schemes_curves_prop_of_matrix_lem_10 (hf : U.ComplexAnalyticNs154 f) (hg : U.ComplexAnalyticNs154 g) : U.ComplexAnalyticNs154 fun x => f x * g x := fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem core_arithmetic_eq_lem_24576 (hf : U.ComplexAnalyticNs154 f) (k : ℕ) : U.ComplexAnalyticNs154 fun x => f x ^ k := fun O σ hσ => (hf O σ hσ).pow k

theorem prod_mem_lem_170 (hf : U.ComplexAnalyticNs154 f) (h : ∀ x ∈ U.Ω, f x ≠ 0) : U.ComplexAnalyticNs154 fun x => (f x)⁻¹ := fun O σ hσ =>
  (hf O σ hσ).inv fun ξ hξ => h _ (hσ.2.2 ξ hξ).1

theorem prod_mem_lem_152 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.ComplexAnalyticNs154 (F i)) :
    U.ComplexAnalyticNs154 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using convex_measure_eq_lem_2010 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      schemes_curves_prop_of_matrix_lem_10 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem polynomial_rings_eq_of_diff_on_diff_lem_4 {S : Set (Space2 n)} {u : Space2 n → ℂ} (hu : DifferentiableOn ℂ u S) (hS : MapsTo U.p U.Ω S) :
    U.ComplexAnalyticNs154 fun x => u (U.p x) := fun O σ hσ => by
  refine (hu.mono fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · exact (hσ.2.2 ξ hξ).2 ▸ hS (hσ.2.2 ξ hξ).1
  · simp only [Function.comp_apply, (hσ.2.2 ξ hξ).2]

theorem mvpoly_poly_tot_deg_exists_lem_30 (Q : MvPolynomial (Fin n) ℂ) : U.ComplexAnalyticNs154 fun x => MvPolynomial.eval (U.p x) Q :=
  polynomial_rings_eq_of_diff_on_diff_lem_4 (mvpoly_poly_eq_lem_712 Q).differentiableOn (mapsTo_univ _ _)

omit [TopologicalSpace X] in
private theorem mvpoly_poly_norm_exists_lem {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ m) (k : ℕ) {e : ℕ}
    (he : m + k * U.Δ.totalDegree ≤ e) : ∃ C' > (0 : ℝ), ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖ ≤ C' * (1 + matrixNormSumDef (U.p x)) ^ e := by
  obtain ⟨K, hK, hb⟩ := exp_norm_le_of_mvpoly_poly_lem U.Δ
  refine ⟨K ^ k * max C 1, by positivity, fun x hx => ?_⟩
  have h1 := norm_le_lem_202 (U.p x)
  have h0 := cont_lt_lem_10 (U.p x)
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ (a + k) * ‖f x‖
      = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ k * (‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖) := by ring
    _ ≤ (K * (1 + matrixNormSumDef (U.p x)) ^ U.Δ.totalDegree) ^ k * (max C 1 * (1 + matrixNormSumDef (U.p x)) ^ m) := by
        refine mul_le_mul (by gcongr; exact hb _) ((h x hx).trans ?_) (by positivity) (by positivity)
        gcongr
        exact le_max_left _ _
    _ = K ^ k * max C 1 * (1 + matrixNormSumDef (U.p x)) ^ (m + k * U.Δ.totalDegree) := by ring
    _ ≤ K ^ k * max C 1 * (1 + matrixNormSumDef (U.p x)) ^ e := by gcongr

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1110 (hf : U.ComplexAnalyticNs154 f) {a m : ℕ} {C : ℝ}
    (h : ∀ x ∈ U.Ω, ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ m) : U.MatrixLinearNs1264 f := by
  obtain ⟨C', -, h'⟩ := mvpoly_poly_norm_exists_lem h m (e := (a + m) * (U.Δ.totalDegree + 1)) (by nlinarith [Nat.zero_le a])
  exact ⟨hf, a + m, C', h'⟩

theorem mvpoly_poly_tot_deg_exists_lem_40 (hf : U.MatrixLinearNs1264 f) : ∀ᶠ a : ℕ in atTop, ∃ C > (0 : ℝ), ∀ x ∈ U.Ω,
    ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨-, a, C, h⟩ := hf
  filter_upwards [eventually_ge_atTop a] with b hb
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  exact mvpoly_poly_norm_exists_lem h k (by nlinarith [Nat.zero_le k])

theorem mvpoly_poly_tot_deg_exists_lem_26 {ι : Type*} [Finite ι] {F : ι → X → ℂ} (h : ∀ i, U.MatrixLinearNs1264 (F i)) :
    ∃ a : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ U.Ω,
      ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖F i x‖ ≤ C * (1 + matrixNormSumDef (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := by
  obtain ⟨a, ha⟩ := (eventually_all.2 fun i => mvpoly_poly_tot_deg_exists_lem_40 (h i)).exists
  choose C hC hb using ha
  obtain ⟨B, hB⟩ := (finite_range C).bddAbove
  refine ⟨a, max B 1, by positivity, fun i x hx => (hb i x hx).trans ?_⟩
  have h0 := cont_lt_lem_10 (U.p x)
  gcongr
  exact (hB (mem_range_self i)).trans (le_max_left _ _)

theorem polynomial_rings_eq_lem_742 (hf : U.MatrixLinearNs1264 f) (h : EqOn f g U.Ω) : U.MatrixLinearNs1264 g := by
  obtain ⟨hh, a, C, hb⟩ := hf
  exact ⟨mvpoly_poly_exists_lem_254 hh h, a, C, fun x hx => h hx ▸ hb x hx⟩

theorem mvpoly_poly_eq_lem_316 (Q : MvPolynomial (Fin n) ℂ) : U.MatrixLinearNs1264 fun x => MvPolynomial.eval (U.p x) Q := by
  obtain ⟨C, -, hb⟩ := exp_norm_le_of_mvpoly_poly_lem Q
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1110 (mvpoly_poly_tot_deg_exists_lem_30 Q) (a := 0) (m := Q.totalDegree) (C := C) fun x _ => by simpa using hb (U.p x)

theorem polynomial_rings_eq_lem_2060 (c : ℂ) : U.MatrixLinearNs1264 fun _ => c :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1110 (convex_measure_eq_lem_2010 c) (a := 0) (m := 0) (C := ‖c‖) fun x _ => by simp

theorem polynomial_rings_eq_lem_1602 (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun x => f x + g x := by
  obtain ⟨a, ⟨C, -, h⟩, C', -, h'⟩ := ((mvpoly_poly_tot_deg_exists_lem_40 hf).and (mvpoly_poly_tot_deg_exists_lem_40 hg)).exists
  refine ⟨matrix_linear_eq_lem_4098 hf.1 hg.1, a, C + C', fun x hx => ?_⟩
  rw [add_mul]
  refine le_trans ?_ (add_le_add (h x hx) (h' x hx))
  rw [← mul_add]
  gcongr
  exact norm_add_le _ _

theorem polynomial_rings_eq_lem_1782 (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun x => f x * g x := by
  obtain ⟨hf, a, C, h⟩ := hf
  obtain ⟨hg, b, C', h'⟩ := hg
  refine ⟨schemes_curves_prop_of_matrix_lem_10 hf hg, a + b, C * C', fun x hx => ?_⟩
  have := mul_le_mul (h x hx) (h' x hx) (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans (h x hx))
  rw [norm_mul, pow_add, add_mul, pow_add]
  linarith

theorem polynomial_rings_eq_lem_5256 (hf : U.MatrixLinearNs1264 f) (hg : U.MatrixLinearNs1264 g) : U.MatrixLinearNs1264 fun x => f x - g x :=
  polynomial_rings_eq_lem_742 (polynomial_rings_eq_lem_1602 hf (polynomial_rings_eq_lem_1782 (polynomial_rings_eq_lem_2060 (-1)) hg)) fun x _ => by ring

theorem matrix_linear_eq_lem_12052 (hf : U.MatrixLinearNs1264 f) (k : ℕ) : U.MatrixLinearNs1264 fun x => f x ^ k := by
  induction k with
  | zero => simpa using polynomial_rings_eq_lem_2060 1
  | succ k ih => simpa [pow_succ] using polynomial_rings_eq_lem_1782 ih hf

theorem sum_eq_lem_1558 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.MatrixLinearNs1264 (F i)) :
    U.MatrixLinearNs1264 fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using polynomial_rings_eq_lem_2060 0
  | cons i s hi ih =>
    simpa [Finset.sum_cons] using
      polynomial_rings_eq_lem_1602 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem prod_mem_lem_52 {ι : Type*} {s : Finset ι} {F : ι → X → ℂ} (h : ∀ i ∈ s, U.MatrixLinearNs1264 (F i)) :
    U.MatrixLinearNs1264 fun x => ∏ i ∈ s, F i x := by
  induction s using Finset.cons_induction with
  | empty => simpa using polynomial_rings_eq_lem_2060 1
  | cons i s hi ih =>
    simpa [Finset.prod_cons] using
      polynomial_rings_eq_lem_1782 (h i (Finset.mem_cons_self _ _)) (ih fun j hj => h j (Finset.mem_cons_of_mem hj))

theorem mvpoly_poly_eq_lem_2312 (h : ∀ x ∈ U.Ω, MvPolynomial.eval (U.p x) U.Δ ≠ 0) :
    U.MatrixLinearNs1264 fun x => (MvPolynomial.eval (U.p x) U.Δ)⁻¹ :=
  polynomial_rings_prop_of_mvpoly_poly_lem_1110 (prod_mem_lem_170 (mvpoly_poly_tot_deg_exists_lem_30 U.Δ) h) (a := 1) (m := 0) (C := 1) fun x hx => by
    simp [mul_inv_cancel₀ (norm_ne_zero_iff.2 (h x hx))]

end Arithmetic2.MilnorWood.MatrixLinearNs116
