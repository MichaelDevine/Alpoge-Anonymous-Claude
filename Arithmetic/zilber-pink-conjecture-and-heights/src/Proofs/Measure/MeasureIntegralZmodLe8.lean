module
public import Proofs.Measure.MeasureZmodPrimeLe83
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Measure.MeasurableMeasureZmod56
public import Proofs.Measure.MeasurableMeasureZmodEq19
public import Proofs.Measure.MeasurableMeasureZmodEq18
public import Proofs.Measure.MeasurableMeasureZmodLe28
public import Proofs.Measure.MeasurableMeasureZmod54
public import Proofs.Measure.MeasureIntegrableZmod2
public import Proofs.Measure.MeasureZmodPrimeEq72
public import Proofs.Measure.MeasureZmodPrimeEq71
public import Proofs.Measure.MeasurePrimeNnrealEq6
public import Proofs.Measure.MeasureZmodPrime163
public import Proofs.Measure.MeasureIntegralPrimeEqZero4

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs6085
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone
open aux_sym_9833.Cone.AuxNs4250 aux_sym_9833.Cone.AuxNs2527

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

variable {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {Δ : Type} {Z : aux_sym_1797 → Δ} {y₀ : W.M.F} {v : OnePoint (ZMod p)}
  {L L' : aux_sym_1797 → ZMod (p ^ n)}

theorem dist_sum_le_of_finset_lem_9 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N' : Finset (OnePoint (aux_sym_7932 p))} {z z' : OnePoint (aux_sym_7932 p) → M.F}
    {h h' η : aux_sym_3096 p M} (H : AuxNs4528.AuxNs3240 N' z h) (H' : AuxNs4528.AuxNs3240 N' z' h') (hη : η.AuxNs1207)
    (hD : aux_sym_2804 η ^ 2 ≤ AuxNs4528.AuxNs6552 N' z' η) :
    dist η h ≤ √(aux_sym_2804 h' ^ 2 - aux_sym_2804 η ^ 2) + ∑ v ∈ N', dist (z v) (z' v) := by
  have hs := H'.aux_sym_9212 hη
  have h1 : dist η h' ≤ √(aux_sym_2804 h' ^ 2 - aux_sym_2804 η ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have h2 := H.aux_le_lem_87 H'
  calc dist η h ≤ dist η h' + dist h' h := dist_triangle _ _ _
    _ ≤ _ := by rw [dist_comm h' h]; linarith

theorem sum_le_lem_13 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N' : Finset (OnePoint (aux_sym_7932 p))} {z z' : OnePoint (aux_sym_7932 p) → M.F}
    {h h' η : aux_sym_3096 p M} (H : AuxNs4528.AuxNs3240 N' z h) (H' : AuxNs4528.AuxNs3240 N' z' h') (hη : η.AuxNs1207) :
    h.aux_sym_92 ≤ η.aux_sym_92 + aux_sym_2804 η * aux_sym_2804 h' - aux_sym_2804 h ^ 2 + (∑ v ∈ N', dist (z v) (z' v)) * aux_sym_2804 h +
      (∑ v ∈ N', aux_sym_2804 (z' v)) * dist η h := by
  have heq := H.eq
  have hle := H'.le η hη
  unfold AuxNs4528.AuxNs6552 at heq hle
  have hip : aux_sym_6129 η h' ≤ aux_sym_2804 η * aux_sym_2804 h' := (le_abs_self _).trans (aux_le_lem_2748 _ _)
  have hc1 : ∀ v ∈ N', AuxNs4528.aux_sym_281 v (z v) h ≤
      AuxNs4528.aux_sym_281 v (z' v) η + dist (z v) (z' v) * aux_sym_2804 h + aux_sym_2804 (z' v) * dist η h := by
    intro v _
    have a1 := AuxNs4528.dist_le_lem_345 h v (z v) (z' v)
    have a2 := AuxNs4528.dist_le_lem_65 h η v (z' v)
    rw [dist_comm h η] at a2
    linarith
  have hsum := Finset.sum_le_sum hc1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hsum
  linarith

theorem dist_le_of_finset_lem_12 {M : aux_sym_3844.{0} (aux_sym_7932 p)} {N' : Finset (OnePoint (aux_sym_7932 p))} {z' : OnePoint (aux_sym_7932 p) → M.F}
    {h h' η : aux_sym_3096 p M} (H' : AuxNs4528.AuxNs3240 N' z' h') (hη : η.AuxNs1207) (s : OnePoint (aux_sym_7932 p))
    (x : M.F) {A : ℝ} (hA : aux_sym_2804 η ^ 2 + A ≤ AuxNs4528.AuxNs6552 N' z' η + AuxNs4528.aux_sym_281 s x η) :
    A - aux_sym_2804 η * (aux_sym_2804 h' - aux_sym_2804 η) - aux_sym_2804 x * dist η h ≤ AuxNs4528.aux_sym_281 s x h := by
  have hle := H'.le η hη
  have hip : aux_sym_6129 η h' ≤ aux_sym_2804 η * aux_sym_2804 h' := (le_abs_self _).trans (aux_le_lem_2748 _ _)
  have a2 := AuxNs4528.dist_le_lem_65 η h s x
  have e : aux_sym_2804 η * (aux_sym_2804 h' - aux_sym_2804 η) = aux_sym_2804 η * aux_sym_2804 h' - aux_sym_2804 η ^ 2 := by ring
  linarith

theorem le_of_nnreal_lem_75 {a₁ a₂ : ℕ → ℝ → ℝ≥0} (_h₁ : AuxNs5949 n a₁) (_h₂ : AuxNs5949 n a₂) {δ : ℝ}
    (h_step_47370 : 0 ≤ δ) (h : ∀ m, ∀ μ ∈ aux_decl_165 p, |(a₁ m μ : ℝ) - a₂ m μ| ≤ δ) :
    aux_sym_6029 p n a₁ a₂ ≤ n * δ ^ 2 * (measureEnnrealDef p).real Set.univ := by
  have := aux_sym_4249.AuxNs4096.AuxStruct177.aux_lem_2555 (p := p)
  unfold aux_sym_6029
  have h_step_12338 : ∀ i ∈ Finset.range n,
      aux_decl_804 p (aux_sym_9833.aux_sym_23 p (a₁ i)) (aux_sym_9833.aux_sym_23 p (a₂ i)) ≤ δ ^ 2 * (measureEnnrealDef p).real Set.univ := by
    intro i _
    unfold aux_decl_804
    have hle : ∀ μ, ((aux_sym_9833.aux_sym_23 p (a₁ i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (a₂ i) μ) ^ 2 ≤ δ ^ 2 := by
      intro μ
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        calc ((a₁ i μ : ℝ) - a₂ i μ) ^ 2 = |(a₁ i μ : ℝ) - a₂ i μ| ^ 2 := (sq_abs _).symm
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h i μ hμ) 2
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ]
        simp only [NNReal.coe_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∫ μ, ((aux_sym_9833.aux_sym_23 p (a₁ i) μ : ℝ) - aux_sym_9833.aux_sym_23 p (a₂ i) μ) ^ 2 ∂measureEnnrealDef p ≤ ∫ _μ, δ ^ 2 ∂measureEnnrealDef p :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) (integrable_const _)
            (Filter.Eventually.of_forall hle)
      _ = δ ^ 2 * (measureEnnrealDef p).real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  calc _ ≤ ∑ _i ∈ Finset.range n, δ ^ 2 * (measureEnnrealDef p).real Set.univ := Finset.sum_le_sum h_step_12338
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

theorem dist_card_le_of_zmod_lem_11 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} (ha : ∀ w, AuxNs5949 n (a w))
    (hc : ∀ w, AuxNs5949 n (c w)) (ha' : ∀ w, AuxNs5949 n (a' w)) (hc' : ∀ w, AuxNs5949 n (c' w))
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (aux_sym_446 : ∀ w m, ∀ μ ∈ aux_decl_165 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ) (y : W.M.F) :
    ∑ w ∈ N, dist (zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (zmodNnrealDef_14 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      N.card * (√(2 * n * (measureEnnrealDef p).real Set.univ) * δ) := by
  have aux_sym_3753 : ∀ w ∈ N, dist (zmodNnrealDef_14 S n (a w) (c w) E₁ E₂ w ⊞₂ y) (zmodNnrealDef_14 S n (a' w) (c' w) E₁ E₂ w ⊞₂ y) ≤
      √(2 * n * (measureEnnrealDef p).real Set.univ) * δ := by
    intro w _
    refine (aux_sym_10020.dist_lem_19 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    rw [show √(2 * n * (measureEnnrealDef p).real Set.univ) * δ = √(2 * n * (measureEnnrealDef p).real Set.univ * δ ^ 2) by
      rw [Real.sqrt_mul' _ (sq_nonneg δ), Real.sqrt_sq hδ]]
    apply Real.le_sqrt_of_sq_le
    rw [dist_eq_of_zmod_lem_3 S (ha w) (hc w) (ha' w) (hc' w) hE w]
    have h1 := le_of_nnreal_lem_75 (ha w) (ha' w) hδ (fun m μ hμ => (aux_sym_446 w m μ hμ).1)
    have h2 := le_of_nnreal_lem_75 (hc w) (hc' w) hδ (fun m μ hμ => (aux_sym_446 w m μ hμ).2)
    linarith
  calc _ ≤ ∑ _w ∈ N, √(2 * n * (measureEnnrealDef p).real Set.univ) * δ := Finset.sum_le_sum aux_sym_3753
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

theorem card_le_of_zmod_nnreal_lem_9 {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (hac : ∀ w m, ∀ μ ∈ aux_decl_165 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (h_step_51276 : ∀ w m, ∀ μ ∈ aux_decl_165 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ) {δ : ℝ}
    (aux_sym_446 : ∀ w m, ∀ μ ∈ aux_decl_165 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (m : ℕ) {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    |(zmodNnrealFinsetDef_12 N a c m μ : ℝ) - zmodNnrealFinsetDef_12 N a' c' m μ| ≤ 2 * N.card * δ ∧
      |(zmodNnrealFinsetDef_26 N a c m μ : ℝ) - zmodNnrealFinsetDef_26 N a' c' m μ| ≤ 2 * N.card * δ := by
  set S := ∑ v ∈ N, (a v m μ + c v m μ) with h_step_38171
  set S' := ∑ v ∈ N, (a' v m μ + c' v m μ) with h_step_9936
  have hS : |(S : ℝ) - S'| ≤ N.card * (2 * δ) := by
    rw [h_step_38171, h_step_9936]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ v ∈ N, |((a v m μ : ℝ) + c v m μ) - (a' v m μ + c' v m μ)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have h1 := (aux_sym_446 v m μ hμ).1
          have h2 := (aux_sym_446 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) + ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_add_le _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hg : |(zmodNnrealFinsetDef_13 N (a - c) m μ : ℝ) - zmodNnrealFinsetDef_13 N (a' - c') m μ| ≤ N.card * (2 * δ) := by
    refine (sum_le_of_zmod_nnreal_lem_3 (a - c) (a' - c') m μ).trans ?_
    calc ∑ v ∈ N, |(((a - c) v m μ : ℝ≥0) : ℝ) - ((a' - c') v m μ : ℝ≥0)| ≤ ∑ _v ∈ N, 2 * δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          simp only [Pi.sub_apply]
          rw [NNReal.coe_sub (hac v m μ hμ).1, NNReal.coe_sub (h_step_51276 v m μ hμ).1]
          have h1 := (aux_sym_446 v m μ hμ).1
          have h2 := (aux_sym_446 v m μ hμ).2
          calc _ = |((a v m μ : ℝ) - a' v m μ) - ((c v m μ : ℝ) - c' v m μ)| := by ring_nf
            _ ≤ _ := (abs_sub _ _).trans (by linarith)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  simp only [zmodNnrealFinsetDef_12, zmodNnrealFinsetDef_26, aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
  rw [← h_step_38171, ← h_step_9936]
  set g := zmodNnrealFinsetDef_13 N (a - c) m μ
  set g' := zmodNnrealFinsetDef_13 N (a' - c') m μ
  constructor
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_add, NNReal.coe_add]
    rw [show ((S : ℝ) + g) / ((2 : ℝ≥0) : ℝ) - ((S' : ℝ) + g') / ((2 : ℝ≥0) : ℝ) =
      (((S : ℝ) - S') + ((g : ℝ) - g')) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have := abs_add_le ((S : ℝ) - S') ((g : ℝ) - g')
    linarith
  · rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub_def, NNReal.coe_sub_def]
    rw [show max ((S : ℝ) - g) 0 / ((2 : ℝ≥0) : ℝ) - max ((S' : ℝ) - g') 0 / ((2 : ℝ≥0) : ℝ) =
      (max ((S : ℝ) - g) 0 - max ((S' : ℝ) - g') 0) / 2 by push_cast; ring]
    rw [abs_div, abs_two]
    have h1 := abs_max_sub_max_le_abs ((S : ℝ) - g) ((S' : ℝ) - g') 0
    have h2 : |((S : ℝ) - g) - ((S' : ℝ) - g')| ≤ |(S : ℝ) - S'| + |(g : ℝ) - g'| := by
      rw [show ((S : ℝ) - g) - ((S' : ℝ) - g') = ((S : ℝ) - S') - ((g : ℝ) - g') by ring]
      exact abs_sub _ _
    linarith

theorem dist_card_le_of_zmod_lem (hW : auxDef_5356) {a' c' : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0}
    (ha : ∀ w, AuxNs5949 n (a w)) (hc : ∀ w, AuxNs5949 n (c w))
    (hac : ∀ w m, ∀ μ ∈ aux_decl_165 p, c w m μ ≤ a w m μ ∧ a w (m + 1) μ ≤ c w m μ)
    (ha' : ∀ w, AuxNs5949 n (a' w)) (hc' : ∀ w, AuxNs5949 n (c' w))
    (h_step_51276 : ∀ w m, ∀ μ ∈ aux_decl_165 p, c' w m μ ≤ a' w m μ ∧ a' w (m + 1) μ ≤ c' w m μ)
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {δ : ℝ} (hδ : 0 ≤ δ)
    (aux_sym_446 : ∀ w m, ∀ μ ∈ aux_decl_165 p, |(a w m μ : ℝ) - a' w m μ| ≤ δ ∧ |(c w m μ : ℝ) - c' w m μ| ≤ δ)
    (s : OnePoint (ZMod p)) :
    dist (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a c) (zmodNnrealFinsetDef_26 N a c) E₁ E₂ s) (zmodNnrealDef_14 S n (zmodNnrealFinsetDef_12 N a' c') (zmodNnrealFinsetDef_26 N a' c') E₁ E₂ s) ≤
      √(2 * n * (measureEnnrealDef p).real Set.univ) * (2 * N.card * δ) := by
  have hA := aux_lem_30060 (N := N) hW ha hc hac
  have hC := aux_lem_5679 (N := N) hW ha hc hac
  have hA' := aux_lem_30060 (N := N) hW ha' hc' h_step_51276
  have hC' := aux_lem_5679 (N := N) hW ha' hc' h_step_51276
  rw [show √(2 * n * (measureEnnrealDef p).real Set.univ) * (2 * N.card * δ) =
      √(2 * n * (measureEnnrealDef p).real Set.univ * (2 * N.card * δ) ^ 2) by
    rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]]
  apply Real.le_sqrt_of_sq_le
  rw [dist_eq_of_zmod_lem_3 S hA hC hA' hC' hE s]
  have h1 := le_of_nnreal_lem_75 hA hA' (by positivity) (fun m μ hμ => (card_le_of_zmod_nnreal_lem_9 hac h_step_51276 aux_sym_446 m hμ).1)
  have h2 := le_of_nnreal_lem_75 hC hC' (by positivity) (fun m μ hμ => (card_le_of_zmod_nnreal_lem_9 hac h_step_51276 aux_sym_446 m hμ).2)
  nlinarith

end aux_sym_9833.AuxNs6085
