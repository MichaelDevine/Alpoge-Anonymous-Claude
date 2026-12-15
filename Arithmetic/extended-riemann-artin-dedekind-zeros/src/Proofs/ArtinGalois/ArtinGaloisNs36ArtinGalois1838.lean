module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.WittSubspaceNs810ZmodEq1140

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ}
  (R : ArtinGaloisNs36 w sc c B)

theorem artin_galois_prop_lem_1838 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c)
    (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q}
    {X' : towerBound → convexMeasureDef_696 w.D q'} {Δ : Type} [Fintype Δ] {Z : towerBound → Δ} (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (hX' : MatrixLinearNs1134 X')
    (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0} (convex_measure_prop_lem_1812 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (inf_place_fld_8 : Δ → 𝓞 L)
    (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X' o ≠ ε * w.artinGaloisDef_1058 1 X o + inf_place_fld_8 (Z o)) ≤ sc.τ / 8) :
    dist (R.matrix_linear_exists_lem_470 a q' X' ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (R.matrix_linear_exists_lem_470 a q X ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  classical
  obtain ⟨hX, -, h_step_hyp_46642⟩ := convex_measure_iff_lem_102.1 hXZ
  have IsConvexMeasureExistsPred82 : Loc Z := h_step_hyp_46642.2.1
  obtain ⟨hm1, hmn, g, ⟨-, -, h_step_hyp_55688, prop_fld_2202⟩, -, h_mem_hyp_1824⟩ := id ha
  have hn : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ (CoreArithmeticNs3364.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans prop_fld_2202
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 (CoreArithmeticNs3364.depth sc m).ω := h_step_hyp_55688.2.1
  have hν : (Fintype.card Unit : ℝ) ≤ sc.T := by
    simp only [Fintype.card_unit, Nat.cast_one]; linarith [sc.artin_galois_le_lem_1846]
  have hx' := R.prop_fld_2346 (ν := Unit) m (fun _ => a) (fun _ => q') (fun _ => X') (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq') (fun _ => hX') (fun _ => le_rfl)
  have hx := R.prop_fld_2346 (ν := Unit) m (fun _ => a) (fun _ => q) (fun _ => X) (fun _ => 1) hν
    (fun _ => ha) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)
  have key := WittSubspaceNs810.artin_galois_prop_lem_2214 w h_card_hyp_30 core_arithmetic_prop_lem_2620
    (fun i => by rw [hn]; simpa using (h_mem_hyp_1824 i.2).1) hs (fun i μ => by simpa using convex_measure_prop_lem_1812 i.2 0 μ) hx' hx IsConvexMeasureExistsPred82 hH
    (fun _ => ε) (fun _ => hε) (fun _ => inf_place_fld_8) (fun _ => h) (fun P hP => by
      have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
      obtain ⟨hb, h_eq_hyp_1520⟩ := WittSubspaceNs810.card_le_of_prime_lem_30 w hc ha hq hP
      have h_step_hyp_52740 : (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q := by rw [hn]; exact h_eq_hyp_1520
      have hb' : (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) / q ≤ 7 / 8 * sc.τ := by
        rw [hn]; exact hb
      obtain ⟨E₀, h_step_hyp_40588, h_step_hyp_32182⟩ := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1880.card_zmod_eq_of_prime_lem_4 w hSp _ h_step_hyp_52740 hX IsConvexMeasureExistsPred82 h_step_hyp_46642
      exact ⟨E₀, ⟨h_step_hyp_40588.1, fun α σ => (h_step_hyp_40588.2 α σ).trans hb'⟩, h_step_hyp_32182⟩)
  simp only [Finset.univ_unique, convex_measure_mem_lem_64, one_smul] at key
  exact key

theorem convex_measure_le_of_abs_zmod_lem {m q q' : ℕ} [NeZero q] [NeZero q'] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q} {X' : towerBound → convexMeasureDef_696 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : towerBound → Δ} (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (hX' : MatrixLinearNs1134 X') (hH : H Z ≤ sc.T ^ 2) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (inf_place_fld_8 : Δ → 𝓞 L)
    (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X' o ≠ ε * w.artinGaloisDef_1058 1 X o + inf_place_fld_8 (Z o)) ≤ sc.τ / 8) :
    dist (R.matrix_linear_exists_lem_470 a q' X' ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) (R.matrix_linear_exists_lem_470 a q X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨-, -, g, -, -, h_mem_hyp_1824⟩ := id ha
  have key := artin_galois_prop_lem_1838 R hc ha hq hq' hXZ hX' hH (s := 1) (fun τ k μ => (h_mem_hyp_1824 τ).2.2 k μ) le_rfl
    ε hε inf_place_fld_8 h
  simpa only [one_smul] using key

theorem artin_galois_prop_lem_2688 {m q q' : ℕ} [NeZero q] [NeZero q'] {a : ConvexMeasureNs884 L} (hc : 1 ≤ c) (ha : ArtinGaloisNs2378 w sc c B m a)
    (hq : ConvexMeasureNs1540 w sc m q) (hq' : ConvexMeasureNs1540 w sc m q') {X : towerBound → convexMeasureDef_696 w.D q} {X' : towerBound → convexMeasureDef_696 w.D q'} {Δ : Type}
    [Fintype Δ] {Z : towerBound → Δ} (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X Z)) (hX' : MatrixLinearNs1134 X') (hH : H Z ≤ sc.T ^ 2) {s : ℝ≥0}
    (convex_measure_prop_lem_1812 : ∀ τ k μ, a τ k μ ≤ s) (hs : s ≤ 1) (ε : 𝓞 L)
    (hε : ε = 1 ∨ ε = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε = k) (inf_place_fld_8 : Δ → 𝓞 L)
    (h : card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 X' o ≠ ε * w.artinGaloisDef_1058 1 X o + inf_place_fld_8 (Z o)) ≤ sc.τ / 8) :
    dist (R.matrix_linear_exists_lem_470 a q' X' ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (R.matrix_linear_exists_lem_470 a q X ⊞₂ s • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ 3 * (sc.e * sc.T ^ 2) := by
  have key := artin_galois_prop_lem_1838 R hc ha hq hq' hXZ hX' hH convex_measure_prop_lem_1812 hs ε hε inf_place_fld_8 h
  have h0 : 0 ≤ sc.e * sc.T ^ 2 := mul_nonneg sc.polynomial_rings_lt_lem_40.le (sq_nonneg _)
  linarith

theorem artin_galois_prop_of_card_lem_66 {ν : Type} [Fintype ν] [DecidableEq ν] {m : ℕ} {q q' : ν → ℕ} [∀ i, NeZero (q i)]
    [∀ i, NeZero (q' i)] {a : ν → ConvexMeasureNs884 L} (hν : (Fintype.card ν : ℝ) ≤ sc.T) (hc : 1 ≤ c) (ha : ∀ i, ArtinGaloisNs2378 w sc c B m (a i))
    (hq : ∀ i, ConvexMeasureNs1540 w sc m (q i)) (hq' : ∀ i, ConvexMeasureNs1540 w sc m (q' i)) {X : ∀ i, towerBound → convexMeasureDef_696 w.D (q i)}
    {X' : ∀ i, towerBound → convexMeasureDef_696 w.D (q' i)} {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (hXZ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o i => X i o) Z)) (hX' : ∀ i, MatrixLinearNs1134 (X' i)) (hH : H Z ≤ sc.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sc.lo ∧ ε i = k) (inf_place_fld_8 : ν → Δ → 𝓞 L)
    (h : ∀ i, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (X' i) o ≠ ε i * w.artinGaloisDef_1058 1 (X i) o + inf_place_fld_8 i (Z o)) ≤ sc.τ / 8) :
    dist ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q' i) (X' i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z)
      ((core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sc.e * sc.T ^ 2 := by
  obtain ⟨h_step_hyp_25760, -, h_step_hyp_46642⟩ := convex_measure_iff_lem_102.1 hXZ
  have IsConvexMeasureExistsPred82 : Loc Z := h_step_hyp_46642.2.1
  have hX : ∀ i, MatrixLinearNs1134 (X i) := (convex_measure_iff_lem_316.1 h_step_hyp_25760).1
  rcases isEmpty_or_nonempty ν with h_lt_hyp_468 | ⟨⟨i₀⟩⟩
  · have hb : (core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q' i) (X' i)) =
        core_arithmetic_prop_lem_1546 Finset.univ fun i => R.matrix_linear_exists_lem_470 (a i) (q i) (X i) := convex_measure_eq_lem_5068 fun i _ => isEmptyElim i
    rw [hb, dist_self]
    exact mul_nonneg sc.polynomial_rings_lt_lem_40.le (sq_nonneg _)
  obtain ⟨hm1, hmn, g, ⟨-, -, h_step_hyp_55688, prop_fld_2202⟩, -, -⟩ := id (ha i₀)
  have hn : (CoreArithmeticNs3364.depth sc m).n = m := CoreArithmeticNs3364.artin_galois_eq_lem_5298 hm1 hmn
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans w.finrank_card_le_lem_22
  have h_card_hyp_30 : w.artinGaloisDef_1328 ≤ (CoreArithmeticNs3364.depth sc m).T := (le_self_pow₀ hc1 (by norm_num)).trans prop_fld_2202
  have core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 (CoreArithmeticNs3364.depth sc m).ω := h_step_hyp_55688.2.1
  have hx' := R.prop_fld_2346 m a q' X' (fun _ => 1) hν ha hq' hX' (fun _ => le_rfl)
  have hx := R.prop_fld_2346 m a q X (fun _ => 1) hν ha hq hX (fun _ => le_rfl)
  have key := WittSubspaceNs810.artin_galois_prop_lem_2214 w h_card_hyp_30 core_arithmetic_prop_lem_2620 (ϱ := 1)
    (fun i => by
      obtain ⟨-, -, g', -, -, h_mem_hyp_1824⟩ := id (ha i.1)
      rw [hn]; simpa using (h_mem_hyp_1824 i.2).1) le_rfl
    (fun i μ => by
      obtain ⟨-, -, g', -, -, h_mem_hyp_1824⟩ := id (ha i.1)
      simpa using (h_mem_hyp_1824 i.2).2.2 0 μ) hx' hx IsConvexMeasureExistsPred82 hH ε hε inf_place_fld_8 h
    (fun P hP => by
      have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
      have h_step_hyp_52740 : ∀ α, (P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n ≤ q α := fun α => by
        rw [hn]; exact (WittSubspaceNs810.card_le_of_prime_lem_30 w hc (ha α) (hq α) hP).2
      have hb' : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ (CoreArithmeticNs3364.depth sc m).n : ℕ) / q α ≤ 7 / 8 * sc.τ :=
        fun α => by rw [hn]; exact (WittSubspaceNs810.card_le_of_prime_lem_30 w hc (ha α) (hq α) hP).1
      exact WittSubspaceNs810.zmod_prop_of_prime_card_lem w hSp _ h_step_hyp_52740 h_step_hyp_25760 IsConvexMeasureExistsPred82 h_step_hyp_46642 hb')
  simp only [one_smul] at key
  exact key

end ArtinDedekindLSeries.ArtinGaloisNs36
