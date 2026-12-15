module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSumLePart6
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceEq
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixDetEq
public import Proofs.MatrixLinear.CombinatoricsGraphNs618LogLe1368

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

namespace ConvexMeasureReductionNs
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem artin_galois_eq_lem_6704 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogCoprimeSumLePred2 artinGaloisDef_1328 := by
  obtain ⟨c₀, hc₀⟩ := ArtinGaloisNs2854.log_sum_le_lem_108 h
  have hc0 : 0 ≤ max c₀ 0 := le_max_right _ _
  refine ⟨3 * max c₀ 0, fun artinGaloisDef_1328 prop_fld_2202 => ?_⟩
  have base : ∀ {k : ℕ} (E : h.ArtinGaloisNs1830 k), E.MatrixLinearNs2764 (0, 1) → h.height_2 (E.convex_measure_eq_lem_120 (0, 1)) ≤
      ∑ v, h.height_2 (E.z v) + max c₀ 0 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := by
    intro k E hE
    have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
    have hl : 0 ≤ Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := Real.log_nonneg (by nlinarith [E.PolynomialRingsNs1248.cast_nonneg (α := ℝ)])
    have := hc₀ E hE
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left c₀ 0) (sq_nonneg (E.PolynomialRingsNs1248 : ℝ))) hl
    linarith
  intro k E
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have h_eq_hyp_1778 : (0 : ℝ) ≤ E.PolynomialRingsNs1248 := E.PolynomialRingsNs1248.cast_nonneg
  have hsq : (0 : ℝ) ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 := sq_nonneg _
  refine ⟨fun s hs => ⟨ArtinGaloisNs2854.witt_subspace_eq_lem_3204 h E hs, ?_⟩, fun p hp hoff => ⟨ArtinGaloisNs2854.witt_subspace_eq_lem_3204 h E hoff, ?_⟩⟩
  ·
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![1, s; 0, 1] with h_step_hyp_14522
    have hγ : γ.det = 1 := by simp [γ, Matrix.det_fin_two_of]
    set hs' := NumberField.house (s : L)
    have hs0 : 0 ≤ hs' := NumberField.house_nonneg _
    have e1 : NumberField.house (1 : L) = 1 := by simpa using NumberField.house_intCast (K := L) 1
    have e0 : NumberField.house (0 : L) = 0 := by simpa using NumberField.house_intCast (K := L) 0
    have h_step_hyp_38878 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ 1 + hs' := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [γ, hs', e1, e0] <;> linarith
    have h_step_hyp_1538 : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (1 + hs') := by
      intro v i j
      have e : (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) = ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.submoduleZmodDef_2 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_step_hyp_38878 0 j
      have g2 := h_step_hyp_38878 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have polynomial_rings_not_lem_24 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L)
      have log_sum_prod_exists_lem := NumberField.house_nonneg ((E.submoduleZmodDef_2 v i 1 : 𝓞 L) : L)
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 polynomial_rings_not_lem_24 (by linarith)]
    set H' := ⌈2 * (E.H : ℝ) * (1 + hs')⌉₊
    have h_lt_hyp_1868 : 0 < H' := Nat.lt_ceil.mpr (by push_cast; positivity)
    have hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_step_hyp_1538 v i j).trans (Nat.le_ceil _)
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((s : L), 1) := by simp [γ]
    have h_step_hyp_20590 : E.MatrixLinearNs2764 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hs
    have key := base (ArtinGaloisNs2854.move h E γ hγ H' h_lt_hyp_1868 hb) (ArtinGaloisNs2854.combinatorics_graph_eq_lem_1886 E γ hγ H' h_lt_hyp_1868 hb h_step_hyp_20590)
    rw [ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_12 E γ hγ H' h_lt_hyp_1868 hb h_step_hyp_20590, hcol, ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_10, ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem,
      ArtinGaloisNs2854.convex_measure_eq_lem_2322] at key
    have diff_on_diff_exists_lem_8 := ArtinGaloisNs2854.log_le_lem_1368 (H' := (H' : ℝ)) (b := (E.PolynomialRingsNs1248 : ℝ) + 1) hH hs0
      (by linarith) (by have := Nat.ceil_lt_add_one (a := 2 * (E.H : ℝ) * (1 + hs')) (by positivity); linarith)
      (by exact_mod_cast h_lt_hyp_1868)
    have hl : 0 ≤ Real.log (2 * ((E.H : ℝ) + hs') * ((E.PolynomialRingsNs1248 : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have t1 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg hc0 hsq)
    have t2 : 3 * max c₀ 0 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.PolynomialRingsNs1248 : ℝ) + 1)) ≤
        artinGaloisDef_1328 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * ((E.H : ℝ) + hs') * ((E.PolynomialRingsNs1248 : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prop_fld_2202 hsq) hl
    nlinarith
  ·
    obtain ⟨h_step_hyp_13508, matrix_linear_le_lem_662, h_step_hyp_13094, diff_det_eq_of_matrix_lem_6, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := ArtinGaloisNs2854.matrix_det_le_of_coprime_lem hp
    set M : ℕ := max p.1.natAbs p.2.natAbs
    have hM1 : 1 ≤ M := by
      by_contra hM
      push_neg at hM
      have ha : p.1 = 0 := by omega
      have polynomial_rings_eq_lem_496 : p.2 = 0 := by omega
      rw [ha, polynomial_rings_eq_lem_496] at hp
      exact not_isCoprime_zero_zero hp
    set γ : Matrix (Fin 2) (Fin 2) (𝓞 L) := h_step_hyp_13508.map (Int.castRingHom (𝓞 L))
    have hγ : γ.det = 1 := by
      rw [show γ = (Int.castRingHom (𝓞 L)).mapMatrix h_step_hyp_13508 from rfl, ← RingHom.map_det, diff_det_eq_of_matrix_lem_6, map_one]
    have h_step_hyp_38878 : ∀ i j, NumberField.house ((γ i j : 𝓞 L) : L) ≤ (M : ℝ) + 1 := by
      intro i j
      have := supp_coeff_le_of_mvpoly_poly_lem_80 i j
      have e : ((γ i j : 𝓞 L) : L) = ((h_step_hyp_13508 i j : ℤ) : L) := by simp [γ]
      rw [e, NumberField.house_intCast]
      exact_mod_cast this
    have h_step_hyp_1538 : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ 2 * E.H * (M + 1) := by
      intro v i j
      have e : (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) = ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L) * ((γ 0 j : 𝓞 L) : L) +
          ((E.submoduleZmodDef_2 v i 1 : 𝓞 L) : L) * ((γ 1 j : 𝓞 L) : L) := by
        rw [Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
      rw [e]
      refine (NumberField.house_add_le _ _).trans ?_
      refine (add_le_add (NumberField.house_mul_le _ _) (NumberField.house_mul_le _ _)).trans ?_
      have h1 := E.bound v i 0
      have h2 := E.bound v i 1
      have g1 := h_step_hyp_38878 0 j
      have g2 := h_step_hyp_38878 1 j
      have n1 := NumberField.house_nonneg ((γ 0 j : 𝓞 L) : L)
      have polynomial_rings_not_lem_24 := NumberField.house_nonneg ((γ 1 j : 𝓞 L) : L)
      have m1 := NumberField.house_nonneg ((E.submoduleZmodDef_2 v i 0 : 𝓞 L) : L)
      have prop_fld_1538 : (0 : ℝ) ≤ M := M.cast_nonneg
      nlinarith [mul_le_mul h1 g1 n1 (by linarith), mul_le_mul h2 g2 polynomial_rings_not_lem_24 (by linarith)]
    set H' : ℕ := 2 * E.H * (M + 1)
    have h_lt_hyp_1868 : 1 ≤ H' := by
      have := E.one_le
      simp only [H']; nlinarith
    have hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H' :=
      fun v i j => (h_step_hyp_1538 v i j).trans (by simp [H'])
    have hcol : (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) = ((p.1 : L), (p.2 : L)) := by
      simp [γ, matrix_linear_le_lem_662, h_step_hyp_13094]
    have h_step_hyp_20590 : E.MatrixLinearNs2764 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by rw [hcol]; exact hoff
    have key := base (ArtinGaloisNs2854.move h E γ hγ H' h_lt_hyp_1868 hb) (ArtinGaloisNs2854.combinatorics_graph_eq_lem_1886 E γ hγ H' h_lt_hyp_1868 hb h_step_hyp_20590)
    rw [ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_12 E γ hγ H' h_lt_hyp_1868 hb h_step_hyp_20590, hcol, ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem_10, ArtinGaloisNs2854.artin_galois_eq_of_matrix_det_lem,
      ArtinGaloisNs2854.convex_measure_eq_lem_2322] at key
    have h_le_hyp_13224 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have diff_on_diff_exists_lem_8 := ArtinGaloisNs2854.log_le_lem_652 (b := (E.PolynomialRingsNs1248 : ℝ) + 1) hH h_le_hyp_13224 (by linarith)
    have h_eq_hyp_7622 : PlacedTensorLiouville.ht p = Real.log M := by simp [PlacedTensorLiouville.ht, M]
    have hcast : ((H' : ℕ) : ℝ) = 2 * (E.H : ℝ) * ((M : ℝ) + 1) := by simp [H']
    rw [hcast] at key
    have hl : 0 ≤ Real.log (2 * (E.H : ℝ) * ((E.PolynomialRingsNs1248 : ℝ) + 1)) + Real.log M :=
      add_nonneg (Real.log_nonneg (by nlinarith)) (Real.log_nonneg h_le_hyp_13224)
    have t1 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg hc0 hsq)
    have t2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right prop_fld_2202 hsq) hl
    rw [h_eq_hyp_7622]
    nlinarith

theorem artin_galois_eq_lem_1936 : ∃ c : ℝ, ∀ artinGaloisDef_1328 ≥ c, h.IsLogSumLePred artinGaloisDef_1328 :=
  ArtinGaloisNs2854.artin_galois_eq_lem_1936 h

end ConvexMeasureReductionNs

end AnalyticZeroFree.Field
