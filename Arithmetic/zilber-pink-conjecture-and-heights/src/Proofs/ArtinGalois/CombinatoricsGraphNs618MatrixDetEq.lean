module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumEq816Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370
namespace ArtinGaloisNs2854
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L)

theorem matrix_det_eq_lem_190 (t : Matrix (Fin 2) (Fin 2) (𝓞 L)) :
    (toF t : Matrix (Fin 2) (Fin 2) L).det = ((t.det : 𝓞 L) : L) := by
  rw [toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det]

theorem artin_galois_ne_lem_170 {a0 a1 matrix_linear_eq_lem_4104 mvpoly_poly_eq_lem_1986 h_le_hyp_2986 h_step_hyp_62632 matrix_linear_le_lem_1420 core_arithmetic_eq_lem_17624 : L} (hc : h_le_hyp_2986 * core_arithmetic_eq_lem_17624 - h_step_hyp_62632 * matrix_linear_le_lem_1420 = 1)
    (hab : a0 * mvpoly_poly_eq_lem_1986 ≠ a1 * matrix_linear_eq_lem_4104) :
    (a0 * h_le_hyp_2986 + a1 * matrix_linear_le_lem_1420) * (matrix_linear_eq_lem_4104 * h_step_hyp_62632 + mvpoly_poly_eq_lem_1986 * core_arithmetic_eq_lem_17624) ≠ (a0 * h_step_hyp_62632 + a1 * core_arithmetic_eq_lem_17624) * (matrix_linear_eq_lem_4104 * h_le_hyp_2986 + mvpoly_poly_eq_lem_1986 * matrix_linear_le_lem_1420) := by
  intro hq
  apply hab
  linear_combination hq + (a1 * matrix_linear_eq_lem_4104 - a0 * mvpoly_poly_eq_lem_1986) * hc

def move {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ) (h_lt_hyp_1960 : 1 ≤ H')
    (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H') : h.ArtinGaloisNs1830 k where
  g v := toF (E.submoduleZmodDef_2 v * γ)
  det v := by
    rw [matrix_det_eq_lem_190, Matrix.det_mul, E.one, hγ, mul_one]
    exact one_ne_zero
  IsMatrixLePred24 := by
    intro v w hvw
    have h1 := E.IsMatrixLePred24 hvw
    have hc : (toF γ : Matrix (Fin 2) (Fin 2) L).det = 1 := by
      rw [matrix_det_eq_lem_190, hγ]; rfl
    rw [Matrix.det_fin_two] at hc
    simp only [E.cast] at h1
    simp only [toF, Matrix.map_mul] at h1 hc ⊢
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    exact artin_galois_ne_lem_170 hc h1
  z := E.z
  R := E.R
  int := E.int
  submoduleZmodDef_2 v := E.submoduleZmodDef_2 v * γ
  cast _ := rfl
  one v := by rw [Matrix.det_mul, E.one, hγ, one_mul]
  fin := E.fin
  H := H'
  one_le := h_lt_hyp_1960
  bound := hb

variable {h}

theorem artin_galois_eq_of_matrix_det_lem {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_lt_hyp_1960 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_lt_hyp_1960 hb).PolynomialRingsNs1248 = E.PolynomialRingsNs1248 := rfl

theorem artin_galois_eq_of_matrix_det_lem_10 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_lt_hyp_1960 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_lt_hyp_1960 hb).z = E.z := rfl

theorem convex_measure_eq_lem_2322 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_lt_hyp_1960 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H') :
    (move h E γ hγ H' h_lt_hyp_1960 hb).H = H' := rfl

theorem combinatorics_graph_eq_lem_1886 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_lt_hyp_1960 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.MatrixLinearNs2764 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) : (move h E γ hγ H' h_lt_hyp_1960 hb).MatrixLinearNs2764 (0, 1) := by
  refine ⟨by simp, fun v => ?_⟩
  have h2 := hp.2 v
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, E.cast] at h2
  simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, move, toF, Matrix.map_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_zero, zero_add,
    mul_one]
  simpa [Matrix.map_apply] using h2

theorem artin_galois_eq_of_matrix_det_lem_12 {k : ℕ} (E : h.ArtinGaloisNs1830 k) (γ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hγ : γ.det = 1) (H' : ℕ)
    (h_lt_hyp_1960 : 1 ≤ H') (hb : ∀ v i j, NumberField.house (((E.submoduleZmodDef_2 v * γ) i j : 𝓞 L) : L) ≤ H')
    (hp : E.MatrixLinearNs2764 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L))) :
    (move h E γ hγ H' h_lt_hyp_1960 hb).convex_measure_eq_lem_120 (0, 1) = E.convex_measure_eq_lem_120 (((γ 0 1 : 𝓞 L) : L), ((γ 1 1 : 𝓞 L) : L)) := by
  have hoff := combinatorics_graph_eq_lem_1886 E γ hγ H' h_lt_hyp_1960 hb hp
  rw [← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hoff, ← ConvexMeasureNs2026.Data2.convex_measure_ne_zero_lem_170 _ hp]
  have diff_det_eq_of_matrix_lem_6 : (toF γ : Matrix (Fin 2) (Fin 2) L).det ≠ 0 := by
    rw [matrix_det_eq_lem_190, hγ]; exact one_ne_zero
  rw [ConvexMeasureNs2026.convex_measure_eq_of_matrix_det_lem_16 E.toData2 (move h E γ hγ H' h_lt_hyp_1960 hb).toData2 (toF γ) diff_det_eq_of_matrix_lem_6
    (fun v => by simp only [move, E.cast, toF, Matrix.map_mul]) rfl]
  simp [toF, Matrix.map_apply]

end ArtinGaloisNs2854
end AnalyticZeroFree.Field
