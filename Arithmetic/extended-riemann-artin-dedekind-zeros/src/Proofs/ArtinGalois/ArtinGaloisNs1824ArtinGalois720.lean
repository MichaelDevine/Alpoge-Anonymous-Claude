module

public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs3010
public import Proofs.ArtinGalois.CoreArithmeticNs3528CoreArithmeticLt

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {matrixDef_284 : ℕ} {B : ℝ}

def artinGaloisDef_720 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)]
    (v : ℕ → towerBound → 𝓞 L) (h : ℕ) : w.W.M.F :=
  core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j =>
    if j < h then ℛ.matrix_linear_exists_lem_470 (a (G.n - j)) (G.CoreArithmeticNs3984 j) (G.X j) else ℛ.matrix_linear_exists_lem_470 (a (G.n - j)) (matrix_linear_eq_lem_11738 j) fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o)

def zmodDef_248 (w : CombinatoricsGraphNs232 L) (c' : ℤ) {q : ℕ} (ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D q) : towerBound → 𝓞 L := fun o => (c' : 𝓞 L) * w.artinGaloisDef_1058 1 ComplexAnalyticNs166 o

def artinGaloisDef_242 (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) {g : CoreArithmeticNs2422} {n R : ℕ} {convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)} {ϑ : ℝ}
    (C : ArtinGaloisNs3010 g n R convexMeasureDef_462 ϑ) (k : ℕ) : Option (Fin k ⊕ Fin (G.n - k)) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 :=
  fun i => C.convex_measure_ne_zero_lem_166 (G.n - G.absDef_46 k i.1) i.2

def artinGaloisDef_222 (w : CombinatoricsGraphNs232 L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (c' : ℤ) {q : ℕ} (ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D q) :
    ℕ → towerBound → 𝓞 L :=
  fun j => if j = G.n then w.artinGaloisDef_1058 1 ComplexAnalyticNs166 else G.small (zmodDef_248 w c' ComplexAnalyticNs166) j

theorem artin_galois_eq_lem_4112 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ)
    [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] (v : ℕ → towerBound → 𝓞 L) :
    artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v 0 = core_arithmetic_prop_lem_1546 (Finset.range G.n) fun j =>
      ℛ.matrix_linear_exists_lem_470 (a (G.n - j)) (matrix_linear_eq_lem_11738 j) fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (matrix_linear_eq_lem_11738 j) (v j o) := by
  simp only [artinGaloisDef_720, Nat.not_lt_zero, if_false]

theorem artin_galois_eq_lem_400 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) :
    artinGaloisDef_720 ℛ G a G.M G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 = artinGaloisDef_1390 ℛ G a := by
  rw [artin_galois_eq_lem_4112]
  rfl

theorem artin_galois_eq_lem_5242 (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ)
    [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] (v : ℕ → towerBound → 𝓞 L) : artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v G.n = artinGaloisDef_1188 ℛ G a := by
  unfold artinGaloisDef_720 artinGaloisDef_1188 core_arithmetic_prop_lem_1546
  rw [List.map_congr_left fun j hj => if_pos (Finset.mem_range.mp (Finset.mem_toList.mp hj))]

theorem artin_galois_le_lem_458 {cp : ArtinGaloisStruct10 w.toExt} {p₀ : CoreArithmeticNs226 L} (S : ConvexMeasureIncNs w.toConvexMeasureReductionNs cp p₀) (β : ℝ≥0) (ℛ : ArtinGaloisNs36 w sc matrixDef_284 B)
    (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (a : ℕ → ConvexMeasureNs884 L) (matrix_linear_eq_lem_11738 : ℕ → ℕ) [∀ j, NeZero (matrix_linear_eq_lem_11738 j)] (v : ℕ → towerBound → 𝓞 L) (ε : ℝ)
    (core_arithmetic_exists_lem_630 : ∀ k < G.n, dist (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v (k + 1))) (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v k)) ≤ ε) :
    dist (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v 0)) (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v G.n)) ≤ G.n * ε := by
  calc dist (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v 0)) (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v G.n))
      ≤ ∑ k ∈ Finset.range G.n, dist (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v k)) (S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v (k + 1))) :=
        dist_le_range_sum_dist (fun k => S.nu_2 (β • artinGaloisDef_720 ℛ G a matrix_linear_eq_lem_11738 v k)) G.n
    _ ≤ ∑ _k ∈ Finset.range G.n, ε :=
        Finset.sum_le_sum fun k hk => by rw [dist_comm]; exact core_arithmetic_exists_lem_630 k (Finset.mem_range.mp hk)
    _ = G.n * ε := by simp

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
