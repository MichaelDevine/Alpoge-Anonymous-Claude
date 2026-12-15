module

public import Proofs.WittSubspace.CoreArithmeticNs1810Matrix852
public import Proofs.WittSubspace.WittSubspaceNs428DetNeZero
public import Proofs.WittSubspace.WittSubspaceNs428PolyLePrime

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix Polynomial

namespace WittSubspaceNs1028

variable {A : MatrixLinearNs110} {k : ℕ} (F : WittSubspaceNs1028 A k)

def IsPolyPadicValPrimeExistsPred (ℓ : Nat.Primes) (𝔟 : MatrixLinearNs1896 A.M) (b i : ℕ) : (A.pl ℓ).T.Sub (Fin b × Fin k) :=
  CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => (A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b)).map (matrixCoeffDef_6 (((F.polyProdDef_6 v).comp (Polynomial.X + Polynomial.C (F.node v))) ^ i) b b)

theorem padic_val_sum_le_of_prime_lem_2 (ℓ : Nat.Primes) {𝔟 : MatrixLinearNs1896 A.M} (h_eq_hyp_258 : 𝔟.ConvexMeasureNs128) {b i : ℕ} (hb : 1 ≤ b) (matrix_linear_eq_lem_7622 : b ≤ i)
    (hi : i ≤ 2 * F.MatrixLinearNs1918) {ε : ℝ} (hε : 0 < ε) : ∃ e : ℕ,
      ENNReal.ofReal (𝔟.artinGaloisDef_56 * (i * b - (b : ℝ) ^ 2 / 2) * ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ)) ≤
        (A.pl ℓ).T.rel ((A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e)).map (F.matrixDef_334 b e)) (F.IsPolyPadicValPrimeExistsPred ℓ 𝔟 b i) +
          ENNReal.ofReal (∑ v, F.padicValMatrixPrimeDef ℓ v * AnalyticZeroFree.nat_deg_exists_lem ℓ 𝔟 (F.node v : ZMod ℓ) b) + ENNReal.ofReal ε := by
  obtain ⟨e, he⟩ := WittSubspaceNs428.poly_le_of_prime_lem_2 F ℓ h_eq_hyp_258 hb matrix_linear_eq_lem_7622 hi hε
  refine ⟨e, ?_⟩
  have hU := WittSubspaceNs428.poly_padic_val_eq_of_prime_lem F ℓ 𝔟 b i
  have h_eq_hyp_6180 := CoreArithmeticNs3730.convex_measure_le_lem_2974 (A.pl ℓ).T.toCoreArithmeticNs3730
    (CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun v => A.IsPolynomialRingsExistsPred102 ℓ (𝔟.mvpoly_poly_ideal_eq_zero_lem_10 (F.E.g v) b))
    ((A.IsPolynomialRingsExistsPred102 ℓ (𝔟.b e)).map (F.matrixDef_334 b e) ⊔ F.IsPolyPadicValPrimeExistsPred ℓ 𝔟 b i) (F.IsPolyPadicValPrimeExistsPred ℓ 𝔟 b i)
  rw [CoreArithmeticNs3730.matrix_linear_eq_lem_12718] at h_eq_hyp_6180
  unfold IsPolyPadicValPrimeExistsPred at h_eq_hyp_6180 ⊢
  rw [hU] at h_eq_hyp_6180
  set s : ℝ := ∑ v, (padicValInt ℓ (F.matrix_linear_eq_lem_10600 v) : ℝ) with hs
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun v _ => Nat.cast_nonneg _
  have h_eq_hyp_3234 : (b : ℝ) ≤ i := by exact_mod_cast matrix_linear_eq_lem_7622
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hq : 0 ≤ (i * b - (b : ℝ) ^ 2 / 2) := by nlinarith
  rcases lt_or_ge 𝔟.artinGaloisDef_56 0 with hr | hr
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hr.le hq) hs0)]
    exact zero_le
  · have hy : 0 ≤ 𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * s := by positivity
    have hx : 0 ≤ 𝔟.artinGaloisDef_56 * (i * b - (b : ℝ) ^ 2 / 2) * s := by positivity
    have hsum : 𝔟.artinGaloisDef_56 * (i * b) * s = 𝔟.artinGaloisDef_56 * (i * b - (b : ℝ) ^ 2 / 2) * s + 𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * s := by
      ring
    rw [hsum, ENNReal.ofReal_add hx hy] at h_eq_hyp_6180
    have h2 := h_eq_hyp_6180.trans (add_le_add he le_rfl)
    have hfin : ENNReal.ofReal (𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * s) ≠ ⊤ := ENNReal.ofReal_ne_top
    refine (ENNReal.add_le_add_iff_right hfin).1 ?_
    calc ENNReal.ofReal (𝔟.artinGaloisDef_56 * (i * b - (b : ℝ) ^ 2 / 2) * s) + ENNReal.ofReal (𝔟.artinGaloisDef_56 * ((b : ℝ) ^ 2 / 2) * s)
        ≤ _ := h2
      _ = _ := by ring

end WittSubspaceNs1028

end ArtinDedekindLSeries.CoreArithmeticNs1810
