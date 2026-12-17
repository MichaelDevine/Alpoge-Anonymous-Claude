module

public import Proofs.Measure.MeasurableMeasureIntegrableEq55
public import Proofs.Measure.MeasurePolyDetEqZero2
public import Proofs.Measure.MeasurePolyMatrixEq20
public import Proofs.Measure.MeasureIntegrableIntegralEq64
public import Proofs.Measure.MeasurePolyMatrixEq22
public import Proofs.Measure.MeasureMatrixEventuallyMem2
public import Proofs.Measure.MeasurableMeasureIntegrable89
public import Proofs.Matrix.MatrixEnnrealEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_10033

theorem eq_of_matrix_lem_107 {R : Type} [CommRing R] {M : aux_sym_3844.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι R) (A : M.Sub ι) (B : M.Sub κ) :
    aux_sym_3844.aux_sym_6360 (A ⊓ B.aux_sym_254 t) = aux_sym_3844.aux_sym_6360 A - aux_sym_3844.aux_sym_6360 (A.map t) + aux_sym_3844.aux_sym_6360 (A.map t ⊓ B) := by
  have h1 := aux_sym_3844.eq_of_matrix_lem_354 t (A ⊓ B.aux_sym_254 t)
  have h2 := aux_sym_3844.eq_of_matrix_lem_354 t A
  rw [AuxStruct26.Sub.eq_of_matrix_lem_378] at h1
  have h3 : A ⊓ B.aux_sym_254 t ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ = A ⊓ AuxStruct26.Sub.aux_sym_254 t ⊥ := by
    rw [inf_assoc, inf_eq_right.2 (AuxStruct26.Sub.aux_lem_427 t bot_le)]
  rw [h3] at h1
  linarith

theorem aux_eq_lem_13385 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) (h : 𝔟.AuxNs586) (p : K × K) :
    (AuxNs768.auxDef_9313 𝔟 h).aux_sym_347 p = aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 p) := by
  apply aux_sym_6440.ext
  funext a
  simp only [AuxStruct209.aux_sym_347, AuxNs639.aux_sym_1662, aux_sym_6440.aux_sym_4019, AuxNs768.auxDef_9313]
  split_ifs <;> simp [AuxNs4727.aux_eq_lem_3140]

theorem le_of_matrix_det_lem_23 {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {𝔟 : AuxNs4727 M} (h : 𝔟.AuxNs586)
    {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : AuxNs2652 z R) :
    𝔟.matrixDef_241 g z R ≤ aux_sym_6129 (aux_sym_6440.aux_sym_294 (𝔟.aux_sym_347 (-g 0 1, g 0 0))) z := by
  have hb := (aux_le_lem_914 hg (AuxNs768.auxDef_9313 𝔟 h) z R hz).2
  rw [aux_eq_lem_13385, aux_sym_876] at hb
  have hc : (AuxNs768.auxDef_9313 𝔟 h).matrixDef_241 g z R = 𝔟.matrixDef_241 g z R := by
    unfold AuxStruct209.matrixDef_241
    have hae : (fun a : ℝ => ((AuxNs768.auxDef_9313 𝔟 h).step a).matrixDef_241 g z R - if a < 0 then z.aux_sym_181 else 0)
        =ᵐ[MeasureTheory.volume] (Set.Ioc (0 : ℝ) 1).indicator fun _ => 𝔟.matrixDef_241 g z R := by
      have h0 : ∀ᵐ a : ℝ ∂MeasureTheory.volume, a ≠ 0 :=
        MeasureTheory.compl_mem_ae_iff.2 (MeasureTheory.measure_singleton 0)
      filter_upwards [h0] with a ha
      simp only [AuxNs768.auxDef_9313, Set.indicator, Set.mem_Ioc]
      rcases lt_or_gt_of_ne ha with ha | ha
      · simp only [ha.le, ha, if_true, not_lt.2 ha.le, false_and, if_false]
        rw [AuxNs784.eq_of_matrix_det_lem_94 hg hz, aux_sym_6440.aux_eq_lem_4633]; ring
      · by_cases h1 : a ≤ 1
        · simp [not_le.2 ha, not_lt.2 ha.le, h1, ha]
        · simp only [not_le.2 ha, not_lt.2 ha.le, h1, if_false, and_false, sub_zero]
          rw [AuxNs784.eq_of_matrix_det_lem_94 hg hz, AuxNs6445.aux_eq_zero_lem_1174]
    rw [MeasureTheory.integral_congr_ae hae, MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
    simp
  linarith [hc ▸ hb]

def matrixDef_354 (u : ℤ) (q e : ℕ) : Matrix (Fin q) (Fin e) ℤ := trunc ℤ q e * matrixDef_277 !![(1 : ℤ), u; 0, 1] e

theorem aux_eq_lem_9574 {K : Type} [Field K] (c : K) (q e : ℕ) :
    matrixDef_76 !![1, -c; 0, 1] q e = trunc K q e * matrixDef_277 !![1, c; 0, 1] e := by
  unfold matrixDef_76
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [← eq_of_matrix_lem_552]
  have : (!![1, c; 0, 1] * !![1, -c; 0, 1] : Matrix (Fin 2) (Fin 2) K) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [this, matrix_eq_lem_212]

theorem aux_eq_lem_2834 {K : Type} [Field K] (u : ℤ) (q e : ℕ) :
    aux_sym_9362 K (matrixDef_354 u q e) = trunc K q e * matrixDef_277 !![1, (u : K); 0, 1] e := by
  unfold matrixDef_354 aux_sym_9362
  rw [show (Int.cast : ℤ → K) = ⇑(Int.castRingHom K) from rfl, Matrix.map_mul, eq_of_matrix_ring_hom_lem_38]
  congr 1
  · ext i j; simp [trunc]
  · congr 1; ext i j; fin_cases i <;> fin_cases j <;> simp

theorem aux_eq_lem_16187 (u : ℤ) (q e : ℕ) : matrixDef_76 (aux_sym_3825 u) q e = aux_sym_9362 ℚ (matrixDef_354 u q e) := by
  rw [aux_eq_lem_2834, aux_sym_3825, aux_eq_lem_9574]

theorem zmod_eq_lem_69 (P : Nat.Primes) (u : ℤ) (q e : ℕ) :
    matrixDef_76 (aux_sym_439 (aux_sym_2053 P (u : ZMod P))) q e = aux_sym_9362 (aux_sym_7243 P) (matrixDef_354 u q e) := by
  have hk : aux_sym_4640 P (u : ZMod P) = (u : aux_sym_7243 P) := by
    unfold aux_sym_4640
    rw [ZMod.natCast_val, ZMod.cast_intCast (dvd_refl _)]
  rw [aux_eq_lem_2834, ← hk, aux_sym_2053, aux_sym_439, OnePoint.elim_some, aux_eq_lem_9574]

theorem eq_of_zmod_lem_381 (P : Nat.Primes) (v : ZMod P) : aux_sym_1536 (aux_sym_439 (aux_sym_2053 P v)) = (aux_sym_4640 P v, 1) := by
  simp [aux_sym_1536, aux_sym_2053, aux_sym_439]

theorem le_of_matrix_det_lem_34 {K : Type} [Field K] {M : aux_sym_3844.{0} K} (𝔟 : AuxNs4727 M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (q e : ℕ) : (𝔟.b e).map (matrixDef_76 g q e) ≤ 𝔟.aux_sym_3864 g q := by
  have hF : IsUnit (matrixDef_277 g e).det := isUnit_iff_ne_zero.2 (det_ne_zero_of_matrix_lem_22 hg e)
  have h1 : (matrixDef_277 g e)⁻¹ * matrixDef_277 g e = 1 := Matrix.nonsing_inv_mul _ hF
  have h2 : matrixDef_277 g e * (matrixDef_277 g e)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hF
  unfold matrixDef_76
  rw [← AuxStruct26.Sub.aux_eq_lem_195, AuxStruct26.Sub.eq_of_matrix_lem_882 h1 h2]
  exact le_iSup (fun e => ((𝔟.b e).aux_sym_254 (matrixDef_277 g e)).map (trunc K q e)) e

end aux_sym_9833
