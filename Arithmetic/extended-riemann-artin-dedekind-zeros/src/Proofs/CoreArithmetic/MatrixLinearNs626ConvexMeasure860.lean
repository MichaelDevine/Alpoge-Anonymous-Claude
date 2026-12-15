module
public import Proofs.ConvexMeasure.MatrixLinearNs626IntegralLeIntegrable
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace ArtinDedekindLSeries.Filter.MatrixLinearNs626

def convexMeasureDef_860 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem exp_abs_eq_lem_26 (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem exp_sqrt_abs_le_lem_2 (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [exp_abs_eq_lem_26 d c s _ hd hs]
  exact exp_sqrt_abs_le_lem (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def coreArithmeticDef_726 (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem exp_sum_eq_of_matrix_lem {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    convexMeasureDef_860 M s (coreArithmeticDef_726 m (a, b)) =
      convexMeasureDef_860 (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have artin_galois_le_lem_3434 : ∀ i : Fin m,
      (M *ᵥ fun l => ((coreArithmeticDef_726 m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [coreArithmeticDef_726, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((coreArithmeticDef_726 m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [coreArithmeticDef_726, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold convexMeasureDef_860
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [artin_galois_le_lem_3434]
  ring_nf

theorem sqrt_abs_le_of_matrix_lem {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (convexMeasureDef_860 M s) ∧
      ∑' z, convexMeasureDef_860 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, convexMeasureDef_860 M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, convexMeasureDef_860 M s z = 1 := fun z => by simp [convexMeasureDef_860]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', h_eq_hyp_8056, h_eq_hyp_1262⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have h_step_hyp_45128 : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => exp_sqrt_abs_le_lem_2 d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have h_le_hyp_196 : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (h_step_hyp_45128 a).2).2; linarith
    have h_le_hyp_2096 : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (h_step_hyp_45128 a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ convexMeasureDef_860 M' s a := fun a => (Real.exp_pos _).le
    have infPlaceFinPlaceDiscrDef : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => convexMeasureDef_860 M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (infPlaceFinPlaceDiscrDef _ _)
    have h_step_hyp_26934 : ∀ a, Summable fun b => F (a, b) := fun a => (h_step_hyp_45128 a).1.mul_left (convexMeasureDef_860 M' s a)
    have h_sum_hyp_142 : ∀ a, ∑' b, F (a, b) = convexMeasureDef_860 M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := convexMeasureDef_860 M' s a)
    have h_sum_hyp_110 : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨h_step_hyp_26934, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [h_sum_hyp_142]; exact mul_nonneg (hg0 a) (tsum_nonneg (infPlaceFinPlaceDiscrDef a))
      · rw [h_sum_hyp_142]; exact mul_le_mul_of_nonneg_left (h_le_hyp_196 a) (hg0 a)
    have hcomp : convexMeasureDef_860 M s ∘ coreArithmeticDef_726 m = F := funext fun p => exp_sum_eq_of_matrix_lem M hM s p.1 p.2
    have hsum : Summable (convexMeasureDef_860 M s) := by
      rw [← (coreArithmeticDef_726 m).summable_iff, hcomp]; exact h_sum_hyp_110
    have h_step_hyp_59814 : ∑' z, convexMeasureDef_860 M s z = ∑' a, convexMeasureDef_860 M' s a * ∑' b, h a b := by
      rw [← (coreArithmeticDef_726 m).tsum_eq]
      change ∑' p, (convexMeasureDef_860 M s ∘ coreArithmeticDef_726 m) p = _
      rw [hcomp, h_sum_hyp_110.tsum_prod' h_step_hyp_26934]
      exact tsum_congr h_sum_hyp_142
    have hGH : Summable fun a => convexMeasureDef_860 M' s a * ∑' b, h a b := by
      simpa only [h_sum_hyp_142] using ((summable_prod_of_nonneg hF0).mp h_sum_hyp_110).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [h_step_hyp_59814, Fin.prod_univ_castSucc]
      calc ∑' a, convexMeasureDef_860 M' s a * ∑' b, h a b ≤ ∑' a, convexMeasureDef_860 M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_le_hyp_196 a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, convexMeasureDef_860 M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right h_eq_hyp_8056 (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [h_step_hyp_59814, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, convexMeasureDef_860 M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (h_eq_hyp_1262 fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, convexMeasureDef_860 M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, convexMeasureDef_860 M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_le_hyp_2096 a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem sqrt_abs_le_of_matrix_lem_4 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, convexMeasureDef_860 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, mvpoly_poly_ideal_exists_lem_42, -⟩ := sqrt_abs_le_of_matrix_lem hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans mvpoly_poly_ideal_exists_lem_42

theorem sqrt_abs_le_of_matrix_lem_2 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, convexMeasureDef_860 M s z + δ := by
  obtain ⟨hsum, -, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := sqrt_abs_le_of_matrix_lem hs M hM hd
  have hlt : ∑' z, convexMeasureDef_860 M s z - δ < ∑' z, convexMeasureDef_860 M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, convexMeasureDef_860 M s z - δ < ∑ z ∈ t, convexMeasureDef_860 M s z := ht
  exact ⟨t, by have := polynomial_rings_le_of_mvpoly_poly_lem_152 h1; linarith⟩

end ArtinDedekindLSeries.Filter.MatrixLinearNs626
