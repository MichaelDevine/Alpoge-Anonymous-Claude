module
public import Proofs.Measure.MeasureIntegrableIntegralLe72
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

namespace aux_sym_10207.Filter.aux_sym_2191

def aux_sym_10449 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (s : ℝ) (z : Fin m → ℤ) : ℝ :=
  Real.exp (-(∑ k, (M *ᵥ fun l => (z l : ℝ)) k ^ 2) / (2 * s ^ 2))

theorem exp_lem_53 (d c s b : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) =
      Real.exp (-(b - -c / d) ^ 2 / (2 * (s / |d|) ^ 2)) := by
  congr 1
  rw [div_pow, sq_abs]
  field_simp
  ring

theorem exp_sqrt_le_lem_3 (d c s : ℝ) (hd : d ≠ 0) (hs : 0 < s) :
    Summable (fun b : ℤ => Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2))) ∧
      |∑' b : ℤ, Real.exp (-(d * b + c) ^ 2 / (2 * s ^ 2)) - s / |d| * Real.sqrt (2 * Real.pi)|
        ≤ 1 := by
  simp only [exp_lem_53 d c s _ hd hs]
  exact exp_sqrt_le_lem (s / |d|) (-c / d) (div_pos hs (abs_pos.mpr hd))

def auxDef_3363 (m : ℕ) : (Fin m → ℤ) × ℤ ≃ (Fin (m + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun z := (Fin.init z, z (Fin.last m))
  left_inv p := by simp
  right_inv z := by simp

theorem exp_sum_of_matrix_lem {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hM : ∀ k l : Fin (m + 1), k < l → M k l = 0) (s : ℝ) (a : Fin m → ℤ) (b : ℤ) :
    aux_sym_10449 M s (auxDef_3363 m (a, b)) =
      aux_sym_10449 (fun i j => M i.castSucc j.castSucc) s a *
        Real.exp (-(M (Fin.last m) (Fin.last m) * b +
          ∑ j : Fin m, M (Fin.last m) j.castSucc * a j) ^ 2 / (2 * s ^ 2)) := by
  have aux_sym_10077 : ∀ i : Fin m,
      (M *ᵥ fun l => ((auxDef_3363 m (a, b) l : ℤ) : ℝ)) i.castSucc =
        ((fun i j => M i.castSucc j.castSucc : Matrix (Fin m) (Fin m) ℝ) *ᵥ fun l => (a l : ℝ)) i := by
    intro i
    simp [auxDef_3363, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      hM _ _ (Fin.castSucc_lt_last i)]
  have hlast : (M *ᵥ fun l => ((auxDef_3363 m (a, b) l : ℤ) : ℝ)) (Fin.last m) =
      M (Fin.last m) (Fin.last m) * b + ∑ j : Fin m, M (Fin.last m) j.castSucc * a j := by
    simp [auxDef_3363, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
    ring
  unfold aux_sym_10449
  rw [← Real.exp_add, Fin.sum_univ_castSucc, hlast]
  simp only [aux_sym_10077]
  ring_nf

theorem sqrt_sum_le_of_matrix_lem {s : ℝ} (hs : 0 < s) {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) :
    Summable (aux_sym_10449 M s) ∧
      ∑' z, aux_sym_10449 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) ∧
      ((∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) →
        ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑' z, aux_sym_10449 M s z) := by
  induction m with
  | zero =>
    have hg : ∀ z, aux_sym_10449 M s z = 1 := fun z => by simp [aux_sym_10449]
    refine ⟨Summable.of_finite, ?_, fun _ => ?_⟩ <;> simp [hg, tsum_fintype]
  | succ m ih =>
    let M' : Matrix (Fin m) (Fin m) ℝ := fun i j => M i.castSucc j.castSucc
    obtain ⟨hsum', h_step_46294, h_step_7295⟩ := ih M'
      (fun k l h => hM _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)) (fun l => hd _)
    let d := M (Fin.last m) (Fin.last m)
    let c : (Fin m → ℤ) → ℝ := fun a => ∑ j : Fin m, M (Fin.last m) j.castSucc * a j
    let K := s / |d| * Real.sqrt (2 * Real.pi)
    let h : (Fin m → ℤ) → ℤ → ℝ := fun a b => Real.exp (-(d * b + c a) ^ 2 / (2 * s ^ 2))
    have h_step_39849 : ∀ a, Summable (h a) ∧ |∑' b, h a b - K| ≤ 1 :=
      fun a => exp_sqrt_le_lem_3 d (c a) s (hd _) hs
    have hK0 : 0 ≤ K := mul_nonneg (div_nonneg hs.le (abs_nonneg _)) (Real.sqrt_nonneg _)
    have h_step_789 : ∀ a, ∑' b, h a b ≤ K + 1 := fun a => by
      have := (abs_le.mp (h_step_39849 a).2).2; linarith
    have h_step_7695 : ∀ a, K - 1 ≤ ∑' b, h a b := fun a => by
      have := (abs_le.mp (h_step_39849 a).2).1; linarith
    have hg0 : ∀ a, 0 ≤ aux_sym_10449 M' s a := fun a => (Real.exp_pos _).le
    have aux_sym_8602 : ∀ a b, 0 ≤ h a b := fun a b => (Real.exp_pos _).le
    let F : (Fin m → ℤ) × ℤ → ℝ := fun p => aux_sym_10449 M' s p.1 * h p.1 p.2
    have hF0 : 0 ≤ F := fun p => mul_nonneg (hg0 _) (aux_sym_8602 _ _)
    have h_step_23817 : ∀ a, Summable fun b => F (a, b) := fun a => (h_step_39849 a).1.mul_left (aux_sym_10449 M' s a)
    have h_step_24820 : ∀ a, ∑' b, F (a, b) = aux_sym_10449 M' s a * ∑' b, h a b := fun a =>
      tsum_mul_left (f := h a) (a := aux_sym_10449 M' s a)
    have h_step_21604 : Summable F := by
      rw [summable_prod_of_nonneg hF0]
      refine ⟨h_step_23817, Summable.of_nonneg_of_le (fun a => ?_) (fun a => ?_) (hsum'.mul_right (K + 1))⟩
      · rw [h_step_24820]; exact mul_nonneg (hg0 a) (tsum_nonneg (aux_sym_8602 a))
      · rw [h_step_24820]; exact mul_le_mul_of_nonneg_left (h_step_789 a) (hg0 a)
    have hcomp : aux_sym_10449 M s ∘ auxDef_3363 m = F := funext fun p => exp_sum_of_matrix_lem M hM s p.1 p.2
    have hsum : Summable (aux_sym_10449 M s) := by
      rw [← (auxDef_3363 m).summable_iff, hcomp]; exact h_step_21604
    have h_step_52917 : ∑' z, aux_sym_10449 M s z = ∑' a, aux_sym_10449 M' s a * ∑' b, h a b := by
      rw [← (auxDef_3363 m).tsum_eq]
      change ∑' p, (aux_sym_10449 M s ∘ auxDef_3363 m) p = _
      rw [hcomp, h_step_21604.tsum_prod' h_step_23817]
      exact tsum_congr h_step_24820
    have hGH : Summable fun a => aux_sym_10449 M' s a * ∑' b, h a b := by
      simpa only [h_step_24820] using ((summable_prod_of_nonneg hF0).mp h_step_21604).2
    refine ⟨hsum, ?_, fun h1 => ?_⟩
    · rw [h_step_52917, Fin.prod_univ_castSucc]
      calc ∑' a, aux_sym_10449 M' s a * ∑' b, h a b ≤ ∑' a, aux_sym_10449 M' s a * (K + 1) :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_step_789 a) (hg0 a)) hGH
              (hsum'.mul_right _)
        _ = (∑' a, aux_sym_10449 M' s a) * (K + 1) := tsum_mul_right
        _ ≤ (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) + 1)) * (K + 1) :=
            mul_le_mul_of_nonneg_right h_step_46294 (by linarith)
    · have hK1 : 1 ≤ K := h1 (Fin.last m)
      rw [h_step_52917, Fin.prod_univ_castSucc]
      calc (∏ l : Fin m, (s / |M' l l| * Real.sqrt (2 * Real.pi) - 1)) * (K - 1)
            ≤ (∑' a, aux_sym_10449 M' s a) * (K - 1) :=
            mul_le_mul_of_nonneg_right (h_step_7295 fun l => h1 l.castSucc) (by linarith)
        _ = ∑' a, aux_sym_10449 M' s a * (K - 1) := tsum_mul_right.symm
        _ ≤ ∑' a, aux_sym_10449 M' s a * ∑' b, h a b :=
            Summable.tsum_le_tsum (fun a => mul_le_mul_of_nonneg_left (h_step_7695 a) (hg0 a))
              (hsum'.mul_right _) hGH

theorem sqrt_sum_le_of_matrix_lem_2 {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (hM : ∀ k l : Fin m, k < l → M k l = 0)
    (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s) (t : Finset (Fin m → ℤ)) :
    ∑ z ∈ t, aux_sym_10449 M s z ≤ ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) + 1) := by
  obtain ⟨hsum, aux_sym_10764, -⟩ := sqrt_sum_le_of_matrix_lem hs M hM hd
  exact (hsum.sum_le_tsum t fun z _ => (Real.exp_pos _).le).trans aux_sym_10764

theorem sqrt_finset_le_of_matrix_lem {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (hM : ∀ k l : Fin m, k < l → M k l = 0) (hd : ∀ l, M l l ≠ 0) {s : ℝ} (hs : 0 < s)
    (h1 : ∀ l, 1 ≤ s / |M l l| * Real.sqrt (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : Finset (Fin m → ℤ),
      ∏ l, (s / |M l l| * Real.sqrt (2 * Real.pi) - 1) ≤ ∑ z ∈ t, aux_sym_10449 M s z + δ := by
  obtain ⟨hsum, -, aux_sym_8976⟩ := sqrt_sum_le_of_matrix_lem hs M hM hd
  have hlt : ∑' z, aux_sym_10449 M s z - δ < ∑' z, aux_sym_10449 M s z := by linarith
  obtain ⟨t, ht⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds hlt)).exists
  have ht' : ∑' z, aux_sym_10449 M s z - δ < ∑ z ∈ t, aux_sym_10449 M s z := ht
  exact ⟨t, by have := aux_sym_8976 h1; linarith⟩

end aux_sym_10207.Filter.aux_sym_2191
