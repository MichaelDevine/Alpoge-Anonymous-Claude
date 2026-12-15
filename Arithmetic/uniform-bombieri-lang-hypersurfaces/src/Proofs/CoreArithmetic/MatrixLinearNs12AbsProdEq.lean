module
public import Proofs.CoreArithmetic.MatrixLinearNs12SumZmodZmod

@[expose] public section

namespace Arithmetic2.Variants.MatrixLinearNs12

open Corollaries Real Matrix UpperHalfPlane Function.Periodic

namespace CoreArithmeticNs660

theorem abs_prod_eq_lem_18 (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (abs_prod_eq_lem_18 g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem exp_eq_lem_62 {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (abs_prod_eq_lem_18 _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def matrixDef_738 (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem sum_eq_of_prime_zmod_lem_4 {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : matrixDef_484 κ τ x = ∑' v, matrixDef_738 p κ τ x v := rfl

theorem exp_norm_eq_lem_36 (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * (N : ℂ) / (48 * p))‖ =
      Real.exp (-π * (τ.im / (24 * p) * (N : ℝ))) := by
  have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have h : 2 * π * Complex.I * τ * (N : ℂ) / (48 * p) =
      (Complex.I * τ) * ((2 * π * N / (48 * p) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [Complex.norm_exp, h, Complex.re_mul_ofReal, Complex.I_mul_re]
  congr 1
  field_simp
  ring

theorem abs_le_lem_800 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_prod_le_of_mvpoly_poly_lem {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖matrixDef_738 p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold matrixDef_738
  split_ifs
  · rw [norm_mul, exp_norm_eq_lem_36 p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast abs_le_lem_800 hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem exp_eq_of_matrix_lem_8 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖matrixDef_738 p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (norm_prod_le_of_mvpoly_poly_lem hp hκ τ x)
    (exp_eq_lem_62 (by positivity))

def degree_2 (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem core_arithmetic_ne_zero_lem_330 (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem core_arithmetic_eq_lem_1634 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : IsCoprimeSumExistsPred2 n κ)
    {v : Fin 3 → ℤ} (core_arithmetic_eq_lem_15176 : κ v ≠ 0) : v ⬝ᵥ v = 48 * (degree_2 n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 core_arithmetic_eq_lem_15176
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := core_arithmetic_ne_zero_lem_330 v
    have hc0 : 0 ≤ c := by omega
    unfold degree_2
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem core_arithmetic_mem_lem_1022 {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def IsZmodZmodIffPred (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem zmod_iff_lem_86 {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ IsZmodZmodIffPred p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold IsZmodZmodIffPred
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨core_arithmetic_mem_lem_1022 h.1, h⟩⟩

theorem core_arithmetic_eq_lem_5482 {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem core_arithmetic_mem_of_zmod_lem {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : IsCoprimeSumExistsPred2 n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (degree_2 n ⁻¹' {m}).indicator (fun v => matrixDef_738 p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ IsZmodZmodIffPred p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ IsZmodZmodIffPred p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨h_eq_hyp_2950, hx⟩ := zmod_iff_lem_86.1 hs
    have IsPolyCoeffNatDegLePred6 : degree_2 n v = m := by
      unfold degree_2
      rw [h_eq_hyp_2950]
      omega
    rw [Set.indicator_of_mem (by simpa using IsPolyCoeffNatDegLePred6)]
    simp only [matrixDef_738, hx, ↓reduceIte]
    rw [h_eq_hyp_2950, mul_div_assoc]
    push_cast
    rw [← core_arithmetic_eq_lem_5482 hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases IsPolyCoeffNatDegLePred6 : degree_2 n v = m
    · rw [Set.indicator_of_mem (by simpa using IsPolyCoeffNatDegLePred6)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [matrixDef_738, hx, hk]
        · exact absurd (zmod_iff_lem_86.2 ⟨by rw [core_arithmetic_eq_lem_1634 hn hκ hk, IsPolyCoeffNatDegLePred6], hx⟩) hs
      · simp [matrixDef_738, hx]
    · exact Set.indicator_of_notMem (by simpa using IsPolyCoeffNatDegLePred6) _

end CoreArithmeticNs660

open CoreArithmeticNs660 in
theorem core_arithmetic_le_lem_3206 : IsHasSumPrimeNormExistsPred := by
  intro p n _ κ _ hn hκ x
  have h_le_hyp_2446 : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ IsZmodZmodIffPred p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖matrixDef_738 p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (exp_eq_of_matrix_lem_8 hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have h_mem_hyp_342 : HasSum (fun v => matrixDef_738 p κ τ x v / qParam (24 * p) τ ^ n)
        (matrixDef_484 κ τ x / qParam (24 * p) τ ^ n) := by
      rw [sum_eq_of_prime_zmod_lem_4]
      exact (summable_norm_iff.mp (exp_eq_of_matrix_lem_8 hp hκ τ.im_pos x)).hasSum.div_const _
    have h_step_hyp_26934 : ∀ m, ∑' v : ↑(degree_2 n ⁻¹' {m}), matrixDef_738 p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ IsZmodZmodIffPred p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (degree_2 n ⁻¹' {m})
          (fun v => matrixDef_738 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (core_arithmetic_mem_of_zmod_lem hp h_le_hyp_2446 hκ τ x m),
        tsum_eq_sum (s := IsZmodZmodIffPred p n x m) (fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have h_sum_hyp_364 : ∀ m, ∑' v : ↑(degree_2 n ⁻¹' {m}), ‖matrixDef_738 p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ IsZmodZmodIffPred p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (degree_2 n ⁻¹' {m})
        (fun v => ‖matrixDef_738 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (core_arithmetic_mem_of_zmod_lem hp h_le_hyp_2446 hκ τ x m v)]
      rw [tsum_eq_sum (s := IsZmodZmodIffPred p n x m) (fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176])]
      exact Finset.sum_congr rfl fun v core_arithmetic_eq_lem_15176 => by simp [core_arithmetic_eq_lem_15176]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (degree_2 n)).summable
      rw [h_sum_hyp_364 m]
      show ‖((∑ v ∈ IsZmodZmodIffPred p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert h_mem_hyp_342.tsum_fiberwise (degree_2 n) using 1
      funext m
      rw [h_step_hyp_26934 m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [zmod_iff_lem_86]
      simp).symm

end Arithmetic2.Variants.MatrixLinearNs12
