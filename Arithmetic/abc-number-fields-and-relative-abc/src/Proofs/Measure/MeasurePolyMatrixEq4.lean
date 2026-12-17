module

public import Proofs.Measure.MeasurePolyMatrixEq3
import Proofs.Polynomial.PolyMatrixDetEq12
import Proofs.Measure.MeasureIntegrableIntegralLe20
import Proofs.Measure.MeasureFilterDistEqZero2

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020
namespace aux_sym_10033
namespace AuxNs231
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {k : ℕ}

theorem sum_eq_lem_538 {J : Type} [Fintype J] (x : J → M.F) : (auxDef_11050 x).aux_sym_181 = ∑ j, (x j).aux_sym_181 := by
  have one : auxDef_11050 (fun _ : J => (aux_sym_6440.const 1 : M.F)) = aux_sym_6440.const 1 := aux_sym_6440.ext (funext fun a => by
    change aux_sym_3244 (fun _ => (aux_sym_6440.const 1 : M.F).step a) = _
    simp only [aux_sym_6440.aux_sym_7735]
    split_ifs
    exacts [aux_eq_lem_13467, aux_eq_lem_12432])
  simpa only [one, aux_sym_6440.aux_eq_lem_2372, one_mul] using sum_eq_lem_72 (fun _ => aux_sym_6440.const 1) x

theorem aux_eq_lem_10576 (q : ℕ) : aux_sym_127 (M.Sub (Fin q)) = q * M.aux_sym_127 :=
  (aux_sym_3844.aux_eq_lem_930 (M := M) (ι := Fin q)).trans (by rw [Fintype.card_fin])

theorem aux_eq_lem_4089 (z : M.F) (q : ℕ) : (auxDef_6773 z q).aux_sym_181 = (auxDef_6773 (0 : M.F) q).aux_sym_181 + q * z.aux_sym_181 := by
  simp only [auxDef_6773, sum_eq_lem_538, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_8397, zero_add, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_comm]

theorem aux_eq_lem_14953 (z : M.F) (q : ℕ) (a : ℝ) : (auxDef_6773 z q).step a = aux_sym_3244 fun i : Fin q => z.step (a - (i : ℕ)) := rfl

theorem aux_eq_lem_12097 (z : M.F) (c : ℝ) (q : ℕ) : auxDef_6773 (z.aux_sym_366 c) q = (auxDef_6773 z q).aux_sym_366 c :=
  aux_sym_6440.ext (funext fun a => by simp only [aux_eq_lem_14953, aux_sym_6440.aux_sym_3903, sub_right_comm])

theorem aux_eq_lem_442 {L : Type*} [aux_sym_7861 L] {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (c : ℝ) :
    t • x.aux_sym_366 c = (t • x).aux_sym_366 (t * c) := aux_sym_6440.ext (funext fun a => by
  rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_3903, sub_div,
    mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 ht)])

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem aux_eq_lem_6034 (c : AuxStruct209 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.aux_sym_3864 g hg q).aux_sym_181 = q * (c.aux_sym_347 p).aux_sym_181 := by
  rw [aux_sym_6440.integral_le_lem_2, aux_sym_6440.integral_le_lem_2, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun a => ?_)
  have h₁ : val ((c.aux_sym_3864 g hg q).step a) = q * (c.step a).aux_sym_332 := (c.step a).aux_eq_lem_8157 hg q
  have h₂ : val ((c.aux_sym_347 p).step a) = (c.step a).aux_sym_332 := (c.step a).aux_sym_5305 hp
  simp only [h₁, h₂, aux_eq_lem_10576, mul_sub, mul_ite, mul_zero]
  rfl

include hg in
theorem aux_mem_lem_2385 (𝔟 : AuxNs4727 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.aux_sym_3864 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.aux_sym_3864 g m).1 := by
  rw [← 𝔟.aux_eq_lem_10961 hg m n, AuxStruct26.Sub.iff_of_matrix_lem]
  convert hy using 1
  funext r
  simp only [aux_sym_9294, polyMatrixCoeffDef_3, ← pow_add, coeff_X_pow]
  rcases lt_or_ge (r : ℕ) n with hr | hr
  · rw [h r hr]
    exact Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨r - n, by omega⟩ (fun j _ hj => ?_) (by simp)]
    · simp [Nat.add_sub_cancel' hr]
    · rw [ite_eq_right fun h' => hj (Fin.ext (by simp only; omega)), zero_smul]

variable [Infinite K] (D : AuxStruct29 M k) (hk : 2 ≤ k) (hoff : D.aux_sym_10349 (aux_sym_1536 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem aux_eq_lem_3604 (q : ℕ) : auxDef_6773 (0 : M.F) q ⊞₂ ξ⁻¹ • D.aux_sym_228.aux_sym_3864 g hg q = auxDef_6773 (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) q := by
  refine aux_sym_6440.aux_eq_lem_1030 (fun a b y hy => ?_) ?_
  · obtain ⟨h₁, h₂⟩ := hy
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero h0)] at h₂
    have low : ∀ i : Fin q, ((i : ℕ) : ℝ) < a → y i = 0 := fun i hi => by
      have := (aux_iff_lem_857 (fun i : Fin q => (0 : M.F).step (a - (i : ℕ))) y).1 h₁ i
      rw [aux_sym_6440.aux_sym_8603, ite_eq_right (by linarith)] at this
      exact congrFun this ()
    refine (aux_iff_lem_857 (fun i : Fin q => (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).step (a + b - (i : ℕ))) y).2 fun i => ?_
    rcases lt_or_ge (i : ℕ) ⌈a⌉₊ with hi | hi
    · rw [low i (Nat.lt_ceil.1 hi)]
      exact zero_mem _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans i.2.le)
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
    have tail := le_of_matrix_det_lem_42 D hk hg hoff _ m (aux_mem_lem_2385 hg _ h₂ fun i hi => low i (Nat.lt_ceil.1 hi))
    have := (aux_iff_lem_857 _ _).1 tail ⟨j, by omega⟩
    simp only [← hj, Fin.eta] at this
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero h0)]
    refine (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).anti ?_ this
    rw [NNReal.coe_inv, div_inv_eq_mul, div_inv_eq_mul, hj, Nat.cast_add]
    nlinarith [Nat.le_ceil a, ξ.coe_nonneg, mul_le_mul_of_nonneg_left hξ (Nat.cast_nonneg j)]
  · rw [aux_eq_lem_4089, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, aux_eq_lem_6034 hg _ hoff.1, mul_left_comm]

theorem aux_le_lem_10160 (q : ℕ) (y : aux_sym_6440 (M.Sub (Fin q))) : aux_sym_6129 (D.aux_sym_228.aux_sym_3864 g hg q) y / ξ ≤
    aux_sym_6129 (auxDef_6773 (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) q) y - aux_sym_6129 (auxDef_6773 (0 : M.F) q) y := by
  have := aux_lem_27896 y (auxDef_6773 (0 : M.F) q) (ξ⁻¹ • D.aux_sym_228.aux_sym_3864 g hg q)
  rw [aux_eq_lem_3604 hg D hk hoff hξ h0, eq_of_nnreal_lem_359, NNReal.coe_inv, ← div_eq_inv_mul] at this
  simp only [aux_sym_876 _ y]
  linarith

include hg in
theorem aux_le_lem_2016 (c : AuxStruct209 M) : D.aux_sym_228.auxDef_7978 c / ξ ≤ c.aux_sym_281 g (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) := by
  refine ge_of_tendsto (c.tendsto_nhds_lem_195 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  rw [le_div_iff₀ (Nat.cast_pos.2 hq), div_mul_eq_mul_div, mul_comm]
  exact (div_le_div_of_nonneg_right (D.aux_sym_228.aux_le_lem_2372 hg c q) ξ.coe_nonneg).trans (aux_le_lem_10160 hg D hk hoff hξ h0 q _)

include hg in
theorem dist_le_lem_313 (hM : M.aux_sym_127 = 1) (z : M.F) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728 ^ 2 / ξ - dist z.aux_sym_2728 (ξ⁻¹ • (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728) * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728
      + z.aux_sym_181 * (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_181 ≤ D.aux_sym_228.aux_sym_281 g z := by
  refine ge_of_tendsto (D.aux_sym_228.tendsto_nhds_lem_195 hg _) ((eventually_gt_atTop 0).mono fun q hq => ?_)
  have key := aux_le_lem_10160 hg D hk hoff hξ h0 q ((D.aux_sym_228.aux_sym_3864 g hg q).aux_sym_366 (-(D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_181))
  have aux_sym_9827 := aux_eq_lem_6034 hg D.aux_sym_228 hoff.1 q
  have aux_sym_1700 := D.aux_sym_228.aux_eq_lem_5304 hg q
  rw [D.aux_sym_228.aux_eq_lem_7502 hoff.1] at aux_sym_1700
  set h := D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)
  set H := D.aux_sym_228.aux_sym_3864 g hg q
  have m0 : (H.aux_sym_366 (-h.aux_sym_181)).aux_sym_181 = 0 := by rw [aux_sym_6440.aux_eq_lem_11344, aux_sym_9827, aux_eq_lem_10576, hM]; ring
  have h_step_40351 : aux_sym_6129 H (H.aux_sym_366 (-h.aux_sym_181)) = q * aux_sym_2804 h.aux_sym_2728 ^ 2 := by
    rw [aux_sym_6440.aux_eq_lem_12527, aux_sym_2604, aux_sym_1700, aux_sym_9827, aux_sym_6440.aux_eq_lem_10909 (L := M.Sub Unit) hM]; ring
  have n0 : aux_sym_2804 (H.aux_sym_366 (-h.aux_sym_181)) ^ 2 = q * aux_sym_2804 h.aux_sym_2728 ^ 2 := by
    rw [← aux_sym_2604, aux_sym_6440.aux_eq_lem_2540, m0, h_step_40351, mul_zero, add_zero]
  have aux_sym_10973 := dist_le_lem_5 (H.aux_sym_366 (-h.aux_sym_181)) (auxDef_6773 (ξ⁻¹ • h.aux_sym_2728) q) (auxDef_6773 z.aux_sym_2728 q)
  have bound : aux_sym_2804 (H.aux_sym_366 (-h.aux_sym_181)) * dist (auxDef_6773 (ξ⁻¹ • h.aux_sym_2728) q) (auxDef_6773 z.aux_sym_2728 q) =
      q * (dist z.aux_sym_2728 (ξ⁻¹ • h.aux_sym_2728) * aux_sym_2804 h.aux_sym_2728) := by
    refine (sq_eq_sq₀ (mul_nonneg (aux_sym_6881 _) dist_nonneg)
      (mul_nonneg q.cast_nonneg (mul_nonneg dist_nonneg (aux_sym_6881 _)))).1 ?_
    rw [mul_pow, n0, dist_eq_lem_10, dist_comm]; ring
  have e₁ : aux_sym_6129 (H.aux_sym_366 (-h.aux_sym_181)) (auxDef_6773 (ξ⁻¹ • h.aux_sym_2728) q) = aux_sym_6129 (auxDef_6773 (ξ⁻¹ • h) q) (H.aux_sym_366 (-h.aux_sym_181)) := by
    rw [aux_sym_6440.aux_sym_2728, aux_eq_lem_442 (inv_ne_zero h0), aux_eq_lem_12097, aux_sym_6440.aux_eq_lem_12527, m0, mul_zero, add_zero,
      aux_sym_876]
  have e₂ : aux_sym_6129 (H.aux_sym_366 (-h.aux_sym_181)) (auxDef_6773 z.aux_sym_2728 q) = aux_sym_6129 (auxDef_6773 z q) H - h.aux_sym_181 * (auxDef_6773 z q).aux_sym_181 := by
    rw [aux_sym_6440.aux_sym_2728, aux_eq_lem_12097, aux_sym_6440.aux_eq_lem_12527, m0, mul_zero, add_zero, aux_sym_6440.aux_eq_lem_2540, aux_sym_876]; ring
  rw [bound, e₁, e₂, aux_eq_lem_4089] at aux_sym_10973
  rw [h_step_40351, aux_sym_6440.aux_eq_lem_12527 (auxDef_6773 0 q), mul_div_assoc] at key
  rw [le_div_iff₀ (Nat.cast_pos.2 hq)]
  linarith

end AuxNs231
end aux_sym_10033
end aux_sym_4249
