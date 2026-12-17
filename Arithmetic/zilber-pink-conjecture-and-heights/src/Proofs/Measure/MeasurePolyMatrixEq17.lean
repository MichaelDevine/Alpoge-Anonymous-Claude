module
public import Proofs.Measure.MeasurePolyMatrixEq16
import Proofs.Polynomial.PolyMatrixDetEq36
import Proofs.Measure.MeasurableMeasureIntegrableLe61
import Proofs.Measure.MeasureFilterDistEqZero4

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
  have h1 : (auxDef_11050 fun _ : J => (aux_sym_6440.const 1 : M.F)) = aux_sym_6440.const 1 := by
    refine aux_sym_6440.ext (funext fun a => (AuxNs639.aux_sym_1662 (aux_lem_11643 _) a).trans ?_)
    simp only [aux_sym_6440.aux_sym_7735]
    split_ifs <;> simp [aux_eq_lem_13467, aux_eq_lem_12432]
  have h2 := sum_eq_lem_72 (fun _ : J => (aux_sym_6440.const 1 : M.F)) x
  rw [h1, aux_sym_6440.aux_eq_lem_2372, one_mul] at h2
  simp [h2, aux_sym_6440.aux_eq_lem_2372]

theorem aux_eq_lem_10576 (q : ℕ) : aux_sym_127 (M.Sub (Fin q)) = q * M.aux_sym_127 := by
  have h : aux_sym_127 (M.Sub (Fin q)) = aux_sym_3844.aux_sym_6360 (aux_sym_3244 fun _ : Fin q => (⊤ : M.Sub Unit)) := by
    rw [aux_eq_lem_13467]
    rfl
  rw [h, sum_eq_lem_866]
  simp [aux_sym_3844.aux_sym_127]

theorem aux_eq_lem_4089 (z : M.F) (q : ℕ) : (auxDef_6773 z q).aux_sym_181 = (auxDef_6773 (0 : M.F) q).aux_sym_181 + q * z.aux_sym_181 := by
  show (auxDef_11050 _).aux_sym_181 = (auxDef_11050 _).aux_sym_181 + _
  rw [sum_eq_lem_538, sum_eq_lem_538]
  simp [aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_8397, Finset.sum_add_distrib]
  ring

theorem aux_eq_lem_14953 (z : M.F) (q : ℕ) (a : ℝ) : (auxDef_6773 z q).step a = aux_sym_3244 fun i : Fin q => z.step (a - (i : ℕ)) := by
  refine (AuxNs639.aux_sym_1662 (aux_lem_11643 _) a).trans ?_
  simp only [aux_sym_6440.aux_sym_3903]

theorem aux_eq_lem_12097 (z : M.F) (c : ℝ) (q : ℕ) : auxDef_6773 (z.aux_sym_366 c) q = (auxDef_6773 z q).aux_sym_366 c := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_6440.aux_sym_3903, aux_eq_lem_14953, aux_eq_lem_14953]
  simp only [aux_sym_6440.aux_sym_3903, sub_right_comm]

theorem aux_eq_lem_442 {L : Type*} [aux_sym_7861 L] {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (c : ℝ) :
    t • x.aux_sym_366 c = (t • x).aux_sym_366 (t * c) := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_6440.aux_sym_10291 ht, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 ht]
  rw [sub_div, mul_div_cancel_left₀ _ (by exact_mod_cast ht)]

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)

theorem aux_eq_lem_6034 (c : AuxStruct209 M) {p : K × K} (hp : p ≠ 0) (q : ℕ) : (c.aux_sym_3864 g hg q).aux_sym_181 = q * (c.aux_sym_347 p).aux_sym_181 := by
  rw [aux_sym_6440.integral_le_lem_2, aux_sym_6440.integral_le_lem_2, ← integral_const_mul]
  congr 1
  funext a
  have h1 : (c.aux_sym_3864 g hg q).step a = (c.step a).aux_sym_3864 g q := AuxNs639.aux_sym_1662 _ a
  have h2 : (c.aux_sym_347 p).step a = (c.step a).aux_sym_347 p := AuxNs639.aux_sym_1662 _ a
  have h3 : val ((c.step a).aux_sym_3864 g q) = q * val ((c.step a).aux_sym_347 p) := by
    show aux_sym_3844.aux_sym_6360 _ = _ * aux_sym_3844.aux_sym_6360 _
    rw [AuxNs4727.aux_eq_lem_8157 _ hg, AuxNs4727.aux_sym_5305 _ hp]
  have h4 : aux_sym_127 (M.Sub Unit) = M.aux_sym_127 := rfl
  rw [h1, h2, h3, aux_eq_lem_10576, h4]
  split_ifs <;> ring

include hg in
theorem aux_mem_lem_2385 (𝔟 : AuxNs4727 M) {m n : ℕ} {y : Fin (m + n) → M.W} (hy : y ∈ (𝔟.aux_sym_3864 g (m + n)).1)
    (h : ∀ i : Fin (m + n), (i : ℕ) < n → y i = 0) :
    (fun j : Fin m => y ⟨n + j, by omega⟩) ∈ (𝔟.aux_sym_3864 g m).1 := by
  rw [← AuxNs4727.aux_eq_lem_10961 𝔟 hg m n]
  refine AuxStruct26.Sub.iff_of_matrix_lem.2 ?_
  convert hy using 1
  funext i
  simp only [aux_sym_47, LinearMap.coe_mk, AddHom.coe_mk, polyMatrixCoeffDef_3, ← pow_add, Polynomial.coeff_X_pow]
  by_cases hi : (i : ℕ) < n
  · rw [h i hi]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right (by omega), zero_smul]
  · rw [Finset.sum_eq_single ⟨i - n, by omega⟩ (fun j _ hj => by
      rw [ite_eq_right (fun e => hj (Fin.ext (by simp only; omega))), zero_smul]) (by simp)]
    rw [ite_eq_left (by simp only; omega), one_smul]
    congr 1
    ext
    simp only
    omega

variable [Infinite K] (D : AuxStruct29 M k) (hk : 2 ≤ k) (hoff : D.aux_sym_10349 (aux_sym_1536 g)) {ξ : ℝ≥0} (hξ : (k : ℝ) - 2 ≤ ξ)
  (h0 : ξ ≠ 0)
include hk hoff hξ h0

theorem aux_eq_lem_3604 (q : ℕ) : auxDef_6773 (0 : M.F) q ⊞₂ ξ⁻¹ • D.aux_sym_228.aux_sym_3864 g hg q = auxDef_6773 (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) q := by
  refine aux_sym_6440.aux_eq_lem_1030 (fun a b => ?_) ?_
  · rw [AuxStruct26.Sub.aux_iff_lem_16]
    rintro y ⟨hy0, h_step_5562⟩
    rw [aux_eq_lem_14953] at hy0
    rw [aux_eq_lem_14953, aux_iff_lem_857]
    have aux_sym_5952 : (ξ⁻¹ • D.aux_sym_228.aux_sym_3864 g hg q).step b = (D.aux_sym_228.step (b * ξ)).aux_sym_3864 g q := by
      rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
      exact AuxNs639.aux_sym_1662 _ _
    rw [aux_sym_5952] at h_step_5562
    have hz : ∀ i : Fin q, (i : ℝ) < a → y i = 0 := fun i hi => by
      have := (aux_iff_lem_857 _ y).1 hy0 i
      rw [aux_sym_6440.aux_sym_8603, ite_eq_right (by linarith), AuxStruct26.Sub.aux_eq_lem_65] at this
      exact congrFun ((Submodule.mem_bot K).1 this) ()
    obtain ⟨n, hnq, aux_sym_918, aux_sym_3199⟩ : ∃ n ≤ q, (∀ i : Fin q, (i : ℕ) < n → y i = 0) ∧
        ∀ i : Fin q, n ≤ (i : ℕ) → a ≤ n := by
      refine ⟨min ⌈a⌉₊ q, min_le_right _ _, fun i hi => hz i ?_, fun i hi => ?_⟩
      · exact Nat.lt_ceil.1 (lt_of_lt_of_le hi (min_le_left _ _))
      · rw [min_eq_left (by omega)]
        exact Nat.le_ceil a
    obtain ⟨m, rfl⟩ : ∃ m, q = m + n := ⟨q - n, by omega⟩
    have ht := aux_mem_lem_2385 hg (D.aux_sym_228.step (b * ξ)) h_step_5562 aux_sym_918
    have hl := (aux_iff_lem_857 _ _).1 (AuxStruct26.Sub.aux_iff_lem_16.1 (le_of_matrix_det_lem_42 D hk hg hoff (b * ξ) m) ht)
    intro i
    rw [aux_sym_6440.aux_sym_10291 (inv_ne_zero h0), NNReal.coe_inv, div_inv_eq_mul]
    by_cases hi : (i : ℕ) < n
    · rw [aux_sym_918 i hi]
      exact Submodule.zero_mem _
    · have aux_sym_7472 : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hi
      have han := aux_sym_3199 i (not_lt.1 hi)
      have hj := hl ⟨i - n, by omega⟩
      have hyi : y ⟨n + (i - n), by     omega⟩ = y i := congrArg y (Fin.ext (by simp only; omega))
      rw [hyi] at hj
      refine AuxStruct26.Sub.aux_iff_lem_16.1 ((D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).anti ?_) hj
      simp only [Nat.cast_sub (not_lt.1 hi)]
      nlinarith
  · rw [aux_eq_lem_4089, aux_sym_6440.aux_sym_1080, aux_sym_6440.aux_sym_1080, aux_eq_lem_6034 hg D.aux_sym_228 hoff.1 q]
    exact le_of_eq (by push_cast; ring)

theorem aux_le_lem_10160 (q : ℕ) (y : aux_sym_6440 (M.Sub (Fin q))) : aux_sym_6129 (D.aux_sym_228.aux_sym_3864 g hg q) y / ξ ≤
    aux_sym_6129 (auxDef_6773 (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) q) y - aux_sym_6129 (auxDef_6773 (0 : M.F) q) y := by
  rw [← aux_eq_lem_3604 hg D hk hoff hξ h0 q]
  have h1 := aux_lem_27896 y (auxDef_6773 (0 : M.F) q) (ξ⁻¹ • D.aux_sym_228.aux_sym_3864 g hg q)
  rw [eq_of_nnreal_lem_359] at h1
  rw [aux_sym_876 (D.aux_sym_228.aux_sym_3864 g hg q), aux_sym_876 _ y, aux_sym_876 _ y, div_eq_inv_mul]
  push_cast at h1
  linarith

include hg in
theorem aux_le_lem_2016 (c : AuxStruct209 M) : D.aux_sym_228.auxDef_7978 c / ξ ≤ c.aux_sym_281 g (ξ⁻¹ • D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)) := by
  refine ge_of_tendsto (AuxStruct209.tendsto_nhds_lem_195 hg c _) ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have h1 := aux_le_lem_10160 hg D hk hoff hξ h0 q (c.aux_sym_3864 g hg q)
  have h2 := AuxStruct209.aux_le_lem_2372 hg D.aux_sym_228 c q
  rw [le_div_iff₀ (by exact_mod_cast hq), div_mul_eq_mul_div, mul_comm]
  exact le_trans (by gcongr) h1

include hg in
theorem dist_le_lem_313 (hM : M.aux_sym_127 = 1) (z : M.F) :
    aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728 ^ 2 / ξ - dist z.aux_sym_2728 (ξ⁻¹ • (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728) * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_2728
      + z.aux_sym_181 * (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_181 ≤ D.aux_sym_228.aux_sym_281 g z := by
  have hm : aux_sym_127 (M.Sub Unit) = 1 := hM
  have aux_sym_1264 : ∀ (x : M.F) (t : ℝ), D.aux_sym_228.aux_sym_281 g (x.aux_sym_366 t) = D.aux_sym_228.aux_sym_281 g x + t *
      (D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)).aux_sym_181 :=
    fun x t => by
    refine tendsto_nhds_unique (AuxStruct209.tendsto_nhds_lem_195 hg D.aux_sym_228 _) ?_
    refine ((AuxStruct209.tendsto_nhds_lem_195 hg D.aux_sym_228 x).add_const _).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [aux_eq_lem_12097, aux_sym_6440.aux_eq_lem_2540, aux_eq_lem_6034 hg D.aux_sym_228 hoff.1 q]
    field_simp
    ring
  have hct := aux_le_lem_2016 hg D hk hoff hξ h0 D.aux_sym_228
  rw [AuxStruct209.aux_eq_lem_7502 D.aux_sym_228 hoff.1] at hct
  set h := D.aux_sym_228.aux_sym_347 (aux_sym_1536 g)
  have hw : (ξ⁻¹ • h).aux_sym_2728 = ξ⁻¹ • h.aux_sym_2728 := by
    rw [aux_sym_6440.aux_sym_2728, aux_sym_6440.aux_sym_2728, aux_eq_lem_442 (inv_ne_zero h0), aux_sym_6440.aux_sym_1080]
    congr 1
    ring
  have h_step_13461 : aux_sym_2804 h ^ 2 = aux_sym_2804 h.aux_sym_2728 ^ 2 + h.aux_sym_181 ^ 2 := by rw [aux_sym_6440.aux_eq_lem_10909 hm]; ring
  have aux_sym_8602 : 0 ≤ aux_sym_2804 h := dist_nonneg
  have hdist : ∀ s : ℝ, dist ((ξ⁻¹ • h).aux_sym_366 s) z ^ 2 =
      dist z.aux_sym_2728 (ξ⁻¹ • h.aux_sym_2728) ^ 2 + ((ξ : ℝ)⁻¹ * h.aux_sym_181 + s - z.aux_sym_181) ^ 2 := fun s => by
    rw [aux_sym_6440.dist_eq_lem_100 hm, aux_sym_6440.aux_eq_lem_14391 hm, hw, aux_sym_6440.aux_eq_lem_11344, aux_sym_6440.aux_sym_1080, hm,
        dist_comm]
    push_cast
    ring
  set A := aux_sym_2804 h.aux_sym_2728
  set m := h.aux_sym_181
  set μ := z.aux_sym_181
  set d := dist z.aux_sym_2728 (ξ⁻¹ • h.aux_sym_2728)
  have hA : 0 ≤ A := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := δ / (d + 1)
  have hε : 0 < ε := by positivity
  have h_step_47987 : d * ε ≤ δ := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hA' : 0 < A + ε := by positivity
  set S := √((A + ε) ^ 2 + m ^ 2)
  have hS : S ^ 2 = (A + ε) ^ 2 + m ^ 2 := Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  set s := d * m / (A + ε) + μ - (ξ : ℝ)⁻¹ * m with hs
  have hlip := AuxStruct209.dist_le_lem_345 hg D.aux_sym_228 ((ξ⁻¹ • h).aux_sym_366 s) z
  rw [AuxStruct209.aux_eq_lem_7502 D.aux_sym_228 hoff.1, Real.sqrt_sq aux_sym_8602, aux_sym_1264] at hlip
  have hD : dist ((ξ⁻¹ • h).aux_sym_366 s) z ≤ d * S / (A + ε) := by
    refine (sq_le_sq₀ dist_nonneg (by positivity)).1 (le_of_eq ?_)
    rw [hdist, div_pow, mul_pow, hS, hs]
    field_simp
    ring
  have h_step_52184 : aux_sym_2804 h ≤ S := (sq_le_sq₀ aux_sym_8602 hS0).1 (by rw [hS, h_step_13461]; nlinarith)
  have e1 : dist ((ξ⁻¹ • h).aux_sym_366 s) z * aux_sym_2804 h ≤ d * S / (A + ε) * S := mul_le_mul hD h_step_52184 aux_sym_8602
      (by positivity)
  have e2 : d * S / (A + ε) * S = d * (A + ε) + d * m ^ 2 / (A + ε) := by
    rw [div_mul_eq_mul_div, mul_assoc, ← sq, hS]
    field_simp
  have aux_sym_7858 : s * m = d * m ^ 2 / (A + ε) + μ * m - (ξ : ℝ)⁻¹ * m ^ 2 := by rw [hs]; ring
  have aux_sym_755 : aux_sym_2804 h ^ 2 / ξ = A ^ 2 / ξ + (ξ : ℝ)⁻¹ * m ^ 2 := by rw [h_step_13461]; ring
  linarith

end AuxNs231
end aux_sym_10033
end aux_sym_4249
