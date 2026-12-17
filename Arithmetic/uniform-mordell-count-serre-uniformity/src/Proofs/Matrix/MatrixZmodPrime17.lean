module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Real Matrix UpperHalfPlane Function.Periodic

namespace MatrixZmodNs

theorem prod_lem_104 (g : ℤ → ℝ) (hg0 : ∀ j, 0 ≤ g j) (hg : Summable g) :
    ∀ k : ℕ, Summable fun v : Fin k → ℤ => ∏ i, g (v i)
  | 0 => Summable.of_finite
  | k + 1 => by
    have h := Summable.mul_of_nonneg hg (prod_lem_104 g hg0 hg k) (fun j => hg0 j)
      (fun v => Finset.prod_nonneg fun i _ => hg0 (v i))
    refine (Equiv.summable_iff (Fin.consEquiv fun _ : Fin (k + 1) => ℤ)).mp (h.congr fun w => ?_)
    simp [Fin.consEquiv_apply, Fin.prod_univ_succ]

theorem aux_lem_15832 {T : ℝ} (hT : 0 < T) :
    Summable fun v : Fin 3 → ℤ => Real.exp (-π * (T * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  have h1 : Summable fun j : ℤ => Real.exp (-π * (T * (j : ℝ) ^ 2)) := by
    refine (summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0).congr fun j => ?_
    simp only [pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
  refine (prod_lem_104 _ (fun j => (Real.exp_pos _).le) h1 3).congr fun v => ?_
  rw [← Real.exp_sum]
  congr 1
  simp only [dotProduct]
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

noncomputable def aux_sym_8395 (p : ℕ) (κ : (Fin 3 → ℤ) → ℤ) (τ : ℂ) (x : Fin 3 → ZMod p)
    (v : Fin 3 → ℤ) : ℂ :=
  if (fun i => (v i : ZMod p)) = x then
    κ v * Complex.exp (2 * π * Complex.I * τ * (v ⬝ᵥ v : ℤ) / (48 * p)) else 0

theorem sum_eq_of_zmod_lem_11 {p : ℕ} [Fact p.Prime] (κ : (Fin 3 → ℤ) → ℤ) (τ : ℍ)
    (x : Fin 3 → ZMod p) : aux_sym_5297 κ τ x = ∑' v, aux_sym_8395 p κ τ x v := rfl

theorem complex_norm_lem_9 (p : ℕ) (hp : p ≠ 0) (τ : ℂ) (N : ℤ) :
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

theorem aux_le_lem_3591 {n : ℕ} {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ) (v : Fin 3 → ℤ) :
    |κ v| ≤ 1 := by
  have h : κ v ^ 2 ≤ 1 := by
    rw [hκ.1 v]
    split_ifs <;> norm_num
  rw [abs_le]
  constructor <;> nlinarith

theorem norm_le_lem_200 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ)
    (τ : ℂ) (x : Fin 3 → ZMod p) (v : Fin 3 → ℤ) :
    ‖aux_sym_8395 p κ τ x v‖ ≤ Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) := by
  unfold aux_sym_8395
  split_ifs
  · rw [norm_mul, complex_norm_lem_9 p hp]
    have hk : ‖(κ v : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast aux_le_lem_3591 hκ v
    calc ‖(κ v : ℂ)‖ * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ)))
        ≤ 1 * Real.exp (-π * (τ.im / (24 * p) * ((v ⬝ᵥ v : ℤ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hk (Real.exp_pos _).le
      _ = _ := one_mul _
  · simpa using (Real.exp_pos _).le

theorem aux_lem_21798 {p n : ℕ} (hp : p ≠ 0) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) {τ : ℂ} (hτ : 0 < τ.im) (x : Fin 3 → ZMod p) :
    Summable fun v => ‖aux_sym_8395 p κ τ x v‖ := by
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
  exact Summable.of_nonneg_of_le (fun v => norm_nonneg _) (norm_le_lem_200 hp hκ τ x)
    (aux_lem_15832 (by positivity))

def aux_sym_327 (n : ℕ) (v : Fin 3 → ℤ) : ℕ := ((v ⬝ᵥ v - 2 * n) / 48).toNat

theorem aux_le_lem_4371 (v : Fin 3 → ℤ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

theorem aux_eq_lem_1172 {n : ℕ} (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ} (hκ : complexExpSumDef_7 n κ)
    {v : Fin 3 → ℤ} (aux_sym_6589 : κ v ≠ 0) : v ⬝ᵥ v = 48 * (aux_sym_327 n v : ℤ) + 2 * n := by
  have hsq : κ v ^ 2 ≠ 0 := pow_ne_zero 2 aux_sym_6589
  rw [hκ.1 v] at hsq
  split_ifs at hsq with hc
  · obtain ⟨c, hc'⟩ := hc.2.symm.dvd
    have h0 := aux_le_lem_4371 v
    have hc0 : 0 ≤ c := by omega
    unfold aux_sym_327
    rw [hc', Int.mul_ediv_cancel_left _ (by norm_num), Int.toNat_of_nonneg hc0]
    omega
  · exact absurd rfl hsq

theorem finset_mem_lem_25 {v : Fin 3 → ℤ} {N : ℤ} (h : v ⬝ᵥ v = N) :
    v ∈ Fintype.piFinset fun _ => Finset.Icc (-N) N := by
  rw [Fintype.mem_piFinset]
  intro i
  have hi : v i * v i ≤ N := h ▸ Finset.single_le_sum (f := fun j => v j * v j)
    (fun j _ => mul_self_nonneg (v j)) (Finset.mem_univ i)
  have h1 := Int.le_self_sq (v i)
  have h2 := Int.le_self_sq (-v i)
  rw [Finset.mem_Icc]
  constructor <;> nlinarith

noncomputable def finsetDef_107 (p n : ℕ) (x : Fin 3 → ZMod p) (m : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(48 * m + 2 * n : ℤ)) (48 * m + 2 * n)).filter
    fun v => v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x

theorem aux_lem_28549 {p n : ℕ} {x : Fin 3 → ZMod p} {m : ℕ} {v : Fin 3 → ℤ} :
    v ∈ finsetDef_107 p n x m ↔ v ⬝ᵥ v = 48 * m + 2 * n ∧ (fun i => (v i : ZMod p)) = x := by
  unfold finsetDef_107
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨finset_mem_lem_25 h.1, h⟩⟩

theorem complex_exp_eq_lem_8 {p : ℕ} (hp : p ≠ 0) (n m : ℕ) (τ : ℂ) :
    Complex.exp (2 * π * Complex.I * τ * ((48 * m + 2 * n : ℤ) : ℂ) / (48 * p)) /
      qParam (24 * p) τ ^ n = qParam p τ ^ m := by
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp
  simp only [qParam, ← Complex.exp_nat_mul, ← Complex.exp_sub]
  congr 1
  push_cast
  field_simp
  ring

theorem complex_indicator_mem_of_zmod_lem {p n : ℕ} (hp : p ≠ 0) (hn : n ≤ 19) {κ : (Fin 3 → ℤ) → ℤ}
    (hκ : complexExpSumDef_7 n κ) (τ : ℂ) (x : Fin 3 → ZMod p) (m : ℕ) (v : Fin 3 → ℤ) :
    (aux_sym_327 n ⁻¹' {m}).indicator (fun v => aux_sym_8395 p κ τ x v / qParam (24 * p) τ ^ n) v =
      if v ∈ finsetDef_107 p n x m then (κ v : ℂ) * qParam p τ ^ m else 0 := by
  by_cases hs : v ∈ finsetDef_107 p n x m
  · simp only [hs, ↓reduceIte]
    obtain ⟨h_step_16954, hx⟩ := aux_lem_28549.1 hs
    have aux_sym_8921 : aux_sym_327 n v = m := by
      unfold aux_sym_327
      rw [h_step_16954]
      omega
    rw [Set.indicator_of_mem (by simpa using aux_sym_8921)]
    simp only [aux_sym_8395, hx, ↓reduceIte]
    rw [h_step_16954, mul_div_assoc]
    push_cast
    rw [← complex_exp_eq_lem_8 hp n m τ]
    push_cast
    rfl
  · simp only [hs, ↓reduceIte]
    by_cases aux_sym_8921 : aux_sym_327 n v = m
    · rw [Set.indicator_of_mem (by simpa using aux_sym_8921)]
      by_cases hx : (fun i => (v i : ZMod p)) = x
      · by_cases hk : κ v = 0
        · simp [aux_sym_8395, hx, hk]
        · exact absurd (aux_lem_28549.2 ⟨by rw [aux_eq_lem_1172 hn hκ hk, aux_sym_8921], hx⟩) hs
      · simp [aux_sym_8395, hx]
    · exact Set.indicator_of_notMem (by simpa using aux_sym_8921) _

end MatrixZmodNs

open MatrixZmodNs in
theorem aux_lem_15577 : zmodPrimeComplexDef_9 := by
  intro p n _ κ _ hn hκ x
  have h_step_8955 : n ≤ 19 := by omega
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  refine ⟨fun m => ∑ v ∈ finsetDef_107 p n x m, κ v, fun τ => ?_, ?_⟩
  · have hF : Summable fun v => ‖aux_sym_8395 p κ τ x v / qParam (24 * p) τ ^ n‖ := by
      simpa [norm_div] using
        (aux_lem_21798 hp hκ τ.im_pos x).div_const ‖qParam (24 * p) (τ : ℂ) ^ n‖
    have h_step_3908 : HasSum (fun v => aux_sym_8395 p κ τ x v / qParam (24 * p) τ ^ n)
        (aux_sym_5297 κ τ x / qParam (24 * p) τ ^ n) := by
      rw [sum_eq_of_zmod_lem_11]
      exact (summable_norm_iff.mp (aux_lem_21798 hp hκ τ.im_pos x)).hasSum.div_const _
    have h_step_23817 : ∀ m, ∑' v : ↑(aux_sym_327 n ⁻¹' {m}), aux_sym_8395 p κ τ x v / qParam (24 * p) τ ^ n =
        ((∑ v ∈ finsetDef_107 p n x m, κ v : ℤ) : ℂ) * qParam p τ ^ m := by
      intro m
      rw [tsum_subtype (aux_sym_327 n ⁻¹' {m})
          (fun v => aux_sym_8395 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n),
        tsum_congr (complex_indicator_mem_of_zmod_lem hp h_step_8955 hκ τ x m),
        tsum_eq_sum (s := finsetDef_107 p n x m) (fun v aux_sym_6589 => by simp [aux_sym_6589]),
        Finset.sum_ite_mem, Finset.inter_self, ← Finset.sum_mul]
      push_cast
      rfl
    have h_step_54765 : ∀ m, ∑' v : ↑(aux_sym_327 n ⁻¹' {m}), ‖aux_sym_8395 p κ τ x v / qParam (24 * p) τ ^ n‖ =
        ∑ v ∈ finsetDef_107 p n x m, ‖(κ v : ℂ) * qParam p τ ^ m‖ := by
      intro m
      rw [tsum_subtype (aux_sym_327 n ⁻¹' {m})
        (fun v => ‖aux_sym_8395 p κ τ x v / qParam (24 * p) (τ : ℂ) ^ n‖)]
      rw [tsum_congr fun v => (norm_indicator_eq_indicator_norm _ v).symm]
      rw [tsum_congr fun v => congrArg norm (complex_indicator_mem_of_zmod_lem hp h_step_8955 hκ τ x m v)]
      rw [tsum_eq_sum (s := finsetDef_107 p n x m) (fun v aux_sym_6589 => by simp [aux_sym_6589])]
      exact Finset.sum_congr rfl fun v aux_sym_6589 => by simp [aux_sym_6589]
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun m => norm_nonneg _) (fun m => ?_)
        (hF.hasSum.tsum_fiberwise (aux_sym_327 n)).summable
      rw [h_step_54765 m]
      show ‖((∑ v ∈ finsetDef_107 p n x m, κ v : ℤ) : ℂ) * _‖ ≤ _
      push_cast
      rw [Finset.sum_mul]
      exact norm_sum_le _ _
    · convert h_step_3908.tsum_fiberwise (aux_sym_327 n) using 1
      funext m
      rw [h_step_23817 m]
  · exact (finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by
      rw [aux_lem_28549]
      simp).symm

end aux_sym_5167.AuxNs105.aux_sym_66
