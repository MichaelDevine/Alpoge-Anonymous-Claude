import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.MvPolynomial.MvpolyMatrixComplex62
import Proofs.Matrix.MatrixLinearMapNormIff

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs3530.AuxNs5833
open Matrix aux_sym_6671 AuxNs475 Filter Metric aux_sym_298.aux_sym_3719

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem aux_sym_10648 (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : aux_sym_3583 n ℝ, C * (1 + ‖y‖) ^ e ≤ aux_sym_3388.aux_sym_68 b y := by
  filter_upwards [eventually_ge_atTop (e + 1), aux_sym_10648 C] with b l k y
  refine le_trans ?_ (aux_sym_3388.norm_le_lem_214 l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem aux_sym_373 {T j y w : ℝ} (aux_sym_8380 : 0 ≤ T) (aux_sym_3336 : 0 ≤ j) (aux_sym_3129 : 0 ≤ y) (aux_sym_6643 : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg aux_sym_8380 aux_sym_3336
  have b := mul_nonneg aux_sym_8380 aux_sym_3129
  have c := mul_nonneg a aux_sym_3129
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) aux_sym_6643]

section
variable {n : ℕ} {L : MatrixSumStruct n} {J : aux_sym_3583 n ℝ} (aux_sym_5952 : J ∈ aux_sym_8060 L)
include aux_sym_5952
theorem aux_sym_1850 : ∃ C : ℝ, 0 < C ∧ ∀ (b : aux_sym_3583 n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.aux_decl_65 L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := norm_le_lem_68 aux_sym_5952.2
  obtain ⟨B, aux_sym_9577, hB⟩ := aux_sym_8406 (aux_sym_6129 L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have aux_sym_7635 := aux_le_lem_9296 aux_sym_5952 h y
  have aux_sym_4725 : 0 ≤ aux_sym_6129 L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (aux_sym_4277 _ _).symm ▸ aux_sym_5952.2.posSemidef.dotProduct_mulVec_nonneg _
  have aux_sym_5959 := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have aux_sym_6145 : s * ‖y‖ ^ 2 ≤ aux_sym_6129 L J y y := (aux_sym_4277 y y).symm ▸ hs y
  simp only [aux_sym_298.aux_sym_3719.aux_sym_8511, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    aux_eq_lem_9660 aux_sym_5952 (ad L ℝ b *ᵥ y) y] at aux_sym_7635 aux_sym_4725 aux_sym_5959
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left aux_sym_5959 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left aux_sym_6145 e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem aux_sym_10973 : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.aux_decl_65 L J, ∀ b' ∈ Lie.aux_decl_65 L J, C * (1 + ‖Lie.AuxNs3026 L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.AuxNs3026 L J b' - Lie.AuxNs3026 L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := aux_sym_9054 aux_sym_5952 aux_sym_6671.L.aux_lem_14089
  obtain ⟨C, C0, k⟩ := aux_sym_1850 aux_sym_5952
  obtain ⟨A, aux_sym_2105, hA⟩ := norm_le_lem_266 L
  obtain ⟨δ, d0, d1, aux_sym_572⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := aux_decl_26 m
  have e' := aux_decl_26 m'
  have h := h b m
  generalize Lie.AuxNs3026 L J b = y at *
  generalize Lie.AuxNs3026 L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right aux_sym_572 n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (aux_sym_2281.B.aux_sym_5248 L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine aux_sym_373 (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem aux_sym_3452 {D : AuxStruct54} (c : aux_sym_298.AuxStruct68 D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (aux_sym_9569 b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := aux_sym_6549 c L.aux_lem_25823 L.aux_lem_31058 L.aux_lem_14089
  obtain ⟨C, C0, hC⟩ := aux_sym_10973 D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (aux_sym_298.aux_sym_9507.linearMapComplexDef_32 D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, aux_sym_10648 R] with b h1 h2 h3 y m
  obtain ⟨m1, aux_sym_1112, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : aux_sym_3388.aux_sym_68 b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) aux_sym_3388.aux_lt_lem_489.le).trans_eq (mul_inv_cancel₀ aux_sym_3388.aux_lt_lem_489.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, aux_sym_1112, lt_div_iff₀ (by positivity)]
    linarith)
  have u := aux_sym_165 c L.aux_lem_25823 L.aux_lem_31058 m1
  have u' := aux_sym_165 c L.aux_lem_25823 L.aux_lem_31058 o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, aux_sym_1112, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem aux_sym_1930 {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) (e : aux_sym_3583 D.n ℂ) : 0 ≤ aux_sym_228 D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.aux_sym_6532 y *ᵥ x := (aux_sym_10665.P.aux_sym_283 h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [aux_sym_228, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem aux_lem_27734 (c2 : aux_sym_2962.auxDef_8715) (tr : auxDef_13267) (aux_sym_5355 : auxDef_9717) : auxDef_12761 := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := aux_sym_4730.aux_sym_5800.aux_lem_5512 D
  obtain ⟨e, Ψ, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_sym_5355 D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, aux_sym_10648 ‖D.y₀‖, aux_sym_3452 K.toAuxStruct68,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (aux_sym_10648 ‖K.A p i‖).and (aux_sym_10648 ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (aux_sym_10648 ‖e i j‖).and (aux_sym_10648 ‖Ψ i j‖)] with b l1 aux_sym_1247 aux_sym_2187 aux_sym_3490 aux_sym_10256 aux_sym_6523 aux_sym_2344 h_step_23250
  refine ⟨⟨⟨l1, aux_sym_1247, aux_sym_6523⟩, fun β z ρ m a t u => aux_sym_4730.aux_sym_5800.aux_sym_3812 (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) aux_sym_2187) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (aux_sym_1930 m _))⟩, ⟨aux_sym_3490, aux_sym_2344⟩, aux_sym_10256, e, Ψ, e1, e2, aux_sym_7858, aux_sym_755, h_step_23250⟩

end aux_sym_4729.AuxNs3530.AuxNs5833
