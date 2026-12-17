import Proofs.Matrix.MatrixSubmoduleComplex17
import Proofs.Matrix.MatrixComplexFilter9
import Proofs.Matrix.MatrixComplexFilter19
import Proofs.Matrix.MatrixLinIndepLinearMapLe
import Proofs.Matrix.MatrixSubgroupFinset

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_10278.aux_sym_7733
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665.P
open aux_sym_6671.aux_sym_10665 (aux_sym_364 auxDef_10560 aux_sym_120 aux_decl_156)
open aux_sym_6671.aux_sym_298.aux_sym_9507 (aux_lem_7335)
open W (auxDef_194 aux_sym_4831 aux_sym_1372)
variable {D : AuxStruct54}

theorem aux_iff_lem_1079 {Γ : Subgroup (aux_sym_5527 D.n)} {k : ℕ} {f : aux_sym_3583 D.n ℝ → ℂ} : aux_sym_4509 D Γ 1 k f ↔ f ∈ D.aux_sym_4913 ∧
    ∀ γ ∈ Γ, ∀ y ∈ D.X, f (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * f y := by
  have : aux_sym_4831 D (aux_sym_1372 1) = D.X := Set.sep_eq_self_iff_mem_true.2 fun y _ => (congrArg (· *ᵥ y) L.aux_eq_lem_4667).trans (one_mulVec y)
  simp only [aux_sym_4509, AuxNs462, this, mul_one, one_mul, forall_const]
  rfl
theorem eventually_filter_le_of_complex_lem_2 (cn : auxDef_10560) (a : D.AuxNs3719) {ψ : aux_sym_3583 D.n ℝ → ℂ} {k : ℕ} {S : ℝ} (h : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) →
    ‖val ψ k x (a.aux_sym_4347 fun j => I * t j)‖ ≤ S) : ∀ᶠ n : ℕ in atTop, ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ → aux_sym_47 γ y ∈ a.set →
      ‖ψ (aux_sym_47 γ y)‖ ≤ n * (1 + ‖y‖) ^ n := by
  obtain ⟨B, b, aux_sym_9577, hB⟩ := aux_sym_10665.Y.norm_le_lem_110 a cn
  obtain ⟨C₁, C1, h1⟩ := Z.aux_sym_9554.aux_decl_19 a
  obtain ⟨C₂, h2⟩ := Z.aux_sym_4567.aux_sym_376 cn D a
  filter_upwards [eventually_ge_atTop (b * k), tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (S * (B * (1 + C₁ + C₁ * |C₂|) ^ b) ^ k)] with n n1 aux_sym_6544 y hy γ g m
  have l := (h2 y hy γ g m).trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
  obtain ⟨t, t0, x, hx, tr⟩ := m
  have a1 := aux_sym_10665.Y.of_complex_lem_42 L.aux_lem_11768 a fun j => I * t j
  have v := h x hx t t0
  have S0 := (norm_nonneg _).trans v
  rw [val, aux_sym_10665.Y.aux_lem_30529 L.aux_lem_11768 (a.aux_sym_1588.2 hx) a1 tr, norm_div, norm_pow,
    div_le_iff₀ (pow_pos (norm_pos_iff.2 ((cn D).1 _ a1 x (a.aux_sym_1588.2 hx) _ tr).1) k)] at v
  have z : ‖fun j => I * t j‖ ≤ ‖t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => by
    rw [norm_mul, norm_I, one_mul, norm_real]; exact norm_le_pi_norm t j
  have z' : 1 + ‖fun j => I * t j‖ ≤ (1 + C₁ + C₁ * |C₂|) * (1 + ‖y‖) := by
    linarith [(h1 t t0 x hx _ tr).1, mul_le_mul_of_nonneg_left l C1.le, norm_nonneg y, mul_nonneg C1.le (norm_nonneg y)]
  refine (v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ((hB _ x (a.aux_sym_1588.2 hx)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) z' b) aux_sym_9577)) k) S0)).trans ?_
  rw [mul_pow _ (1 + ‖y‖), ← mul_assoc, mul_pow _ (_ ^ b), ← pow_mul, ← mul_assoc]
  exact mul_le_mul aux_sym_6544 (pow_le_pow_right₀ (aux_sym_95 y) n1) (by positivity) n.cast_nonneg

theorem aux_sym_10814 (cn : auxDef_10560) (aux_sym_1771 : aux_sym_298.auxDef_11976) (aux_sym_546 : H.auxDef_8329) : auxDef_8152 := fun D Γ Y k k' f g φ s b lv hf hg n0 hφ e => by
  rw [aux_iff_lem_1079] at hf hg ⊢
  obtain ⟨c, -⟩ := aux_sym_1771 D
  have h_step_5116 := (aux_lem_1976 cn aux_sym_1771 L.aux_lem_8125 D).2.2
  have aux_sym_1524 : ∀ {γ}, γ ∈ Γ → auxDef_4889 D.L D.y₀ γ := fun h => aux_lem_7335 (lv.1 h)
  have aux_sym_4847 : ∀ {γ}, auxDef_4889 D.L D.y₀ γ → ∀ y ∈ D.X, aux_sym_120 D γ (k + k') f y = aux_sym_120 D γ k φ y * aux_sym_120 D γ k' g y := fun a y hy => by
    rw [aux_sym_120, aux_sym_120, aux_sym_120, e _ (aux_sym_9938 a hy), pow_add, mul_div_mul_comm]
  have l : ∀ γ ∈ Γ, ∀ y ∈ D.X, φ (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ k * φ y := fun γ m y hy => (aux_iff_lem_1338 cn (aux_sym_1524 m) hy).1
    (aux_sym_10829 c (aux_lem_33222 cn c (aux_sym_1524 m) hφ) hφ hg.1.1 (fun y hy => by
      rw [← e y hy, ← (aux_iff_lem_1338 cn (aux_sym_1524 m) hy).2 (hf.2 γ m y hy), aux_sym_4847 (aux_sym_1524 m) y hy, (aux_iff_lem_1338 cn (aux_sym_1524 m) hy).2 (hg.2 γ m y hy)]) n0 y hy)
  refine ⟨⟨hφ, ?_⟩, l⟩
  have aux_sym_9569 : ∀ u w, (∀ γ ∈ Γ, ∀ y ∈ D.X, u (aux_sym_47 γ y) = D.aux_sym_9256 (aux_sym_364 D γ) y ^ w * u y) → ∀ δ ∈ D.aux_sym_5807 3, aux_sym_4191 (aux_sym_120 D δ w u) w Y.factorial :=
    fun u w h δ d γ m y hy => by
      have p := (Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd lv.2.1.ne' (mul_mem (mul_mem d m) (inv_mem d)) fun m m0 m1 =>
        Nat.dvd_factorial m0 (m1.trans lv.2.2)).1
      rw [aux_sym_686 cn (aux_lem_7335 (pow_mem m _)) hy, ← aux_decl_94 cn (aux_sym_1524 p) (aux_lem_7335 d) (h _ p) hy, conj_pow, inv_mul_cancel_right]
  obtain ⟨𝒞, fin, aux_sym_8744, aux_sym_5928⟩ := aux_sym_546 D
  have : Finite (D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3)) := Nat.finite_of_card_ne_zero lv.2.1.ne'
  obtain ⟨n, hn⟩ := (eventually_all.2 fun q : D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3) => (eventually_all_finite fin).2 fun a ha => by
    have d := (q.out⁻¹).2
    have t := aux_lem_7335 d
    obtain ⟨S, hS⟩ := aux_sym_722 a cn c Y.factorial_pos (aux_lem_33222 cn c t hφ) ((h_step_5116 _ _ f t).1 hf.1) ((h_step_5116 _ _ g t).1 hg.1) (aux_sym_9569 φ k l _ d)
      (aux_sym_9569 f _ hf.2 _ d) (aux_sym_9569 g _ hg.2 _ d) (aux_sym_4847 t) (by
        obtain ⟨y, hy, n⟩ := n0
        obtain ⟨x, hx, rfl⟩ := t.2.ge hy
        exact ⟨x, hx, div_ne_zero n (pow_ne_zero _ (aux_sym_8275 cn t hx).1)⟩) s b (aux_sym_8744 a ha)
    exact eventually_filter_le_of_complex_lem_2 cn a hS : ∀ᶠ n : ℕ in atTop, ∀ q : D.aux_sym_5807 3 ⧸ Γ.subgroupOf (D.aux_sym_5807 3), ∀ a ∈ 𝒞, ∀ y ∈ D.X, ∀ γ, auxDef_4889 D.L D.y₀ γ →
      aux_sym_47 γ y ∈ a.set → ‖aux_sym_120 D (q.out⁻¹ : D.aux_sym_5807 3) k φ (aux_sym_47 γ y)‖ ≤ n * (1 + ‖y‖) ^ n).exists
  obtain ⟨C, r, C0, hC⟩ := norm_le_lem_72 (D := D) cn
  refine ⟨C ^ k * n, r * k + n, fun y hy => ?_⟩
  obtain ⟨γ, m, a, ha, p⟩ := aux_sym_5928 y hy
  obtain ⟨h, aux_sym_8600⟩ := QuotientGroup.mk_out_eq_mul (Γ.subgroupOf (D.aux_sym_5807 3)) ⟨γ, m⟩
  have v := hn (QuotientGroup.mk ⟨γ, m⟩) a ha y hy γ (aux_lem_7335 m) p
  have hi : (((⟨γ, m⟩ * h.1)⁻¹ : D.aux_sym_5807 3) : aux_sym_5527 D.n) * γ ∈ Γ := by
    rw [Subgroup.coe_inv, Subgroup.coe_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    exact inv_mem h.2
  rw [aux_sym_8600, aux_sym_686 cn (aux_lem_7335 m) hy, (aux_iff_lem_1338 cn (aux_sym_1524 hi) hy).2 (l _ hi y hy), norm_mul, norm_pow] at v
  refine (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (n := k) (hC γ (aux_lem_7335 m) y hy))).trans ?_
  rw [mul_pow, mul_assoc, pow_add, mul_mul_mul_comm, pow_mul, ← mul_pow C]
  exact mul_le_mul_of_nonneg_left v (by positivity)

end aux_sym_6671.aux_sym_10278.aux_sym_7733
