import Proofs.Matrix.MatrixLinearMapComplexLe5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.Z.aux_sym_4567
open Matrix Complex Filter Topology Metric aux_sym_6671.L
open aux_sym_6671.N (AuxNs120 complexDef_122)
open aux_sym_6671.aux_sym_10665 (aux_sym_4497 aux_decl_156)
open aux_sym_6671.H
variable {D : AuxStruct54}

theorem norm_exp_le_of_complex_lem (sys : auxDef_11178) (aux_sym_10790 : complexNormExpDef_22) {κ : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (hb : D.Base 3 θ 𝒯) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ D.X, Real.exp (-(C * (1 + ‖y‖))) ≤ complexNormFinsetDef_15 D θ 𝒯 y := by
  obtain ⟨𝒞, fin, aux_sym_5928, -⟩ := hb.low
  have k : ∀ᶠ C : ℝ in atTop, ∀ c ∈ 𝒞, ∀ y ∈ D.X, ∀ γ ∈ D.aux_sym_5807 3, aux_sym_47 γ y ∈ c.set →
      Real.exp (-(C * (1 + ‖y‖))) ≤ complexNormFinsetDef_15 D θ 𝒯 y := (eventually_all_finite fin).2 fun c _ => by
    obtain ⟨C₁, h1⟩ := sys D c
    obtain ⟨C₂, p2, h2⟩ := aux_sym_10790 D κ θ 𝒯 hb c
    filter_upwards [eventually_ge_atTop (C₂ * (1 + C₁))] with C hC y hy γ hγ m
    rw [← eq_of_complex_finset_lem hb hy hγ]
    refine (Real.exp_le_exp.2 (neg_le_neg ?_)).trans (h2 _ m).1
    have a := mul_le_mul_of_nonneg_left (h1 y hy γ (aux_sym_298.aux_sym_9507.aux_lem_7335 hγ) m) p2.le
    have b := mul_le_mul_of_nonneg_right hC (by positivity : 0 ≤ 1 + ‖y‖)
    linarith [mul_nonneg p2.le (norm_nonneg y)]
  obtain ⟨C, C0, hC⟩ := ((eventually_gt_atTop 0).and k).exists
  exact ⟨C, C0, fun y hy => let ⟨γ, hγ, c, hc, m⟩ := aux_sym_5928 y hy; hC c hc y hy γ hγ m⟩

theorem aux_lem_23482 : auxDef_2199 := fun _ aux_sym_546 sys aux_sym_10790 D κ _ θ 𝒯 hb m => by
  obtain ⟨𝒞, fin, aux_sym_8744, aux_sym_5928⟩ := aux_sym_546 D
  obtain ⟨C, C0, low⟩ := norm_exp_le_of_complex_lem sys aux_sym_10790 hb
  have k : ∀ᶠ k : ℕ in atTop, ∀ c ∈ 𝒞, ∃ α, aux_sym_8996 D k.factorial α ∧ ∀ y ∈ D.X, y ∈ c.set →
      1 / ((k : ℝ) + 1) * complexNormFinsetDef_15 D θ 𝒯 y ≤ complexNormFinsetDef_15 D θ 𝒯 (aux_sym_192 D α y) ^ m := (eventually_all_finite fin).2 fun c hc => by
    obtain ⟨C₂, p2, h2⟩ := aux_sym_10790 D κ θ 𝒯 hb c
    obtain ⟨α, B, iso, hB⟩ := aux_sym_719 (aux_sym_8744 c hc) (ε := ((m + 1) * C * C₂)⁻¹) (by positivity)
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (α i j).den,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (ge_mem_nhds (by positivity : 0 < Real.exp (-(m * (C * (1 + B)))) / C₂))] with k aux_sym_5336 aux_sym_5555
    refine ⟨α, ⟨iso, fun i j => Nat.dvd_factorial (α i j).den_pos (aux_sym_5336 i j)⟩, fun y hy hs => ?_⟩
    refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le (low _ (iso.2.2.2 y hy)) m)
    refine (mul_le_mul_of_nonneg_left (h2 y hs).2 (by positivity)).trans ((mul_le_mul_of_nonneg_right aux_sym_5555 (by positivity)).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ p2.ne', ← Real.exp_add, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have a := mul_le_mul_of_nonneg_left (hB y hs) (by positivity : 0 ≤ m * C)
    have b : (m + 1) * C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) = ‖y‖ / C₂ := by field_simp
    have d : 0 ≤ C * (((m + 1) * C * C₂)⁻¹ * ‖y‖) := by positivity
    change _ ≤ m * -(C * (1 + ‖aux_sym_192 D α y‖))
    generalize ((m + 1) * C * C₂)⁻¹ * ‖y‖ = w at a b d
    linarith
  obtain ⟨k, hk⟩ := k.exists
  refine ⟨k.factorial, 1 / ((k : ℝ) + 1), k.factorial_pos, by positivity, fun y hy => ?_⟩
  obtain ⟨γ, hγ, c, hc, hs⟩ := aux_sym_5928 y hy
  obtain ⟨α, a, b⟩ := hk c hc
  refine ⟨α * aux_sym_5088 γ, aux_lem_28067 a (aux_sym_298.aux_sym_9507.aux_lem_7335 hγ), ?_⟩
  rw [aux_eq_lem_7574, ← eq_of_complex_finset_lem hb hy hγ]
  exact b _ (aux_sym_298.aux_sym_9507.aux_sym_9938 (aux_sym_298.aux_sym_9507.aux_lem_7335 hγ) hy) hs

end aux_sym_6671.Z.aux_sym_4567
