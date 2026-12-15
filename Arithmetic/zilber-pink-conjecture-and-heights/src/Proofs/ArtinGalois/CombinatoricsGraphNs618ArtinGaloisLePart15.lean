module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs718
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville AnalyticZeroFree

theorem artin_galois_le_of_galois_lem (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (c₁ k : ℕ) (hc₁ : 1 ≤ c₁)
    (hk : 1 ≤ k) :
    ∃ c : ℕ, ∀ (w : CombinatoricsGraphNs232 L) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), w.ArtinGaloisNs1530 c sc g → ∃ sc' : CoreArithmeticNs3364,
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ k ∧
      sc'.τ ≤ sc.τ ∧ g.β⁻¹ ≤ sc'.τ ∧ sc'.τ ≤ (sc'.T ^ c₁)⁻¹ ∧
      sc'.e = (sc'.T ^ c₁)⁻¹ ∧ sc'.T ^ c₁ * sc.e ≤ sc'.e ∧
      sc'.T ^ c₁ * sc.G ≤ sc'.G ∧ (g.β * sc'.T) ^ c₁ ≤ sc'.G ∧ w.ArtinGaloisNs1530 c₁ sc' g := by
  refine ⟨45 * k * c₁ + 5 * k, fun w sc g h_step_hyp_21180 => ?_⟩
  obtain ⟨hR, -, h_step_hyp_32486, prop_fld_2202⟩ := h_step_hyp_21180
  obtain ⟨⟨he, hτ⟩, hK, matrix_linear_eq_lem_5150, h_step_hyp_55652, h_le_hyp_10894, h_mem_hyp_2684, hlo, h_step_hyp_14172, hY⟩ := hR
  have core_arithmetic_exists_lem_758 : k ≠ 0 := by omega
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hmono : ∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b := fun h => pow_le_pow_right₀ val_fld_5822 h
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_55652
  have h_ne_zero_hyp_1696 : (0 : ℝ) < g.β := g.val_fld_5168
  have h_le_hyp_5008 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have h_finrank_submodule_eq_hyp_2 : ∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b :=
    fun h => pow_le_pow_right₀ h_le_hyp_5008 h
  have h_cont_hyp_248 : k * c₁ ≤ 45 * k * c₁ + 5 * k := by nlinarith
  have h_mem_hyp_1064 : (sc.T ^ k) ^ c₁ ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul]; exact hmono h_cont_hyp_248
  have h1 : (sc.T ^ k) ^ c₁ ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h2 : (sc.T ^ k) ^ (4 * c₁ + 4) ≤ g.β := by
    rw [← pow_mul]; exact le_trans (hmono (by nlinarith)) h_step_hyp_55652
  have h4 : (g.β * sc.T ^ k) ^ c₁ ≤ (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc (g.β * sc.T ^ k) ^ c₁ ≤ ((g.β * sc.T) ^ k) ^ c₁ := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_hyp_2972 core_arithmetic_exists_lem_758
      _ = (g.β * sc.T) ^ (k * c₁) := by rw [← pow_mul]
      _ ≤ _ := h_finrank_submodule_eq_hyp_2 h_cont_hyp_248
  have h5 : ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 ≤
      (g.β * sc.T) ^ (45 * k * c₁ + 5 * k) := by
    calc ((g.β * sc.T ^ k) ^ c₁ * (sc.T ^ k) ^ c₁) ^ 20 = (g.β * sc.T ^ (2 * k)) ^ (20 * c₁) := by
          rw [← mul_pow, pow_mul]; ring
      _ ≤ ((g.β * sc.T) ^ (2 * k)) ^ (20 * c₁) := by
          gcongr; rw [mul_pow]; gcongr; exact le_self_pow₀ h_le_hyp_2972 (by omega)
      _ = (g.β * sc.T) ^ (2 * k * (20 * c₁)) := by rw [← pow_mul]
      _ ≤ _ := h_finrank_submodule_eq_hyp_2 (by nlinarith)
  have h_mem_hyp_2734 : sc.T ≤ sc.T ^ k := le_self_pow₀ val_fld_5822 core_arithmetic_exists_lem_758
  have hX1 : (1 : ℝ) ≤ (sc.T ^ k) ^ c₁ := one_le_pow₀ (one_le_pow₀ val_fld_5822)
  have h_step_hyp_61424 : (0 : ℝ) < (sc.T ^ k) ^ c₁ := lt_of_lt_of_le one_pos hX1
  have h_le_hyp_470 : sc.T ^ k ≤ (sc.T ^ k) ^ c₁ := le_self_pow₀ (one_le_pow₀ val_fld_5822) (by omega)
  have he0 : 0 < sc.e := sc.polynomial_rings_lt_lem_40
  have h_ne_zero_hyp_1506 : 0 ≤ sc.G := le_trans (by linarith [sc.artin_galois_le_lem_1846]) sc.polynomial_rings_le_lem_1844
  have h_lt_hyp_112 : (0 : ℝ) < sc.T ^ (45 * k * c₁ + 5 * k) := pow_pos val_fld_2864 _
  have hinv : sc.T ^ (45 * k * c₁ + 5 * k) ≤ sc.e⁻¹ := by
    rw [le_inv_comm₀ h_lt_hyp_112 he0]; exact he
  have h3 : ((sc.T ^ k) ^ c₁) ^ 2 ≤ sc.T ^ (45 * k * c₁ + 5 * k) := by
    rw [← pow_mul, ← pow_mul]; exact hmono (by nlinarith)
  have hYX : ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ 1 := by
    calc ((sc.T ^ k) ^ c₁) ^ 2 * sc.e ≤ sc.T ^ (45 * k * c₁ + 5 * k) * sc.e := by gcongr
      _ ≤ sc.e⁻¹ * sc.e := by gcongr
      _ = 1 := inv_mul_cancel₀ he0.ne'
  have h_le_hyp_9388 : sc.T ^ k ≤ max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) := by
    refine le_trans ?_ (le_max_right _ _)
    calc sc.T ^ k ≤ g.β * sc.T ^ k := le_mul_of_one_le_left (by positivity) h_le_hyp_2972
      _ ≤ (g.β * sc.T ^ k) ^ c₁ := le_self_pow₀ (by nlinarith [one_le_pow₀ (n := k) val_fld_5822]) (by omega)
  have h_le_hyp_3706 : g.β⁻¹ ≤ (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 := by
    have : (((sc.T ^ k) ^ c₁)⁻¹ / sc.T ^ k) ^ 4 = ((sc.T ^ k) ^ (4 * c₁ + 4))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, ← inv_pow, ← pow_mul]; ring_nf
    rw [this]; exact inv_anti₀ (by positivity) h2
  have hΛ : (max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) / ((sc.T ^ k) ^ c₁)⁻¹) ^ 20 ≤
      sc.ω.Λ := by
    rw [div_inv_eq_mul]
    rcases le_total ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁) with hm | hm
    · rw [max_eq_right hm]; exact h5.trans h_mem_hyp_2684
    · rw [max_eq_left hm]
      refine le_trans ?_ sc.prop_fld_1558
      gcongr
      rw [le_div_iff₀ he0]
      calc (sc.T ^ k) ^ c₁ * sc.G * (sc.T ^ k) ^ c₁ * sc.e = sc.G * (((sc.T ^ k) ^ c₁) ^ 2 * sc.e) := by
            ring
        _ ≤ sc.G * 1 := by gcongr
        _ = sc.G := mul_one _
  let sc' : CoreArithmeticNs3364 :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ k, e := ((sc.T ^ k) ^ c₁)⁻¹, τ := g.β⁻¹,
      G := max ((sc.T ^ k) ^ c₁ * sc.G) ((g.β * sc.T ^ k) ^ c₁), lo := sc.lo, Y := sc.Y,
      computable_exists_lem_38 := sc.computable_exists_lem_38, core_arithmetic_le_lem_838 := sc.core_arithmetic_le_lem_838, log_le_fld_60 := sc.log_le_fld_60.trans h_mem_hyp_2734,
      artin_galois_le_lem_1846 := sc.artin_galois_le_lem_1846.trans h_mem_hyp_2734, polynomial_rings_le_lem_1844 := h_le_hyp_9388, polynomial_rings_lt_lem_40 := inv_pos.mpr h_step_hyp_61424,
      tot_deg_le_lem_36 := by rw [one_div]; exact inv_anti₀ (by positivity) h_le_hyp_470, core_arithmetic_lt_lem_244 := inv_pos.mpr h_ne_zero_hyp_1696,
      prop_fld_2020 := h_le_hyp_3706, prop_fld_1558 := hΛ }
  have hζ : (sc.T ^ (45 * k * c₁ + 5 * k))⁻¹ ≤ ((sc.T ^ k) ^ c₁)⁻¹ := inv_anti₀ h_step_hyp_61424 h_mem_hyp_1064
  have hW : ArtinGaloisNs1314 c₁ sc' g sc'.T :=
    ⟨hK.trans h_mem_hyp_2734, matrix_linear_eq_lem_5150.trans h_mem_hyp_2734, h1, h4.trans h_le_hyp_10894, h4.trans h_mem_hyp_2684, hlo, fun P hP => by
      obtain ⟨ha, hb⟩ := h_step_hyp_14172 P hP
      refine ⟨ha, hb.trans ?_⟩
      gcongr, hY⟩
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, hτ, le_rfl, inv_anti₀ (by positivity) h1, rfl, ?_, le_max_left _ _,
    le_max_right _ _, ⟨⟨le_rfl, le_rfl⟩, hW⟩, hW, CombinatoricsGraphNs232.ArtinGaloisNs718.mono w hζ h_step_hyp_32486, prop_fld_2202.trans h_mem_hyp_2734⟩
  show (sc.T ^ k) ^ c₁ * sc.e ≤ ((sc.T ^ k) ^ c₁)⁻¹
  have h_mem_hyp_3608 : (sc.T ^ k) ^ c₁ ≠ 0 := h_step_hyp_61424.ne'
  calc (sc.T ^ k) ^ c₁ * sc.e = ((sc.T ^ k) ^ c₁) ^ 2 * sc.e * ((sc.T ^ k) ^ c₁)⁻¹ := by
        first | (field_simp; ring) | field_simp
    _ ≤ 1 * ((sc.T ^ k) ^ c₁)⁻¹ := by gcongr
    _ = ((sc.T ^ k) ^ c₁)⁻¹ := one_mul _

end AnalyticZeroFree.Field.Quantitative
