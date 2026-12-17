import Proofs.Topology.ZmodPrimeFilter10

open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118 aux_sym_5829)
open aux_sym_5167.aux_sym_2357 (AuxNs34 aux_decl_268 aux_sym_36 aux_sym_5656 AuxNs336)

namespace AuxNs3746

theorem aux_le_lem_260 {t l : ℝ} (ht : 1 ≤ t) (hl : 0 ≤ l) : l / 2 ≤ lo (t⁻¹ ^ 2) l := by
  have h : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ht)
  rw [lo]
  nlinarith

theorem aux_sym_2842 {t l : ℝ} (ht : 10 ^ 6 ≤ t) (hl : t ^ 20 ≤ l) :
    14 / lo (t⁻¹ ^ 2) l + 3 * t⁻¹ ^ 8 ≤ auxDef_5248 t / 2 := by
  have t0 : 0 < t := by linarith
  have t1 : 1 ≤ t := by linarith
  have hlo : t ^ 20 / 2 ≤ lo (t⁻¹ ^ 2) l := (div_le_div_of_nonneg_right hl (by norm_num)).trans
    (aux_le_lem_260 t1 ((pow_nonneg t0.le 20).trans hl))
  have x0 : 0 < t⁻¹ := inv_pos.2 t0
  have x1 : t⁻¹ ≤ 10⁻¹ ^ 6 := by rw [inv_pow]; exact inv_anti₀ (by positivity) ht
  have e1 : 14 / lo (t⁻¹ ^ 2) l ≤ 28 * t⁻¹ ^ 20 := by
    rw [div_le_iff₀ (by linarith [pow_pos t0 20]), inv_pow]
    calc (14 : ℝ) = 28 * (t ^ 20)⁻¹ * (t ^ 20 / 2) := by field_simp; norm_num
      _ ≤ _ := by gcongr
  have e2 : t⁻¹ ^ 6 ≤ auxDef_5248 t := by
    have hs : √t ≤ t := Real.sqrt_le_iff.2 ⟨t0.le, by nlinarith⟩
    rw [auxDef_5248, pow_succ, div_eq_mul_inv]
    gcongr
  have aux_sym_7858 : t⁻¹ ^ 20 ≤ t⁻¹ ^ 8 := pow_le_pow_of_le_one x0.le (x1.trans (by norm_num)) (by norm_num)
  have aux_sym_755 : 62 * t⁻¹ ^ 2 ≤ 1 := by
    have : t⁻¹ ^ 2 ≤ (10⁻¹ ^ 6) ^ 2 := by gcongr
    linarith [show (62 : ℝ) * (10⁻¹ ^ 6) ^ 2 ≤ 1 by norm_num]
  have aux_sym_6595 : 31 * t⁻¹ ^ 8 ≤ t⁻¹ ^ 6 / 2 := by
    have : t⁻¹ ^ 8 = t⁻¹ ^ 6 * t⁻¹ ^ 2 := by ring
    rw [this]
    nlinarith [pow_pos x0 6]
  linarith

end AuxNs3746

open AuxNs3746 in
theorem aux_lem_30816 : AuxNs3746 := by
  intro aux_sym_7415 aux_sym_5632 aux_sym_3494 K A d C n j Q s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hW aux_sym_2575 hj hQ aux_sym_5417 he₁ he₂ h_step_41229 h_step_1551
  obtain ⟨h, aux_sym_8683, good⟩ := aux_sym_5632 U hA hW hj hQ aux_sym_5417 he₁ he₂ h_step_41229 h_step_1551
  obtain ⟨hT, aux_sym_8854, -, -⟩ := hW.ok
  have ht : 10 ^ 6 ≤ aux_decl_268 s := (aux_sym_5167.aux_sym_2357.aux_le_lem_720 le_rfl).trans hT
  have hl : aux_decl_268 s ^ 20 ≤ s.lam := (pow_le_pow_right₀ (by linarith) hW.exponent).trans aux_sym_8854
  have aux_sym_2961 : 1 ≤ s.lam := (one_le_pow₀ (by linarith)).trans hl
  have hL : s.lam / 2 ≤ lo (aux_sym_36 s) s.lam := aux_le_lem_260 (by linarith) (by linarith)
  have aux_sym_10464 : (2 : ℝ) ≤ aux_sym_134 (aux_decl_268 s) := by exact_mod_cast (le_self_add : (2 : ℝ≥0) ≤ 2 + aux_sym_1709 (aux_decl_268 s) / 2)
  have h_step_14704 : (0 : ℝ) < lo (aux_sym_36 s) s.lam := by linarith
  have h_step_43054 : 1 ≤ (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam := by nlinarith
  have coe : (((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ : ℝ≥0) : ℝ) = ((aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ h_step_14704.le]
  have aux_sym_8036 : aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam ≠ 0 := by
    intro h0
    have := congrArg ((↑) : ℝ≥0 → ℝ) h0
    rw [NNReal.coe_mul, aux_sym_2232, Real.coe_toNNReal _ h_step_14704.le, NNReal.coe_zero] at this
    linarith
  refine ⟨(aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ • h,
    (aux_sym_8683.smul hA (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ h_step_43054)
  · rw [coe, ← mul_assoc, inv_mul_cancel₀ (by linarith), one_mul]
  · have tr := aux_sym_3494 (𝒮 p) (Q : ℤ) (aux_sym_7415 hW p) (aux_sym_2575 p) hj (U.aux_sym_4795 p)
    have aux_sym_4786 : aux_sym_134 (aux_decl_268 s) ≠ 0 := by
      intro h0
      rw [h0, NNReal.coe_zero] at aux_sym_10464
      linarith
    set Z := aux_sym_5944 p.1 (aux_sym_118 (aux_sym_1709 (aux_decl_268 s) + 2)) (fun v => aux_sym_182 v • U.x p v) Q
    set b := (𝒮 p).T.aux_sym_10526 j 1 (aux_decl_292 (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p)
    have e0 : aux_sym_134 (aux_decl_268 s) • aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q = (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b := by
      rw [← smul_smul]
      rfl
    have e1 : (𝒮 p).aux_decl_62 b = (aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam)⁻¹ • (𝒮 p).aux_decl_62 ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b) := by
      rw [AuxNs2966.eq_of_nnreal_lem_250, smul_smul, inv_mul_cancel₀ aux_sym_8036, one_smul]
    have d2 : dist ((𝒮 p).aux_decl_62 Z) ((𝒮 p).aux_decl_62 ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b)) ≤
        aux_sym_134 (aux_decl_268 s) * (3 * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) + (aux_decl_268 s)⁻¹ ^ 8)) := by
      rw [← e0, AuxNs2966.dist_eq_lem_118]
      calc dist Z _ = dist (aux_sym_134 (aux_decl_268 s) • (aux_sym_134 (aux_decl_268 s))⁻¹ • Z) (aux_sym_134 (aux_decl_268 s) • aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := by
            rw [smul_smul, mul_inv_cancel₀ aux_sym_4786, one_smul]
        _ = aux_sym_134 (aux_decl_268 s) * dist ((aux_sym_134 (aux_decl_268 s))⁻¹ • Z) (aux_sym_215 (𝒮 p).T j (U.E₁ p) (U.E₂ p) Q) := aux_sym_10020.dist_eq_of_nnreal_lem _ _ _
        _ ≤ _ := by gcongr; exact tr
    have key := aux_sym_2842 ht hl
    have h_step_55422 : aux_sym_36 s = (aux_decl_268 s)⁻¹ ^ 2 := rfl
    rw [← h_step_55422] at key
    rw [aux_sym_279.eq_of_nnreal_lem_449, e1, aux_sym_10020.dist_eq_of_nnreal_lem, coe]
    have aux_sym_9805 := dist_triangle (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z) ((𝒮 p).aux_decl_62 ((aux_sym_134 (aux_decl_268 s) * aux_sym_2232 (aux_sym_36 s) s.lam) • b))
    rw [inv_mul_le_iff₀ (by linarith)]
    have h_step_24143 : 14 = lo (aux_sym_36 s) s.lam * (14 / lo (aux_sym_36 s) s.lam) := by field_simp
    have h_step_41466 : (0 : ℝ) < aux_sym_134 (aux_decl_268 s) := by linarith
    have hsum : dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z) + aux_sym_134 (aux_decl_268 s) * (3 * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) + (aux_decl_268 s)⁻¹ ^ 8)) ≤
        (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (ε₁ + ε₂ + 7 / 2 * auxDef_5248 (aux_decl_268 s)) := by
      have hp' : dist (A.auxDef_6224 p.1 h) ((𝒮 p).aux_decl_62 Z) ≤ aux_sym_134 (aux_decl_268 s) * (lo (aux_sym_36 s) s.lam * (ε₁ + ε₂) + 14) := hp
      rw [h_step_24143] at hp'
      have : (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (14 / lo (aux_sym_36 s) s.lam + 3 * (aux_decl_268 s)⁻¹ ^ 8) ≤
          (aux_sym_134 (aux_decl_268 s) : ℝ) * lo (aux_sym_36 s) s.lam * (auxDef_5248 (aux_decl_268 s) / 2) := by gcongr
      nlinarith
    linarith

end aux_sym_5167.E.AuxNs6720
