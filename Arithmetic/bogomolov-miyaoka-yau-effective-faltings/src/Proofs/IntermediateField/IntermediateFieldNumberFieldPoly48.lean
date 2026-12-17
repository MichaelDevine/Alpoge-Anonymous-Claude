import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe4

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial aux_sym_7037
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

theorem aux_lem_27887 (hL : Val.AuxNs263) (hT : auxDef_3447) (hV : AuxNs5088) (hB : AuxNs384) : ringHomAlgHomComplexDef_20 := by
  obtain ⟨c₁, t₁, hT⟩ := hT
  refine ⟨fun p => p.1 * (1 + (p.1 * (p.2.2 * p.1) + 1) * 2 ^ (p.1 * (p.2.2 * p.1)) * |c₁ p|),
    by fun_prop, fun N₀ N w => ?_⟩
  obtain ⟨A₁, e₁, hA₁⟩ := hT N₀ N w
  refine ⟨N₀ * (1 + (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁|), by rw [e₁], ?_⟩
  clear e₁
  intro K _ _ _ F s b h_step_46061 aux_sym_8921 hN hw χ r R φ hφ h_step_26073 h_step_35244
  set B₁ : ℝ := (N₀ * (w * N₀) + 1) * 2 ^ (N₀ * (w * N₀)) * |A₁| with hB₁
  have h_step_47988 : 0 ≤ B₁ := by positivity
  set σ : aux_sym_7787 →+* ℂ := χ.comp (algebraMap aux_sym_7787 K) with hσ
  let vA : AbsoluteValue aux_sym_7787 ℝ :=
    { toFun := fun a => ‖χ (algebraMap aux_sym_7787 K a)‖
      map_mul' := by intro a c; simp only [map_mul, norm_mul]
      nonneg' := fun a => norm_nonneg _
      eq_zero' := by intro a; simp
      add_le' := by intro a c; simp only [map_add]; exact norm_add_le _ _ }
  have h_step_3190 : ∀ a, vA a = ‖σ a‖ := fun a => rfl
  have aux_sym_1276 : ∀ j : ℕ, vA j = j := by
    intro j; rw [h_step_3190, map_natCast, Complex.norm_natCast]
  obtain ⟨h_step_11660, hfin, h_step_21006, -, -⟩ := hL.aux_sym_3699 aux_sym_7787 K F s b h_step_46061
  have aux_sym_4074 := h_step_46061.two
  have h_step_19766 := hA₁ K F s b h_step_46061 aux_sym_8921 hN hw vA φ hφ h_step_26073
  set T : ℂ := χ F.x with hT
  have h_step_44532 : ∀ l, T - σ (b l) ≠ 0 := by
    intro l h
    have h' : χ (F.x - algebraMap aux_sym_7787 K (b l)) = 0 := by rw [map_sub]; exact h
    rw [map_eq_zero] at h'
    apply h_step_11660
    rw [sub_eq_zero.mp h']
    exact isAlgebraic_algebraMap (b l)
  obtain ⟨i₀, -, aux_sym_2099⟩ := Finset.exists_min_image Finset.univ (fun l => ‖T - σ (b l)‖)
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨i₀, fun ρ hρ => ?_⟩
  have h_step_39170 : ρ = ‖T - σ (b i₀)‖ := by rw [hρ, map_sub]; rfl
  have h_step_22640 : 0 < ρ := by rw [h_step_39170]; exact norm_pos_iff.mpr (h_step_44532 i₀)
  refine ⟨h_step_22640, ?_⟩
  have h_step_8190 : AuxNs2807 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) r R := by
    refine ⟨h_step_35244.1, fun i j hij => ?_⟩
    have h := h_step_35244.2 i j hij
    simp only [← map_sub σ]
    exact h
  have hR : 0 < R := by
    have h := h_step_35244.2 ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff])
    linarith [h_step_35244.1, h.1, h.2]
  set μ : ℝ := min 1 (min (ρ / r) (R / ρ)) with hμ
  have hμ0 : 0 ≤ μ := by
    have := h_step_35244.1
    exact le_min zero_le_one (le_min (by positivity) (by positivity))
  have hμ1 : μ ≤ 1 := min_le_left _ _
  set P : ℝ := ∏ l ∈ Finset.univ.erase i₀, ‖T - σ (b l)‖ with hP
  have hP0 : 0 < P := Finset.prod_pos fun l _ => norm_pos_iff.mpr (h_step_44532 l)
  set ψ : K := φ * aux_sym_310 F b ^ w with hψ
  set L := IntermediateField.adjoin aux_sym_7787 {F.x} with h_step_47527
  have : CharZero aux_sym_7787 := inferInstance
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap aux_sym_7787 L).injective
  have : FiniteDimensional L K := hfin
  set h_step_55205 : L →+* ℂ := χ.comp (algebraMap L K) with h_step_13388
  have htv : ∀ i, 1 ≤ i → i ≤ N₀ →
      ‖h_step_55205 (Algebra.trace L K (ψ ^ i))‖ ≤ B₁ * (P ^ w) ^ i * μ := by
    intro i hi1 aux_sym_11024
    obtain ⟨h_step_31501, h_step_54291⟩ := hL.aux_sym_1537 aux_sym_7787 K F s b h_step_46061 w φ hφ i
    set p := aux_sym_79 F (ψ ^ i) with hp
    have aux_sym_1515 : h_step_55205 (Algebra.trace L K (ψ ^ i)) = (p.map σ).eval T := by
      rw [← h_step_31501]
      show χ (algebraMap L K (aeval (IntermediateField.AdjoinSimple.gen aux_sym_7787 F.x) p)) = _
      rw [← aeval_algebraMap_apply, IntermediateField.AdjoinSimple.algebraMap_gen,
        alg_hom_aeval_eq_of_poly_lem]
    have h_step_46992 := ((h_step_19766 i hi1 aux_sym_11024).2 aux_sym_1276)
    have h_step_20126 : AuxNs165 (fun z : ℂ => ‖z‖) (fun l => σ (b l)) (p.map σ) (w * i) 1 A₁ := by
      intro i' j hj
      have h := h_step_46992 i' j hj
      simp only [h_step_3190] at h
      simp only [← map_sub σ]
      rw [complex_norm_eq_of_poly_lem]
      exact h
    have h_step_17180 : (p.map σ).eval (σ (b i₀)) = 0 := by
      rw [eval_map, eval₂_at_apply, hV K F s b h_step_46061 w i hw hi1 φ hφ i₀, map_zero]
    have h_step_7744 : (p.map σ).natDegree ≤ (s - 2) * (w * i) := by
      rw [← mul_assoc]; exact (natDegree_map_le).trans h_step_54291
    have h_step_51898 := hB s (w * i) (fun l => σ (b l)) (p.map σ) A₁ r R T i₀ aux_sym_4074
      (Nat.mul_pos hw hi1) h_step_8190 h_step_7744 h_step_17180 h_step_20126 (fun l => aux_sym_2099 l (Finset.mem_univ _))
    rw [aux_sym_1515]
    have h_step_12413 : s * (w * i) ≤ N₀ * (w * N₀) :=
      Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ aux_sym_11024)
    have hc : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * A₁ ≤ B₁ := by
      have h1 : ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) ≤ (N₀ * (w * N₀) + 1 : ℝ) := by
        have h := (Nat.cast_le (α := ℝ)).mpr h_step_12413
        push_cast at h ⊢
        linarith
      have h2 : (2 : ℝ) ^ (s * (w * i)) ≤ 2 ^ (N₀ * (w * N₀)) :=
        pow_le_pow_right₀ (by norm_num) h_step_12413
      calc _ ≤ ((s : ℝ) * ((w * i : ℕ) : ℝ) + 1) * 2 ^ (s * (w * i)) * |A₁| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ B₁ := by
            rw [hB₁]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            exact mul_le_mul h1 h2 (by positivity) (by positivity)
    rw [← h_step_39170] at h_step_51898
    refine le_trans h_step_51898 ?_
    rw [← pow_mul]
    apply mul_le_mul_of_nonneg_right _ hμ0
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact hc
  obtain ⟨e, he0, hrec, aux_sym_5102⟩ := hL.aux_sym_962 L K ψ
  set d := Module.finrank L K with hd
  have h_step_27621 : d ≤ N₀ := by
    have : aux_sym_377 F = d := rfl
    omega
  have aux_sym_1538 : 1 ≤ d := h_step_21006
  have h_step_27692 : ∀ j : ℕ, (j : ℂ) * χ (algebraMap L K (e j)) =
      -∑ i ∈ Finset.range j, χ (algebraMap L K (e i)) *
        χ (algebraMap L K (Algebra.trace L K (ψ ^ (j - i)))) := by
    intro j
    have h := congrArg χ (congrArg (algebraMap L K) (hrec j))
    simp only [map_mul, map_natCast, map_neg, map_sum] at h
    exact h
  have h_step_46177 : χ (algebraMap L K (e 0)) = 1 := by rw [he0, map_one, map_one]
  have h_step_9040 := norm_le_of_complex_finset_lem_7 (fun j => χ (algebraMap L K (e j)))
    (fun i => χ (algebraMap L K (Algebra.trace L K (ψ ^ i)))) d B₁ (P ^ w) μ h_step_47988
    (pow_nonneg hP0.le w) hμ0 hμ1 h_step_46177 h_step_27692 (fun i h1 h2 => htv i h1 (h2.trans h_step_27621))
  set u : ℝ := μ ^ ((d : ℝ)⁻¹) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hμ0 _
  have hu1 : u ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  have hud : u ^ d = μ := Real.rpow_inv_natCast_pow hμ0 (by omega)
  have hz : χ ψ ^ d = ∑ j ∈ Finset.range d,
      (-χ (algebraMap L K (e (j + 1)))) * χ ψ ^ (d - (j + 1)) := by
    have h := congrArg χ aux_sym_5102
    rw [map_sum, map_zero, Finset.sum_range_succ'] at h
    simp only [Algebra.smul_def, map_mul, map_pow] at h
    rw [he0, map_one, map_one, one_mul, Nat.sub_zero] at h
    simp only [neg_mul, Finset.sum_neg_distrib]
    linear_combination h
  have h_step_11323 : 0 ≤ (1 + B₁) * P ^ w := mul_nonneg (by linarith) (pow_nonneg hP0.le w)
  have hzb := norm_le_of_complex_finset_lem_3 (χ ψ) d aux_sym_1538 (fun j => -χ (algebraMap L K (e j)))
    ((1 + B₁) * P ^ w * u) (mul_nonneg h_step_11323 hu0) (by
      intro j h1 h2
      show ‖-χ (algebraMap L K (e j))‖ ≤ _
      rw [norm_neg]
      calc ‖χ (algebraMap L K (e j))‖ ≤ ((1 + B₁) * P ^ w) ^ j * μ := h_step_9040 j h1 h2
        _ ≤ ((1 + B₁) * P ^ w) ^ j * u ^ j := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg h_step_11323 j)
            rw [← hud]
            exact pow_le_pow_of_le_one hu0 hu1 h2
        _ = _ := (mul_pow _ _ _).symm) hz
  have h_step_25383 : χ (aux_sym_310 F b) = ∏ l, (T - σ (b l)) := by
    unfold aux_sym_310
    rw [map_prod]
    exact Finset.prod_congr rfl fun l _ => map_sub χ _ _
  have hnz : ‖χ ψ‖ = ‖χ φ‖ * ρ ^ w * P ^ w := by
    rw [hψ, map_mul, map_pow, norm_mul, norm_pow, h_step_25383, norm_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← h_step_39170, mul_pow, mul_assoc]
  have h_step_5868 : 0 < P ^ w := pow_pos hP0 w
  have h1 : ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := by
    rw [hnz] at hzb
    have e' : (d : ℝ) * ((1 + B₁) * P ^ w * u) = (d * (1 + B₁) * u) * P ^ w := by ring
    rw [e'] at hzb
    exact le_of_mul_le_mul_right hzb h_step_5868
  have h_step_47446 : (d : ℝ) ≤ N₀ := by exact_mod_cast h_step_27621
  have hu' : u ≤ μ ^ (1 / (N₀ : ℝ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge' hμ0 hμ1 (by positivity)
    rw [← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast aux_sym_1538) h_step_47446
  calc ‖χ φ‖ * ρ ^ w ≤ d * (1 + B₁) * u := h1
    _ ≤ N₀ * (1 + B₁) * μ ^ (1 / (N₀ : ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h_step_47446 (by linarith)) hu' hu0 (by positivity)

end aux_sym_5167.AuxNs6225.aux_sym_3661.AuxNs2630
