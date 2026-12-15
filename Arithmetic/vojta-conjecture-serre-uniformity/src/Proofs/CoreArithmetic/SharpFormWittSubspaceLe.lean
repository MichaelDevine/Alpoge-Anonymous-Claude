import Proofs.CoreArithmetic.CoreArithmeticNs504CoreArithmetic1010
import Proofs.CoreArithmetic.CoreArithmeticNs2212SumMemSupp
import Proofs.CoreArithmetic.SharpFormCoreArithmetic1056

noncomputable section
namespace Arithmetic2.V.SharpForm
open NumberField Module TopologicalSpace Arithmetic2.V.EffectiveForm Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties Arithmetic2.CompleteVarieties.CoreArithmeticNs2212 SchemesCurvesPointsNs
open AbcStatement (tower)

private theorem witt_subspace_le_lem_306 {X T Y d : ℕ} {L : ℝ} (hd : 1 ≤ d) (hL : 0 ≤ L) (h : X + T ≤ Y) :
    (X : ℝ) * (d * (1 + Real.log d) ^ X + L) + ((d * T : ℕ) : ℝ) ≤ (Y : ℝ) * (d * (1 + Real.log d) ^ Y + L) := by
  have hc : 1 ≤ 1 + Real.log d := le_add_of_nonneg_right (Real.log_natCast_nonneg d)
  have h1 : (d : ℝ) * (1 + Real.log d) ^ X + L ≤ d * (1 + Real.log d) ^ Y + L := by
    have := pow_le_pow_right₀ hc (show X ≤ Y by omega)
    gcongr
  have h2 : (d : ℝ) ≤ d * (1 + Real.log d) ^ Y + L :=
    le_add_of_le_of_nonneg (le_mul_of_one_le_right (Nat.cast_nonneg d) (one_le_pow₀ hc)) hL
  have h3 : (X : ℝ) + T ≤ Y := by exact_mod_cast h
  generalize (d : ℝ) * (1 + Real.log d) ^ Y + L = M at h1 h2
  have hM : 0 ≤ M := (Nat.cast_nonneg d).trans h2
  rw [Nat.cast_mul, mul_comm (d : ℝ) T]
  calc _ ≤ X * M + T * M := by gcongr
    _ = (X + T) * M := by ring
    _ ≤ _ := by gcongr

private theorem discr_log_abs_le_lem_36 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| :=
  Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F))

theorem log_eq_lem_174 {X Z T : ℕ → ℕ → ℕ} (h : CoreArithmeticNs2792 (fun g j _ => X g j + Z g j) fun g j d L =>
    X g j * (d * (1 + Real.log d) ^ X g j + L) + d + (d * T g j : ℕ)) :
    CoreArithmeticNs2792 (fun g j _ => X g j + (Z g j + T g j + 1)) fun g j d L =>
      (X g j + (Z g j + T g j + 1) : ℕ) * (d * (1 + Real.log d) ^ (X g j + (Z g j + T g j + 1)) + L) := by
  intro g j k _ _ V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F _ _ _ P hP
  refine (h g j k V q s 𝒜 K A φ κ a m σ hS hK hφ hκ hA hm hσ ha F P hP).imp ?_ fun hb c T' D hh hc hD =>
    (hb c T' D hh hc hD).trans (add_le_add le_rfl ?_)
  · rintro ⟨H, hH, ⟨hd, hc⟩, hz⟩
    have : X g j + Z g j ≤ X g j + (Z g j + T g j + 1) := by omega
    exact ⟨H, hH, ⟨hd.trans this, hc.trans (Nat.pow_le_pow_right two_pos this)⟩, hz⟩
  · refine le_trans (le_of_eq ?_) (witt_subspace_le_lem_306 (X := X g j) (T := T g j + 1) Module.finrank_pos (discr_log_abs_le_lem_36 F) (by omega))
    push_cast
    ring

theorem core_arithmetic_prop_of_log_lem_40 (hL : WittSubspaceNs188) (h_le_hyp_8720 : PolynomialRingsStruct268) (val_fld_6034 : PolynomialRingsStruct338) (h_step_hyp_15350 : AbelianHeightsStruct226)
    (h_step_hyp_62882 : SchemesCurvesNs884) (formHeight : InjStruct16) (h_step_hyp_8452 : PolynomialRingsStruct262) (h_step_hyp_36902 : LogAbsStruct2)
    (h_step_hyp_30178 : SchemesCurvesNs120) {G₀ c : ℕ → ℕ} (h_step_hyp_24266 : IsCoreArithmeticLePred46 G₀)
    (h : IsCoreArithmeticLePred134 (fun g _ => c g) fun g d L => c g * (d * (1 + Real.log d) ^ c g + L)) : CoreArithmeticStruct210 := by
  intro k _ _ V K A p D hK hA hD ε hε
  obtain ⟨g, hg⟩ := CoreArithmeticNs504.witt_subspace_exists_lem_6 hL h_le_hyp_8720 val_fld_6034 h_step_hyp_15350 h_step_hyp_62882 formHeight h_step_hyp_8452 h_step_hyp_36902 h_step_hyp_30178 h_step_hyp_24266 h k V K A p D hK hA
    hD ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_le_hyp_776⟩ := hg {c g}
  refine ⟨c g, Z, IsConvexMeasureExistsPred82, fun h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032 => ?_⟩
  obtain ⟨C, hC⟩ := h_le_hyp_776 h_step_hyp_62784 abelianHeightsDef_64 discrLogAbsDef_6 h_eq_hyp_1922 h_step_hyp_25724 h_le_hyp_15032
  refine ⟨c g * finrank ℚ k + max C 0, fun F _ _ _ P hP T j => (hC F P hP (Finset.mem_singleton_self _) T j).trans ?_⟩
  have : FiniteDimensional k F := Module.Finite.of_restrictScalars_finite ℚ k F
  have hd : (finrank ℚ F : ℝ) = finrank ℚ k * finrank k F := by exact_mod_cast (Module.finrank_mul_finrank ℚ k F).symm
  have h₁ : (0 : ℝ) < finrank ℚ k := by exact_mod_cast Module.finrank_pos
  have h₂ : (0 : ℝ) < finrank k F := by exact_mod_cast Module.finrank_pos
  have hu : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ c g := one_le_pow₀ (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  have h_le_hyp_4022 := div_nonneg (discr_log_abs_le_lem_36 F) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))
  generalize (1 + Real.log (finrank ℚ F)) ^ c g = u at hu ⊢
  have he : (c g : ℝ) * (finrank ℚ F * u + Real.log |(discr F : ℝ)|) / finrank k F =
      c g * finrank ℚ k * (u + Real.log |(discr F : ℝ)| / finrank ℚ F) := by
    rw [hd]
    field_simp
  have prop_fld_2190 := (le_max_left C 0).trans (le_mul_of_one_le_right (le_max_right C 0) (le_add_of_le_of_nonneg hu h_le_hyp_4022))
  rw [he, add_mul]
  linarith

private theorem sum_le_of_supp_lem_6 {α : Type*} {l n : α → ℝ} (hl : l.support.Finite)
    (hn : ∀ w, 0 ≤ n w) (p q : α → Prop) (hpq : ∀ w, q w ↔ ¬ p w) :
    ∃ T₁ T : Finset α, (∀ w ∈ T₁, p w) ∧
      ∑ᶠ w, l w - ∑ᶠ (w : α) (_ : q w), min (l w) (n w) ≤
        ∑ w ∈ T, (l w - n w) + ∑ w ∈ T₁, n w := by
  classical
  set s := hl.toFinset with hs
  refine ⟨s.filter p, s.filter (fun w => p w ∨ n w < l w),
    fun w hw => (Finset.mem_filter.1 hw).2, ?_⟩
  have h₁ : ∑ᶠ w, l w = ∑ w ∈ s, l w :=
    finsum_eq_sum_of_support_subset l hl.coe_toFinset.superset
  have h₂ : ∑ᶠ (w : α) (_ : q w), min (l w) (n w) =
      ∑ w ∈ s, if q w then min (l w) (n w) else 0 := by
    rw [← finsum_eq_sum_of_support_subset]
    · exact finsum_congr fun w => finsum_eq_if
    · intro w hw
      rw [hs, Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0
      apply hw
      simp [h0, min_eq_left (hn w)]
  rw [h₁, h₂, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  by_cases hp : p w
  · have hq : ¬ q w := fun h => (hpq w).1 h hp
    simp only [hp, hq, true_or, ite_true, ite_false]
    linarith
  · have hq : q w := (hpq w).2 hp
    by_cases hlt : n w < l w
    · simp only [hp, hq, hlt, or_true, ite_true, ite_false, min_eq_right hlt.le]
      linarith
    · simp only [hp, hq, hlt, or_false, ite_true, ite_false, min_eq_left (not_lt.1 hlt)]
      linarith

private theorem combinatorics_graph_le_lem_848 {d B : ℕ} {C C' ℓ : ℝ} (hd : 0 < d) (hℓ : 0 ≤ ℓ) :
    C * ((1 + Real.log d) ^ B + ℓ) + max C' 0 ≤ (max C 0 + max C' 0) * 2 ^ B * Real.log (2 * d) ^ B * (1 + ℓ) := by
  have h0 := Real.log_natCast_nonneg d
  have h1 : 1 + Real.log d ≤ 2 * Real.log (2 * d) := by
    rw [Real.log_mul two_ne_zero (by positivity)]
    linarith [Real.log_two_gt_d9]
  have h2 := pow_le_pow_left₀ (by linarith) h1 B
  have h3 : 1 ≤ (1 + Real.log d) ^ B := one_le_pow₀ (by linarith)
  rw [mul_assoc _ ((2 : ℝ) ^ B), ← mul_pow, mul_assoc]
  generalize (2 * Real.log (2 * d)) ^ B = u at h2
  generalize (1 + Real.log d) ^ B = t at h2 h3
  have h4 : t + ℓ ≤ u * (1 + ℓ) := by nlinarith
  have h5 : C * (t + ℓ) ≤ max C 0 * (u * (1 + ℓ)) := mul_le_mul (le_max_left _ _) h4 (by linarith) (le_max_right _ _)
  have core_arithmetic_eq_lem_23628 : max C' 0 ≤ max C' 0 * (u * (1 + ℓ)) := le_mul_of_one_le_right (le_max_right _ _) (by linarith)
  rw [add_mul]
  linarith

theorem core_arithmetic_prop_lem_104 (hW : SuppStruct16) (hU : SchemesCurvesNs120) (hS : WittSubspaceNs834) (h : CoreArithmeticStruct210) :
    CoreArithmeticStruct426 := by
  intro k _ _ V K D A hK hD hA ε hε
  obtain ⟨B, Z₀, h_le_hyp_14048, H⟩ := h k V K A 1 (fun _ => D) hK hA (fun _ => hD) ε hε
  obtain ⟨Z, IsConvexMeasureExistsPred82, h_step_hyp_33430, val_fld_5042⟩ := core_arithmetic_ne_lem_24 hU D Z₀ h_le_hyp_14048
  refine ⟨B, Z, IsConvexMeasureExistsPred82, fun S h_step_hyp_62784 discrLogAbsDef_6 abelianHeightsDef_64 h_eq_hyp_1922 h_le_hyp_15032 h_step_hyp_25724 => ?_⟩
  obtain ⟨C₀, hC₀⟩ := H h_step_hyp_62784 abelianHeightsDef_64 (fun _ => discrLogAbsDef_6) h_eq_hyp_1922 h_step_hyp_25724 (fun _ => h_le_hyp_15032)
  obtain ⟨C, hC⟩ := hS k S
  refine ⟨(max C₀ 0 + max C 0) * 2 ^ B, fun F _ _ _ P hP => ?_⟩
  have hfin := hW k V D discrLogAbsDef_6 h_le_hyp_15032 F P fun hx => hP (val_fld_5042 hx)
  obtain ⟨T₁, T, hT₁, hle⟩ :=
    sum_le_of_supp_lem_6 (n := fun w : Place F => w.logNorm) hfin log_ne_zero_lem_22
      (fun w => ∃ v ∈ S, w.LiesOver2 v) (fun w => ∀ v ∈ S, ¬ w.LiesOver2 v) fun w => by simp
  have hT := hC₀ F P (fun hx => hP (h_step_hyp_33430 hx)) T fun _ => 0
  simp only [Finset.sum_coe_sort T (fun w => discrLogAbsDef_6 F P w - w.logNorm)] at hT
  have hd : (0 : ℝ) ≤ finrank k F := Nat.cast_nonneg _
  have hsub := div_le_div_of_nonneg_right hle hd
  rw [sub_div, add_div] at hsub
  have h_tendsto_hyp_138 : (∑ w ∈ T₁, w.logNorm) / finrank k F ≤ max C 0 :=
    div_le_of_le_mul₀ hd (le_max_right _ _) ((hC F T₁ hT₁).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  have h_sum_hyp_8 := combinatorics_graph_le_lem_848 (B := B) (C := C₀) (C' := C) (Module.finrank_pos (R := ℚ) (M := F))
    (div_nonneg (discr_log_abs_le_lem_36 F) (Nat.cast_nonneg (finrank ℚ F)))
  change h_step_hyp_62784.height_2 P + (∑ᶠ w, discrLogAbsDef_6 F P w) / finrank k F ≤
    (∑ᶠ (w : Place F) (_ : ∀ v ∈ S, ¬ w.LiesOver2 v), min (discrLogAbsDef_6 F P w) w.logNorm) / finrank k F + ε * abelianHeightsDef_64.height_2 P + _
  linarith

end Arithmetic2.V.SharpForm
