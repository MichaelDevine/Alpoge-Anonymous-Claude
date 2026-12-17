import Proofs.Matrix.MatrixDetSubgroupEq5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix72
import Proofs.Matrix.MatrixDetLinIndep8
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [aux_sym_4729.aux_sym_10314.Sc]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529
open Matrix Complex
open W hiding auxDef_9058 AuxNs363 auxDef_5371 auxDef_1415 complexLogFinsetDef_2 auxDef_2554 auxDef_650 aux_sym_10258 auxDef_12462 complexDef_426 linIndepComplexDef_14 auxDef_14276 auxDef_4593 auxDef_5508 complexDef_477 galoisDerivationFinrankDef complexInnerProdNormDef_4 complexNormSumDef_8 aux_sym_672
open aux_sym_10665 (aux_sym_5701 aux_sym_364 aux_sym_4497 aux_decl_156 aux_sym_6806)
open aux_sym_10278 hiding auxDef_4023 auxDef_9209 auxDef_12462 linIndepComplexDef_14 auxDef_6280 complexDef_68
open aux_sym_9078 (aux_sym_3628 AuxNs196 AuxNs1460)
theorem aux_lem_30910 : auxDef_10106 := by
  intro hS hD η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨cS, τS, -, hS'⟩ := hS η hη D₀ y₀ t₀ h_step_26491 n
  obtain ⟨aux_sym_10316, hD'⟩ := hD n
  refine ⟨(2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1), (), trivial, ?_⟩
  intro D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813 k k₀ κ f u₀ hk₀ hB hT h_step_36575 h_step_22970 h_step_24061
  have aux_sym_6395 : |(aux_sym_9261 D.L ℤ).det| ≤ (X : ℤ) := by unfold aux_sym_8415 at hBC; exact hBC.2.2.2.2.1
  have h_step_3241 := hD' D X hn h_step_25827 aux_sym_6395
  have hSc := hS' D ι X t h_step_25827 hn hBC h_step_9502 Γ Y B h_step_4813
  have h_step_54585 : cS + 1 ≤ (2 * cS + 10) * (aux_sym_10316 + 2) * (cS + 1) := Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_6142 : 0 < k₀ := by omega
  have hK : 0 < k₀ + k := by omega
  have h_step_55273 : cS ≤ k₀ + k := by omega
  have hsB : 1 ≤ B := le_trans (Nat.one_le_pow _ _ (by omega)) hB
  have h_step_31253 : ∀ (K κ' : ℕ) (C : ℝ) (w : aux_sym_3583 D.n ℝ → ℂ), 0 < K → 1 ≤ C → aux_sym_4509 D Γ 1 K w →
      (∀ y ∈ D.X, aux_sym_2804 D K w y ≤ C) → ∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + K + κ' + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D K w y ≤ C * Real.exp (-(κ' : ℝ)) := by
    intro K κ' C w hK0 hC hw hwb y hy h_step_7003
    have aux_sym_9176 : 0 < C := by linarith
    have aux_sym_10309 : ‖((C : ℂ))⁻¹‖ = C⁻¹ := by
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg aux_sym_9176.le]
    have hb : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 1), aux_sym_2804 D K ((C : ℂ)⁻¹ • w) y ≤ 1 := by
      intro y hy
      rw [norm_eq_of_complex_lem_25, aux_sym_10309]
      exact (inv_mul_le_iff₀ aux_sym_9176).mpr (by linarith [hwb y (aux_iff_lem_845.mp hy)])
    have := h_step_3241 Γ Y 1 1 K κ' ((C : ℂ)⁻¹ • w) h_step_4813 (aux_lem_16406 D) (mul_one _) aux_lem_7788 hK0
      (of_subgroup_complex_lem_6 hw _) hb y (aux_iff_lem_845.mpr hy) h_step_7003
    rw [norm_eq_of_complex_lem_25, aux_sym_10309] at this
    exact (inv_mul_le_iff₀ aux_sym_9176).mp this
  have h_step_50319 : ∀ y, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
      ¬ AuxNs5263 D ((X + Y + 1 + k₀ + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y := by
    intro y h h'
    exact h (aux_lem_10461 (Nat.pow_le_pow_left (by omega) _) h')
  have h_step_25799 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D k (f i l) y ≤ 1 := by
    unfold auxDef_5024 AuxNs366 at h_step_36575; exact h_step_36575
  have h_step_54951 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f i l) y ≤ 1 := by
    intro i l hl y hy
    rw [eq_of_complex_lem_434]
    have a := h_step_24061 y (aux_mem_lem_389 hy)
    have b := h_step_25799 i l hl y hy
    have c0 := le_of_complex_lem_89 D k₀ u₀ y
    have c1 := le_of_complex_lem_89 D k (f i l) y
    nlinarith
  have h_step_2469 : ∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l),
      ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D (k₀ + k) (u₀ * f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := by
    intro i l hl y hy h_step_7003
    rw [eq_of_complex_lem_434]
    have a := h_step_31253 k₀ (2 * κ + 2 * cS + 3) 1 u₀ aux_sym_6142 le_rfl h_step_22970 h_step_24061 y (aux_mem_lem_389 hy) (h_step_50319 y h_step_7003)
    have b := h_step_25799 i l hl y hy
    have c1 := le_of_complex_lem_89 D k (f i l) y
    rw [one_mul] at a
    calc aux_sym_2804 D k₀ u₀ y * aux_sym_2804 D k (f i l) y ≤ Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) * 1 :=
          mul_le_mul a b c1 (Real.exp_pos _).le
      _ = _ := mul_one _
  have h_step_7668 : aux_sym_5356 D (aux_sym_816 ι y₀) t η Γ B (B ^ cS) (k₀ + k) (fun i l => u₀ * f i l) :=
    of_subgroup_complex_lem_22 (of_subgroup_lem_17 hT (Nat.pow_le_pow_right hsB (by omega))) h_step_22970
  have h_step_10233 : (X + Y + (k₀ + k) + (X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316 + 2) ^ cS ≤ B :=
    le_trans (aux_le_lem_10373 (X + Y) k k₀ κ cS aux_sym_10316) hB
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = ((cS : ℝ) + 1) * Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) := ⟨_, rfl⟩
  try have h_step_33965 := aux_sym_4729.aux_sym_10314.aux_sym_6738.eq hE
  have aux_sym_5432 : 0 ≤ E := by rw [hE]; positivity
  have hnum : Real.exp (-((2 * κ + 2 * cS + 3 : ℕ) : ℝ)) + 2 * E ≤ (2⁻¹ : ℝ) ^ (2 * κ) := by
    rw [hE]; exact exp_le_lem_193 cS κ
  have key : ∀ j, j ≤ 2 * κ → ∃ v, aux_sym_4509 D Γ 1 (k₀ + k) v ∧
      (∀ i l, aux_sym_10258 D B (t i) l → ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_2804 D (k₀ + k) (u₀ * f i l - v) y ≤ (2⁻¹ : ℝ) ^ j) ∧
      (∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
        aux_sym_2804 D (k₀ + k) v y ≤ (2 - 2 * (2⁻¹ : ℝ) ^ j) * E) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨0, complex_of_subgroup_lem, fun i l hl y hy => ?_, fun y _ _ => ?_⟩
      · rw [sub_zero, pow_zero]; exact h_step_54951 i l hl y hy
      · rw [aux_eq_zero_lem_1268]; simp
    | succ j ih =>
      intro hj
      obtain ⟨v, aux_sym_6589, hv1, aux_sym_3543⟩ := ih (by omega)
      have h_step_6216 := of_subgroup_complex_lem_4 h_step_7668 aux_sym_6589 ((2 : ℂ) ^ j)
      have h_step_56133 : auxDef_5024 D t B (k₀ + k) (fun i l => (2 : ℂ) ^ j • (u₀ * f i l - v)) 1 := by
        unfold auxDef_5024 AuxNs366
        intro i l hl y hy
        rw [norm_eq_of_complex_lem_25, norm_pow, Complex.norm_ofNat]
        have := hv1 i l hl y hy
        calc (2 : ℝ) ^ j * aux_sym_2804 D (k₀ + k) (u₀ * f i l - v) y ≤ 2 ^ j * (2⁻¹ : ℝ) ^ j :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = 1 := by rw [← mul_pow]; norm_num
      obtain ⟨u, hu, aux_sym_1520, hu2⟩ := hSc (k₀ + k) _ _ h_step_55273 h_step_10233 h_step_6216 h_step_56133
      unfold AuxNs366 at hu2
      have h_step_35209 : ∀ y ∈ D.X, ¬ AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y →
          aux_sym_2804 D (k₀ + k) u y ≤ E := by
        intro y hy h_step_7003
        rw [hE]
        have hc0 : (0 : ℝ) ≤ cS := Nat.cast_nonneg cS
        exact h_step_31253 (k₀ + k) (2 * κ + 2 * cS + 3) ((cS : ℝ) + 1) u hK (by linarith) hu
          (fun y hy => by linarith [aux_sym_1520 y hy]) y hy h_step_7003
      have p0 : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ j := by positivity
      have hn2 : ‖((2 : ℂ)⁻¹) ^ j‖ = (2⁻¹ : ℝ) ^ j := by rw [norm_pow, norm_inv, Complex.norm_ofNat]
      refine ⟨v + ((2 : ℂ)⁻¹) ^ j • u, of_subgroup_complex_lem_10 aux_sym_6589 (of_subgroup_complex_lem_6 hu _), fun i l hl y hy => ?_,
        fun y hy h_step_7003 => ?_⟩
      · by_cases h_step_7003 : AuxNs5263 D ((X + Y + 1 + (k₀ + k) + (2 * κ + 2 * cS + 3) + 2) ^ aux_sym_10316) y
        · have h2 : aux_sym_2804 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y ≤ 1 / 2 := hu2 i l hl y hy h_step_7003
          have e : (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (-((2 : ℂ)⁻¹) ^ j) * (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
            have : ((2 : ℂ)⁻¹) ^ j * 2 ^ j = 1 := by rw [← mul_pow]; norm_num
            linear_combination (-(u₀ y * f i l y - v y)) * this
          have hn : aux_sym_2804 D (k₀ + k) (u₀ * f i l - (v + ((2 : ℂ)⁻¹) ^ j • u)) y =
              (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) (u - (2 : ℂ) ^ j • (u₀ * f i l - v)) y := by
            unfold aux_sym_2804; rw [e, norm_mul, norm_neg, hn2]; ring
          rw [hn, pow_succ]
          exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) p0
        · have a := h_step_2469 i l hl y hy h_step_7003
          have b := aux_sym_3543 y (aux_mem_lem_389 hy) h_step_7003
          have c := h_step_35209 y (aux_mem_lem_389 hy) h_step_7003
          have s1 := le_of_complex_lem_52 D (k₀ + k) (u₀ * f i l) (v + ((2 : ℂ)⁻¹) ^ j • u) y
          have s2 := le_of_complex_lem_43 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
          rw [norm_eq_of_complex_lem_25, hn2] at s2
          have aux_sym_5406 : (2⁻¹ : ℝ) ^ (2 * κ) ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
          have aux_sym_1323 : (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
          have aux_sym_1492 : 0 ≤ (2⁻¹ : ℝ) ^ j * E := mul_nonneg p0 aux_sym_5432
          nlinarith
      · have b := aux_sym_3543 y hy h_step_7003
        have c := h_step_35209 y hy h_step_7003
        have s2 := le_of_complex_lem_43 D (k₀ + k) v (((2 : ℂ)⁻¹) ^ j • u) y
        rw [norm_eq_of_complex_lem_25, hn2] at s2
        have aux_sym_1323 : (2⁻¹ : ℝ) ^ j * aux_sym_2804 D (k₀ + k) u y ≤ (2⁻¹ : ℝ) ^ j * E := mul_le_mul_of_nonneg_left c p0
        rw [pow_succ]
        nlinarith
  obtain ⟨v, aux_sym_6589, hv1, -⟩ := key (2 * κ) le_rfl
  refine ⟨v, aux_sym_6589, ?_⟩
  unfold auxDef_5024 AuxNs366
  intro i l hl y hy
  exact le_trans (hv1 i l hl y hy) (exp_le_lem_203 κ)
end aux_sym_6671.aux_sym_6529
