module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticLePart35
public import Proofs.CombinatoricsGraph.CorollariesCoeffAbsLe

@[expose] public section

noncomputable section

namespace Corollaries

open NumberField IsDedekindDomain Real Module Polynomial AbcStatement

def IsCoreArithmeticLePred226 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem core_arithmetic_le_lem_1602 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    IsCoreArithmeticLePred226 e H ≤ IsCoreArithmeticLePred226 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem core_arithmetic_eq_lem_6992 : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem core_arithmetic_eq_lem_15684 : Primrec₂ IsCoreArithmeticLePred226 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (core_arithmetic_eq_lem_6992.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [IsCoreArithmeticLePred226, Nat.succ_eq_add_one]; ring

private theorem coeff_abs_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AbelianHeightsNs144 P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, h_mem_hyp_3410, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact h_mem_hyp_3410

theorem core_arithmetic_prop_lem_2240 {f q G : ℚ[X]} {e H : ℕ} (h_ne_zero_hyp_1506 : G ≠ 0) (hf : AbelianHeightsNs242 f e H) (hG : AbelianHeightsNs242 G e H)
    (h : f * q = G) : AbelianHeightsNs242 q e (IsCoreArithmeticLePred226 e H) := by
  obtain ⟨a, ha0, h_mem_hyp_4096, hfz⟩ := hf
  obtain ⟨b, polynomial_rings_eq_lem_496, h_mem_hyp_2858, h_step_hyp_8710⟩ := hG
  obtain ⟨F, hF, hFH⟩ := coeff_abs_le_lem_42 hfz
  obtain ⟨B, hB, h_lt_hyp_1598⟩ := coeff_abs_le_lem_42 h_step_hyp_8710
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast polynomial_rings_eq_lem_496.ne'
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_1506 (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') core_arithmetic_eq_zero_lem_46 (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') h_ne_zero_hyp_1506 (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have h_le_hyp_5262 : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have h_le_hyp_13916 : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have h_ne_zero_hyp_1954 : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have matrix_eq_lem_2288 : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have log_height_le_lem_26 : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, matrix_eq_lem_2288, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, log_height_le_lem_26⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ h_ne_zero_hyp_1954 (by rw [← Polynomial.map_mul, ← hR, log_height_le_lem_26])
  have h_step_hyp_14068 : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have h_step_hyp_20692 : B.natDegree ≤ e := by
    have := h_step_hyp_8710.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have h_deg_hyp_20 : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) h_step_hyp_14068
    rw [← hR] at this
    omega
  have h_le_hyp_13568 : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have h_ne_zero_hyp_608 : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd h_ne_zero_hyp_608 hd).trans (by exact_mod_cast hl)
  have h_log_hyp_244 : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg h_le_hyp_13916]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [h_log_hyp_244]
    field_simp
  have h_le_hyp_1782 : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : IsCoreArithmeticLePred226 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [IsCoreArithmeticLePred226]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 h_le_hyp_5262) polynomial_rings_eq_lem_496, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul h_le_hyp_13568 h_mem_hyp_2858
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans h_deg_hyp_20)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have h_integrable_hyp_56 := coeff_abs_le_of_nat_deg_lem_12 (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) h_step_hyp_20692 h_lt_hyp_1598 i
      rw [abs_mul, Nat.abs_cast]
      have h_exp_hyp_84 : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (IsCoreArithmeticLePred226 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ IsCoreArithmeticLePred226 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ h_mem_hyp_4096
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ h_le_hyp_1782
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left h_integrable_hyp_56 (by positivity)).trans h_exp_hyp_84
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end Corollaries
