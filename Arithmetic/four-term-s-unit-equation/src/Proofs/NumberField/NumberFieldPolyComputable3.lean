module
public import Proofs.NumberField.NumberFieldPolyLocalization2
public import Proofs.Polynomial.PolyComplexNormLe9

@[expose] public section

noncomputable section

namespace AuxNs3019

open NumberField IsDedekindDomain Real Module Polynomial aux_sym_4157

def auxDef_6330 (e H : ℕ) : ℕ := 2 ^ e * (e + 1) * H ^ 3

theorem aux_le_lem_2359 {e e' H H' : ℕ} (he : e ≤ e') (hH : H ≤ H') :
    auxDef_6330 e H ≤ auxDef_6330 e' H' :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) he) (by omega)) (Nat.pow_le_pow_left hH 3)

private theorem computable_lem_230 : Primrec fun e : ℕ => 2 ^ e := by
  have h := Primrec.nat_iterate (f := fun e : ℕ => e) (g := fun _ : ℕ => 1) (h := fun _ x : ℕ => 2 * x)
    Primrec.id (Primrec.const 1) (Primrec.nat_mul.comp₂ (Primrec₂.const 2) Primrec₂.right)
  refine h.of_eq fun e => ?_
  induction e with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, mul_comm]

theorem computable_lem_527 : Primrec₂ auxDef_6330 := by
  have hH : Primrec fun p : ℕ × ℕ => p.2 := Primrec.snd
  have h := Primrec.nat_mul.comp (Primrec.nat_mul.comp (computable_lem_230.comp Primrec.fst)
    (Primrec.succ.comp Primrec.fst)) (Primrec.nat_mul.comp (Primrec.nat_mul.comp hH hH) hH)
  exact h.of_eq fun p => by simp only [auxDef_6330, Nat.succ_eq_add_one]; ring

private theorem poly_coeff_le_lem_42 {P : ℚ[X]} {e H : ℕ} (h : AuxNs1823 P e H) :
    ∃ A : ℤ[X], A.map (Int.castRingHom ℚ) = P ∧ ∀ i, |A.coeff i| ≤ (H : ℤ) := by
  obtain ⟨A, hA⟩ := (mem_lifts P).1 ((lifts_iff_coeff_lifts (f := Int.castRingHom ℚ) P).2 fun n => by
    obtain ⟨z, -, hz⟩ := h.2 n
    exact ⟨z, by simpa using hz⟩)
  refine ⟨A, hA, fun i => ?_⟩
  obtain ⟨z, h_step_44395, hz⟩ := h.2 i
  have hc := congrArg (fun p => p.coeff i) hA
  simp only [coeff_map, eq_intCast] at hc
  have : A.coeff i = z := by exact_mod_cast hc.trans hz.symm
  rw [this]
  exact h_step_44395

theorem of_poly_lem_170 {f q G : ℚ[X]} {e H : ℕ} (h_step_41509 : G ≠ 0) (hf : AuxNs2898 f e H) (hG : AuxNs2898 G e H)
    (h : f * q = G) : AuxNs2898 q e (auxDef_6330 e H) := by
  obtain ⟨a, ha0, h_step_52633, hfz⟩ := hf
  obtain ⟨b, aux_sym_989, h_step_37044, h_step_7652⟩ := hG
  obtain ⟨F, hF, hFH⟩ := poly_coeff_le_lem_42 hfz
  obtain ⟨B, hB, h_step_38876⟩ := poly_coeff_le_lem_42 h_step_7652
  set φ := Int.castRingHom ℚ
  have hφ : Function.Injective φ := Int.cast_injective
  have ha' : (a : ℚ) ≠ 0 := by exact_mod_cast ha0.ne'
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast aux_sym_989.ne'
  have aux_sym_706 : f ≠ 0 := by rintro rfl; exact h_step_41509 (by simp [← h])
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 ha') aux_sym_706 (by rw [← hF, Polynomial.map_zero])
  have hB0 : B ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (C_ne_zero.2 hb') h_step_41509 (by rw [← hB, Polynomial.map_zero])
  set κ := F.content
  set F₀ := F.primPart
  have h_step_18868 : κ ≠ 0 := fun h0 => hF0 (content_eq_zero_iff.1 h0)
  have h_step_50345 : 0 ≤ κ := Int.nonneg_of_normalize_eq_self normalize_content
  have h_step_52465 : F₀.map φ ≠ 0 := (Polynomial.map_ne_zero_iff hφ).2 (primPart_ne_zero F)
  have e1 : F.map φ = C (κ : ℚ) * F₀.map φ := by
    conv_lhs => rw [eq_C_content_mul_primPart F]
    simp [φ]
    rfl
  have aux_sym_8343 : f = C ((κ : ℚ) / a) * F₀.map φ := by
    have hc : C (a : ℚ) * f = C (κ : ℚ) * F₀.map φ := by rw [← hF, e1]
    calc f = C ((a : ℚ)⁻¹) * (C (a : ℚ) * f) := by
          rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ ha', C_1, one_mul]
      _ = _ := by rw [hc, ← mul_assoc, ← C_mul, div_eq_inv_mul]
  have aux_sym_2075 : B.map φ = F₀.map φ * (C ((κ : ℚ) * b / a) * q) := by
    rw [hB, ← h, aux_sym_8343, show (κ : ℚ) * b / a = κ / a * b by ring, C_mul]
    ring
  obtain ⟨R, hR⟩ := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast F₀ B (isPrimitive_primPart F)).2
    ⟨_, aux_sym_2075⟩
  have hR' : R.map φ = C ((κ : ℚ) * b / a) * q :=
    mul_left_cancel₀ h_step_52465 (by rw [← Polynomial.map_mul, ← hR, aux_sym_2075])
  have h_step_12408 : R ≠ 0 := by rintro rfl; exact hB0 (by rw [hR, mul_zero])
  have h_step_18310 : B.natDegree ≤ e := by
    have := h_step_7652.1
    rwa [← hB, natDegree_map_eq_of_injective hφ] at this
  have h_step_51560 : R.natDegree ≤ e := by
    have := natDegree_mul (primPart_ne_zero F) h_step_12408
    rw [← hR] at this
    omega
  have h_step_49022 : κ.natAbs ≤ H := by
    have hd : κ.natAbs ∣ F.leadingCoeff.natAbs := Int.natAbs_dvd_natAbs.2 (content_dvd_coeff _)
    have hl : (F.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [← Int.abs_eq_natAbs]
      exact hFH _
    have h_step_17229 : 0 < F.leadingCoeff.natAbs := Int.natAbs_pos.2 (leadingCoeff_ne_zero.2 hF0)
    exact (Nat.le_of_dvd h_step_17229 hd).trans (by exact_mod_cast hl)
  have h_step_25404 : ((κ.natAbs : ℕ) : ℚ) = κ := by
    rw [Nat.cast_natAbs, abs_of_nonneg h_step_50345]
  have key : C (((κ.natAbs * b : ℕ)) : ℚ) * q = C (a : ℚ) * R.map φ := by
    rw [hR', ← mul_assoc, ← C_mul]
    congr 2
    push_cast
    rw [h_step_25404]
    field_simp
  have h_step_6656 : 1 ≤ H := by omega
  have hM1 : 1 ≤ 2 ^ e * (e + 1) * H := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hQ : auxDef_6330 e H = 2 ^ e * (e + 1) * H * H * H := by
    simp only [auxDef_6330]
    ring
  refine ⟨κ.natAbs * b, Nat.mul_pos (Int.natAbs_pos.2 h_step_18868) aux_sym_989, ?_, ?_, fun i => ?_⟩
  · rw [hQ]
    have h1 : κ.natAbs * b ≤ H * H := Nat.mul_le_mul h_step_49022 h_step_37044
    have h2 := Nat.mul_le_mul (Nat.mul_le_mul hM1 (le_refl H)) (le_refl H)
    rw [one_mul] at h2
    exact h1.trans h2
  · rw [key]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_map_eq_of_injective hφ R).le.trans h_step_51560)
  · refine ⟨a * R.coeff i, ?_, ?_⟩
    · have h_step_21673 := coeff_le_of_poly_lem_40 (A := R) (B := F₀) hB0 (by rw [hR, mul_comm]) h_step_18310 h_step_38876 i
      rw [abs_mul, Nat.abs_cast]
      have h_step_30116 : (a : ℤ) * ((2 ^ e * (e + 1) * H : ℕ) : ℤ) ≤ (auxDef_6330 e H : ℤ) := by
        have hn : a * (2 ^ e * (e + 1) * H) ≤ auxDef_6330 e H := by
          rw [hQ]
          calc a * (2 ^ e * (e + 1) * H) ≤ H * (2 ^ e * (e + 1) * H) := Nat.mul_le_mul_right _ h_step_52633
            _ = 2 ^ e * (e + 1) * H * H * 1 := by ring
            _ ≤ 2 ^ e * (e + 1) * H * H * H := Nat.mul_le_mul_left _ h_step_6656
        exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_left h_step_21673 (by positivity)).trans h_step_30116
    · rw [key, coeff_C_mul, coeff_map]
      simp [φ]

end AuxNs3019
