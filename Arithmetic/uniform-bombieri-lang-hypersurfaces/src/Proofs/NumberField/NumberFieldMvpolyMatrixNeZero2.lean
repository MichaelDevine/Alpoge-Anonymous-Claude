import Mathlib
import Proofs.Weierstrass.WeierstrassNumberFieldMvpolyDefs
import Proofs.Weierstrass.WeierstrassDerivationMvpoly6
import Proofs.Weierstrass.WeierstrassIntermediateFieldNumberField6

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4534

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.A

noncomputable section

theorem aux_ne_zero_lem_1055 (L : PeriodPair) : L.ω₁ ≠ 0 := by
  simpa using L.indep.ne_zero 0

theorem aux_ne_zero_lem_1041 (L : PeriodPair) : L.ω₂ ≠ 0 := by
  simpa using L.indep.ne_zero 1

section AuxStruct92

variable {l : ℂ} (Λ : AuxNs420 l)

theorem aux_eq_lem_12528 (i : Fin 4) : Λ.complexDef_473 i = Λ.L2.ω₁ * Λ.aux_sym_3055 i + Λ.L2.ω₂ * Λ.aux_sym_2416 i := by
  fin_cases i <;> simp [AuxNs420.complexDef_473, AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725, Λ.aux_sym_7333, Λ.hM1] <;> ring

theorem aux_ne_zero_lem_1112 (i : Fin 4) : Λ.complexDef_473 i ≠ 0 := by
  fin_cases i <;> simp [AuxNs420.complexDef_473, aux_ne_zero_lem_1055, aux_ne_zero_lem_1041]

theorem aux_ne_zero_lem_967 : Λ.N ≠ 0 := by
  intro hN
  have aux_sym_6395 : Λ.M.det = 0 := by
    have : Λ.M.det.natAbs = 0 := hN
    exact Int.natAbs_eq_zero.mp this
  rw [Matrix.det_fin_two] at aux_sym_6395
  have hind := LinearIndependent.pair_iff.mp Λ.L1.indep
  have e0 := Λ.aux_sym_7333
  have e1 := Λ.hM1
  have hA : ((Λ.M 1 0 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 0 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [aux_sym_6395]; simp
    push_cast at this
    linear_combination (-Λ.L2.ω₂) * this
  have hB : ((Λ.M 1 1 : ℝ) • Λ.L1.ω₁ + (-(Λ.M 0 1 : ℝ)) • Λ.L1.ω₂) = 0 := by
    simp only [Complex.real_smul, Complex.ofReal_intCast, Complex.ofReal_neg]
    rw [e0, e1]
    have : ((Λ.M 0 0 * Λ.M 1 1 - Λ.M 0 1 * Λ.M 1 0 : ℤ) : ℂ) = 0 := by rw [aux_sym_6395]; simp
    push_cast at this
    linear_combination (Λ.L2.ω₁) * this
  obtain ⟨h_step_42554, h_step_44196⟩ := hind _ _ hA
  obtain ⟨h_step_11541, aux_sym_3145⟩ := hind _ _ hB
  have h_step_35882 : Λ.M 0 0 = 0 := by exact_mod_cast neg_eq_zero.mp h_step_44196
  have h_step_44633 : Λ.M 0 1 = 0 := by exact_mod_cast neg_eq_zero.mp aux_sym_3145
  apply aux_ne_zero_lem_1055 Λ.L1
  rw [e0, h_step_35882, h_step_44633]
  simp

theorem complex_lem_272 (ℓ : ℕ) (hη : (aux_sym_36 Λ ℓ : ℂ) ≠ 0) (a : ℕ) (w : ℂ) (i : Fin 4) :
    Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i (w / Λ.L2.ω₁) (w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (aux_sym_36 Λ ℓ : ℂ)) =
      Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i := by
  simp only [aux_sym_9820, ev, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have aux_sym_6589 := aux_ne_zero_lem_1112 Λ i
  have h1 := aux_ne_zero_lem_1055 Λ.L2
  have e := aux_eq_lem_12528 Λ i
  obtain ⟨p, hp⟩ : ∃ p, Λ.complexDef_473 i = p := ⟨_, rfl⟩
  rw [hp] at aux_sym_6589 e ⊢
  subst e
  field_simp
  ring

theorem ne_zero_of_complex_lem_45 {z : ℂ} (h : 0 < z.im) : (z⁻¹).im ≠ 0 := by
  rw [Complex.inv_im]
  have hz : z ≠ 0 := by rintro rfl; simp at h
  exact div_ne_zero (by linarith) (Complex.normSq_pos.2 hz).ne'

theorem aux_ne_zero_lem_146 (i : Fin 4) : (complexDef_151 Λ i).im ≠ 0 := by
  have h1 := Λ.aux_sym_10529.1
  have h2 := Λ.aux_sym_3014.1
  fin_cases i
  · simpa [complexDef_151] using h1.ne'
  · have := ne_zero_of_complex_lem_45 h1
    rw [inv_div] at this
    simpa [complexDef_151] using this
  · simpa [complexDef_151] using h2.ne'
  · have := ne_zero_of_complex_lem_45 h2
    rw [inv_div] at this
    simpa [complexDef_151] using this

theorem eq_of_complex_lem_886 (i : Fin 4) (ζ : ℂ) (h : Λ.complexDef_473 i * ζ ∈ (Λ.aux_sym_7739 i).lattice) :
    ∃ m k : ℤ, ζ = m + k * complexDef_151 Λ i := by
  have a1 := aux_ne_zero_lem_1055 Λ.L1
  have a2 := aux_ne_zero_lem_1041 Λ.L1
  have aux_sym_8407 := aux_ne_zero_lem_1055 Λ.L2
  have aux_sym_6691 := aux_ne_zero_lem_1041 Λ.L2
  fin_cases i
  · simp only [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [complexDef_151]
    field_simp
    linear_combination -hmn
  · simp only [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [complexDef_151]
    field_simp
    linear_combination -hmn
  · simp only [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨m, n, ?_⟩
    simp [complexDef_151]
    field_simp
    linear_combination -hmn
  · simp only [AuxNs420.complexDef_473, AuxNs420.aux_sym_7739] at h
    simp at h
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 h
    refine ⟨n, m, ?_⟩
    simp [complexDef_151]
    field_simp
    linear_combination -hmn

theorem eq_zero_of_complex_lem_52 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) (h_step_41736 : |ζ.im| ≤ aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ + 2)
    (h : Λ.complexDef_473 i * ζ ∈ (Λ.aux_sym_7739 i).lattice) : complexFinsetProdDef_2 Λ ℓ i ζ = 0 := by
  obtain ⟨m, k, rfl⟩ := eq_of_complex_lem_886 Λ i ζ h
  have hτ := aux_ne_zero_lem_146 Λ i
  have aux_sym_6739 : ((m : ℂ) + (k : ℂ) * complexDef_151 Λ i).im = (k : ℝ) * (complexDef_151 Λ i).im := by simp
  rw [aux_sym_6739, abs_mul] at h_step_41736
  have hk : (k.natAbs : ℝ) ≤ (aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ + 2) / |(complexDef_151 Λ i).im| := by
    rw [le_div_iff₀ (abs_pos.2 hτ)]
    simpa [Nat.cast_natAbs, Int.cast_abs] using h_step_41736
  have aux_sym_969 : k.natAbs ≤ aux_sym_8266.aux_sym_6392.A.aux_sym_2312 Λ ℓ i := Nat.le_floor hk
  apply Finset.prod_eq_zero (i := k)
  · rw [Finset.mem_Icc]
    constructor <;> omega
  · have : (Real.pi : ℂ) * ((m : ℂ) + (k : ℂ) * complexDef_151 Λ i - (k : ℂ) * complexDef_151 Λ i) = m * Real.pi := by
      ring
    rw [this, Complex.sin_int_mul_pi]

end AuxStruct92

section Num

theorem exp_le_lem_256 {x : ℝ} (hx : 3200 ≤ x) : x ≤ Real.exp (x / 40) := by
  have h := Real.quadratic_le_exp_of_nonneg (x := x / 40) (by linarith)
  nlinarith

theorem exp_le_lem_70 {x : ℝ} (hx : 3200 ≤ x) (n : ℕ) : x ^ n ≤ Real.exp (n * x / 40) := by
  calc x ^ n ≤ Real.exp (x / 40) ^ n := pow_le_pow_left₀ (by linarith) (exp_le_lem_256 hx) n
    _ = Real.exp (n * x / 40) := by rw [← Real.exp_nat_mul]; congr 1; ring

theorem aux_eq_lem_1640 (ℓ : ℕ) : ((aux_sym_5232 ℓ : ℕ) : ℝ) = 2 * 10 ^ 5 * (ℓ : ℝ) ^ 28 := by
  simp only [aux_sym_5232, aux_sym_4818]; push_cast; ring

theorem aux_eq_lem_4165 (ℓ : ℕ) : ((aux_sym_4818 ℓ : ℕ) : ℝ) = (ℓ : ℝ) ^ 14 := by
  simp only [aux_sym_4818]; push_cast; ring

theorem exp_le_lem_118 {L : ℝ} (hL : 46000 ≤ L) : 2 * 10 ^ 5 * L ^ 28 ≤ Real.exp L := by
  have h_step_38790 := exp_le_lem_70 (x := L) (by linarith) 30
  have aux_sym_9303 : 1 ≤ L := by linarith
  calc 2 * 10 ^ 5 * L ^ 28 ≤ L ^ 2 * L ^ 28 := by gcongr; nlinarith
    _ = L ^ 30 := by ring
    _ ≤ Real.exp (30 * L / 40) := by exact_mod_cast h_step_38790
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem exp_le_lem_314 {L N : ℝ} (hL : 46000 ≤ L) (hN : N ≤ Real.exp (L / 26000)) (h_step_18169 : 0 ≤ N) :
    4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100)) ≤ Real.exp L := by
  have h32 := exp_le_lem_70 (x := L) (by linarith) 32
  have aux_sym_9303 : 1 ≤ L := by linarith
  have hA : 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) ≤ L ^ 32 := by
    have hp : L ≤ L ^ 28 := le_self_pow₀ aux_sym_9303 (by norm_num)
    have h1 : 1 ≤ L ^ 28 := one_le_pow₀ aux_sym_9303
    have h3 : (1 + 2 * 10 ^ 5 * L ^ 28 + L) ≤ 3 * 10 ^ 5 * L ^ 28 := by nlinarith
    calc 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))
        ≤ 4 * L * (2 * L * (3 * 10 ^ 5 * L ^ 28)) := by gcongr
      _ = 24 * 10 ^ 5 * L ^ 30 := by ring
      _ ≤ L ^ 2 * L ^ 30 := by gcongr; nlinarith
      _ = L ^ 32 := by ring
  have h_step_37854 : 0 ≤ 4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L)) := by positivity
  calc 4 * L * (2 * N * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L) * Real.exp (L / 100))
      = N * (4 * L * (2 * L * (1 + 2 * 10 ^ 5 * L ^ 28 + L))) * Real.exp (L / 100) := by ring
    _ ≤ Real.exp (L / 26000) * L ^ 32 * Real.exp (L / 100) := by gcongr
    _ ≤ Real.exp (L / 26000) * Real.exp (32 * L / 40) * Real.exp (L / 100) := by
        gcongr; exact_mod_cast h32
    _ = Real.exp (L / 26000 + 32 * L / 40 + L / 100) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp L := Real.exp_le_exp.2 (by linarith)

theorem aux_le_lem_9194 (ℓ k : ℕ) (hℓ : 46000 ≤ ℓ) (hk : k < aux_sym_5232 ℓ) :
    (k.factorial : ℝ) * Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ) + 160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) /
        Real.exp (-(aux_sym_7793 ℓ + ℓ)) ^ k ≤ Real.exp (-(aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4)) := by
  have hL : (46000 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hT := aux_eq_lem_1640 ℓ
  have hD := aux_eq_lem_4165 ℓ
  have h_step_39840 : ((aux_sym_5232 ℓ : ℕ) : ℝ) ≤ Real.exp ℓ := by rw [hT]; exact exp_le_lem_118 hL
  have h_step_33949 : (k : ℝ) ≤ aux_sym_5232 ℓ := by exact_mod_cast hk.le
  have aux_sym_6142 : (0 : ℝ) ≤ k := by positivity
  have h_step_34820 : (k.factorial : ℝ) ≤ Real.exp (k * ℓ) := by
    have h1 : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := h1
      _ ≤ Real.exp ℓ ^ k := pow_le_pow_left₀ aux_sym_6142 (h_step_33949.trans h_step_39840) k
      _ = Real.exp (k * ℓ) := by rw [← Real.exp_nat_mul]
  have hR : Real.exp (-(aux_sym_7793 ℓ + ℓ)) ^ k = Real.exp (-(k * (aux_sym_7793 ℓ + ℓ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [hR, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hpos : 0 < Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ) + 160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) :=
    Real.exp_pos _
  calc (k.factorial : ℝ) * Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ) + 160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) *
        Real.exp (k * (aux_sym_7793 ℓ + ℓ))
      ≤ Real.exp (k * ℓ) * Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ) + 160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) *
        Real.exp (k * (aux_sym_7793 ℓ + ℓ)) := by gcongr
    _ = Real.exp (k * (aux_sym_7793 ℓ + 2 * ℓ) - 14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ +
          160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-(aux_sym_7793 ℓ * aux_sym_5232 ℓ / 4)) := by
        apply Real.exp_le_exp.2
        have hρ : 0 ≤ aux_sym_7793 ℓ + 2 * ℓ := by unfold aux_sym_7793; positivity
        have h1 : (k : ℝ) * (aux_sym_7793 ℓ + 2 * ℓ) ≤ aux_sym_5232 ℓ * (aux_sym_7793 ℓ + 2 * ℓ) :=
          mul_le_mul_of_nonneg_right h_step_33949 hρ
        simp only [aux_sym_7793, aux_sym_8266.aux_sym_6392.A.aux_sym_6285] at h1 ⊢
        rw [hT, hD]
        set L : ℝ := (ℓ : ℝ)
        have aux_sym_9303 : 1 ≤ L := by linarith
        have h23 : L ^ 23 ≤ L ^ 30 := pow_le_pow_right₀ aux_sym_9303 (by norm_num)
        have h_step_47760 : 40 * L ^ 29 ≤ L ^ 30 := by
          have : L ^ 30 = L * L ^ 29 := by ring
          rw [this]; gcongr; linarith
        nlinarith

end Num

section Main

variable {l : ℂ} (Λ : AuxNs420 l)

theorem aux_sym_9794 {ℓ : ℕ} {K1 : Type} [Field K1] [NumberField K1] {ι : K1 →+* ℂ} {l1 : K1}
    {r : Fin 3 → K1} (H : AuxNs327 Λ ℓ K1 ι l1 r) : (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (aux_ne_zero_lem_967 Λ)
  have aux_sym_5417 : 0 ≤ Real.log (6 * (Λ.N : ℝ)) := Real.log_nonneg (by linarith)
  have hh : 0 ≤ aux_decl_372 l1 := aux_sym_8266.aux_sym_6392.AuxNs3487.aux_le_lem_7207 l1
  have aux_sym_1538 : (1 : ℝ) ≤ (Module.finrank ℚ K1 : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Module.finrank_pos (R := ℚ) (M := K1)).ne'
  have hd := H.hd
  have h0 : aux_sym_284 l1 Λ.N = 3 * aux_decl_372 l1 + 26 * Real.log (6 * (Λ.N : ℝ)) := rfl
  rw [h0] at hd
  have h_step_22923 : Real.log (6 * (Λ.N : ℝ)) ≤ ℓ / 26000 := by nlinarith
  have aux_sym_10106 : 6 * (Λ.N : ℝ) ≤ Real.exp (ℓ / 26000) := by
    rw [← Real.log_le_iff_le_exp (by linarith)]; exact h_step_22923
  linarith

end Main

section Proof

theorem norm_le_of_complex_lem_81 {l : ℂ} (Λ : AuxNs420 l) (E : ℝ) (h1 : ‖Λ.L1.ω₁‖⁻¹ ≤ E)
    (h2 : ‖Λ.L2.ω₁‖⁻¹ ≤ E) (i : Fin 4) : ‖Λ.complexDef_473 i‖⁻¹ ≤ E := by
  have r1 := Λ.aux_sym_10529.2.2
  have r2 := Λ.aux_sym_3014.2.2
  have a1 := aux_ne_zero_lem_1055 Λ.L1
  have aux_sym_8407 := aux_ne_zero_lem_1055 Λ.L2
  have aux_sym_1323 : ‖Λ.L1.ω₁‖ ≤ ‖Λ.L1.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 a1)] at r1; linarith
  have aux_sym_1492 : ‖Λ.L2.ω₁‖ ≤ ‖Λ.L2.ω₂‖ := by
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 aux_sym_8407)] at r2; linarith
  fin_cases i
  · simpa [AuxNs420.complexDef_473] using h1
  · simp only [AuxNs420.complexDef_473]
    simpa using (inv_anti₀ (norm_pos_iff.2 a1) aux_sym_1323).trans h1
  · simpa [AuxNs420.complexDef_473] using h2
  · simp only [AuxNs420.complexDef_473]
    simpa using (inv_anti₀ (norm_pos_iff.2 aux_sym_8407) aux_sym_1492).trans h2

theorem complex_norm_le_lem_118 {l : ℂ} (Λ : AuxNs420 l) (a : ℕ) (B : ℝ) (hB : ∀ i j, |(Λ.M i j : ℝ)| ≤ B)
    (hB1 : 1 ≤ B) (i : Fin 4) : ‖(Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i‖ ≤ B * (1 + a) := by
  have ha : (0 : ℝ) ≤ a := by positivity
  have key : ∀ m n : ℤ, |(m : ℝ)| ≤ B → |(n : ℝ)| ≤ B → ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ B * (1 + a) := by
    intro m n hm hn
    calc ‖(m : ℂ) + (a : ℂ) * (n : ℂ)‖ ≤ ‖(m : ℂ)‖ + ‖(a : ℂ)‖ * ‖(n : ℂ)‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ B + a * B := by
          rw [Complex.norm_intCast, Complex.norm_intCast, Complex.norm_natCast]; gcongr
      _ = B * (1 + a) := by ring
  fin_cases i
  · simpa [AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725] using key _ _ (hB 0 0) (hB 0 1)
  · simpa [AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725] using key _ _ (hB 1 0) (hB 1 1)
  · simp [AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725]; nlinarith
  · simp [AuxNs420.aux_sym_3055, AuxNs420.aux_sym_2416, AuxNs420.aux_sym_3725]; nlinarith

theorem exp_le_lem_340 (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    Real.exp (-(20 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ)) ≤ (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ)) := by
  have hl : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [Real.rpow_def_of_pos (by positivity)]
  apply Real.exp_le_exp.2
  have aux_sym_5417 : Real.log (4 * ℓ) ≤ 4 * ℓ := Real.log_le_self (by positivity)
  have hY : 0 ≤ 5 * (ℓ : ℝ) * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ := by unfold aux_sym_8266.aux_sym_6392.A.aux_sym_6285; positivity
  nlinarith

set_option maxHeartbeats 400000 in
theorem aux_lem_28903 (h_step_1831 : numberFieldRingHomComplexDef_11) (h2f : numberFieldRingHomComplexDef_5) (h2g : numberFieldRingHomComplexDef_7) (h_step_37123 : numberFieldRingHomComplexDef_12) (h_step_28678 : mvpolyComplexAevalDef_7) : numberFieldMvpolyRingHomDef_10 := by
  intro l Λ ℓ K1 _ _ ι l1 r H F aux_sym_8921 h_step_41736 a ha k hk
  have aux_sym_464 := H.aux_sym_464
  have h_step_47870 : 1 ≤ ℓ := le_trans (by norm_num) aux_sym_464
  have hℓ : (46000 : ℝ) ≤ ℓ := by exact_mod_cast aux_sym_464
  have h_step_6812 : (0 : ℝ) < ℓ := by linarith
  obtain ⟨he1, aux_sym_5187⟩ := h_step_1831 l Λ ℓ K1 ι l1 r H
  obtain ⟨-, hf2⟩ := h2f l Λ ℓ K1 ι l1 r H
  have hg := h2g l Λ ℓ K1 ι l1 r H
  have h_step_41110 := aux_sym_9794 Λ H
  have hN1 : (1 : ℝ) ≤ Λ.N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (aux_ne_zero_lem_967 Λ)
  have h_step_22780 : (a : ℝ) ≤ aux_sym_5232 ℓ := by exact_mod_cast ha
  have hT := aux_eq_lem_1640 ℓ
  have aux_sym_4786 : (0 : ℝ) ≤ aux_sym_5232 ℓ := by positivity
  have hB1 : (1 : ℝ) ≤ 2 * Λ.N * ℓ := by nlinarith
  have aux_sym_4104 : (1 : ℝ) ≤ 2 * Λ.N * ℓ * (1 + aux_sym_5232 ℓ + ℓ) :=
    one_le_mul_of_one_le_of_one_le hB1 (by linarith)
  obtain ⟨R, h_step_40938⟩ : ∃ R : ℝ, R = Real.exp (-(aux_sym_7793 ℓ + ℓ)) := ⟨_, rfl⟩
  have h_step_12408 : 0 < R := by rw [h_step_40938]; exact Real.exp_pos _
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (ℓ / 100) := ⟨_, rfl⟩
  have h_step_4308 : 0 < E := by rw [hE]; exact Real.exp_pos _
  rw [← hE] at he1 aux_sym_5187
  obtain ⟨aux_sym_7932, h_step_33515⟩ : ∃ aux_sym_7932 : ℝ, aux_sym_7932 = 2 * Λ.N * ℓ * (1 + aux_sym_5232 ℓ + ℓ) * E := ⟨_, rfl⟩
  have h_step_36839 : 4 * ℓ * aux_sym_7932 ≤ Real.exp ℓ := by
    rw [h_step_33515, hT, hE]; exact exp_le_lem_314 hℓ h_step_41110 (by linarith)
  have h_step_8498 : E ≤ aux_sym_7932 := by rw [h_step_33515]; exact le_mul_of_one_le_left h_step_4308.le aux_sym_4104
  have h_step_53053 : 0 < aux_sym_74 ℓ := Real.exp_pos _
  have hrr1 : aux_sym_74 ℓ ≤ 1 := Real.exp_le_one_iff.2 (by unfold aux_sym_7793; nlinarith)
  have h_step_17588 : 1 / (4 * (ℓ : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hRK : R * aux_sym_7932 ≤ 1 / (4 * ℓ) * aux_sym_74 ℓ := by
    have hR' : R = aux_sym_74 ℓ * Real.exp (-ℓ) := by
      rw [h_step_40938, aux_sym_74, ← Real.exp_add]; congr 1; ring
    have h4 : Real.exp (-ℓ) * aux_sym_7932 ≤ 1 / (4 * ℓ) := by
      rw [le_div_iff₀ (by positivity), Real.exp_neg]
      have : (Real.exp ℓ)⁻¹ * aux_sym_7932 * (4 * ℓ) = (4 * ℓ * aux_sym_7932) / Real.exp ℓ := by ring
      rw [this]
      exact div_le_one_of_le₀ h_step_36839 (Real.exp_pos _).le
    rw [hR']
    calc aux_sym_74 ℓ * Real.exp (-ℓ) * aux_sym_7932 = aux_sym_74 ℓ * (Real.exp (-ℓ) * aux_sym_7932) := by ring
      _ ≤ aux_sym_74 ℓ * (1 / (4 * ℓ)) := by gcongr
      _ = 1 / (4 * ℓ) * aux_sym_74 ℓ := by ring
  have h_step_53764 : R * aux_sym_7932 ≤ aux_sym_74 ℓ := hRK.trans (mul_le_of_le_one_left h_step_53053.le h_step_17588)
  have h_step_44763 : R * aux_sym_7932 ≤ 1 / (4 * ℓ) := hRK.trans (mul_le_of_le_one_right (by positivity) hrr1)
  obtain ⟨aux_sym_584, h_step_37186⟩ : ∃ aux_sym_584 : ℝ,
      aux_sym_584 = Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ) + 160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ) :=
    ⟨_, rfl⟩
  have h_step_25833 : 0 < aux_sym_36 Λ ℓ := by
    unfold aux_sym_36
    have := norm_pos_iff.2 (aux_ne_zero_lem_1055 Λ.L2)
    positivity
  have hη : (aux_sym_36 Λ ℓ : ℂ) ≠ 0 := by exact_mod_cast h_step_25833.ne'
  have key : ∀ w : ℂ, ‖w‖ ≤ R →
      w ∈ aux_sym_8452 Λ (fun i => Λ.complexDef_473 i / 2) (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) ∧
      ‖MvPolynomial.eval (Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i)
        (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ aux_sym_584 := by
    intro w hw
    have h_step_31253 := complex_lem_272 Λ ℓ hη a w
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t = w / Λ.L2.ω₁ := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s : ℂ, s = w * ((a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁) / (aux_sym_36 Λ ℓ : ℂ) := ⟨_, rfl⟩
    rw [← ht, ← hs] at h_step_31253
    have hzt : ∀ i, ‖aux_sym_9820 Λ ℓ i t s - 1 / 2‖ ≤ 1 / (4 * ℓ) := by
      intro i
      have h_step_41242 := aux_ne_zero_lem_1112 Λ i
      have hsub : aux_sym_9820 Λ ℓ i t s - 1 / 2 = w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i / Λ.complexDef_473 i := by
        have := h_step_31253 i
        rw [eq_div_iff h_step_41242]
        linear_combination this
      rw [hsub, norm_div, norm_mul, div_eq_mul_inv]
      have h1 := complex_norm_le_lem_118 Λ a (2 * Λ.N * ℓ) hg hB1 i
      have h2 := norm_le_of_complex_lem_81 Λ E he1 aux_sym_5187 i
      calc ‖w‖ * ‖(Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i‖ * ‖Λ.complexDef_473 i‖⁻¹
          ≤ R * (2 * Λ.N * ℓ * (1 + a)) * E :=
            mul_le_mul (mul_le_mul hw h1 (norm_nonneg _) h_step_12408.le) h2 (by positivity) (by positivity)
        _ = R * (2 * Λ.N * ℓ * (1 + a) * E) := by ring
        _ ≤ R * aux_sym_7932 := by
          have h3 : 1 + (a : ℝ) ≤ 1 + aux_sym_5232 ℓ + ℓ := by linarith
          rw [h_step_33515]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_step_4308.le) h_step_12408.le
        _ ≤ 1 / (4 * ℓ) := h_step_44763
    have aux_sym_8993 : ‖t‖ ≤ aux_sym_74 ℓ := by
      rw [ht, norm_div, div_eq_mul_inv]
      calc ‖w‖ * ‖Λ.L2.ω₁‖⁻¹ ≤ R * E := mul_le_mul hw aux_sym_5187 (by positivity) h_step_12408.le
        _ ≤ R * aux_sym_7932 := by gcongr
        _ ≤ aux_sym_74 ℓ := h_step_53764
    have aux_sym_8090 : ‖s‖ ≤ aux_sym_74 ℓ := by
      have h_step_29127 : ‖(aux_sym_36 Λ ℓ : ℂ)‖ = ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ) := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h_step_25833.le]; rfl
      have hτ : ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ aux_sym_5232 ℓ + ℓ := by
        calc ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ‖(a : ℂ)‖ + ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ := norm_sub_le _ _
          _ ≤ aux_sym_5232 ℓ + ℓ := by rw [Complex.norm_natCast]; linarith
      have hb := norm_pos_iff.2 (aux_ne_zero_lem_1055 Λ.L2)
      have h_step_13391 : (0 : ℝ) < 2 * Λ.N * ℓ := by linarith
      calc ‖s‖ = ‖w‖ * ‖(a : ℂ) - Λ.L2.ω₂ / Λ.L2.ω₁‖ * (2 * Λ.N * ℓ) * ‖Λ.L2.ω₁‖⁻¹ := by
            rw [hs, norm_div, norm_mul, h_step_29127]; field_simp
        _ ≤ R * (aux_sym_5232 ℓ + ℓ) * (2 * Λ.N * ℓ) * E := by gcongr
        _ = R * (2 * Λ.N * ℓ * (aux_sym_5232 ℓ + ℓ) * E) := by ring
        _ ≤ R * aux_sym_7932 := by
          have h3 : (aux_sym_5232 ℓ : ℝ) + ℓ ≤ 1 + aux_sym_5232 ℓ + ℓ := by linarith
          rw [h_step_33515]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by positivity)) h_step_4308.le) h_step_12408.le
        _ ≤ aux_sym_74 ℓ := h_step_53764
    have hS : ∀ i, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ)) ≤
        ‖complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ :=
      fun i => (exp_le_lem_340 ℓ h_step_47870).trans (h_step_37123 l Λ ℓ K1 ι l1 r H i _ (hzt i))
    have hoff : ∀ i, Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i t s ∉ (Λ.aux_sym_7739 i).lattice := by
      intro i hm
      have hY : 1 / (4 * (ℓ : ℝ)) ≤ aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ + 2 := by
        have : 0 ≤ aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ := by unfold aux_sym_8266.aux_sym_6392.A.aux_sym_6285; positivity
        linarith
      have aux_sym_6739 : |(aux_sym_9820 Λ ℓ i t s).im| ≤ aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ + 2 := by
        have e1 : (aux_sym_9820 Λ ℓ i t s - 1 / 2).im = (aux_sym_9820 Λ ℓ i t s).im := by simp
        have := Complex.abs_im_le_norm (aux_sym_9820 Λ ℓ i t s - 1 / 2)
        rw [e1] at this
        linarith [hzt i]
      have h0 := eq_zero_of_complex_lem_52 Λ ℓ i _ aux_sym_6739 hm
      have := hS i
      rw [h0, norm_zero] at this
      exact absurd this (not_le.2 (Real.exp_pos _))
    refine ⟨?_, ?_⟩
    · simp only [aux_sym_8452, Set.mem_ofPred_eq]
      intro i
      rw [← h_step_31253 i]
      exact hoff i
    · have heq := h_step_28678 l Λ ℓ F t s aux_sym_8921 hoff
      have hG : MvPolynomial.eval (Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i)
            (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F)) =
          MvPolynomial.aeval (Λ.aux_sym_18 fun i => Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i t s)
            (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F)) := by
        have hf : (fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i) =
            fun i => Λ.complexDef_473 i * aux_sym_9820 Λ ℓ i t s := funext fun i => (h_step_31253 i).symm
        rw [hf]
        rfl
      rw [hG]
      have hp0 : 0 < Real.exp (-(160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ)) := Real.exp_pos _
      have hP : Real.exp (-(160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ)) ≤
          ‖∏ i, complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * aux_sym_4818 ℓ)‖ := by
        rw [norm_prod]
        simp_rw [norm_pow]
        calc Real.exp (-(160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ))
            = ∏ _i : Fin 4, Real.exp (-(20 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ)) ^ (2 * aux_sym_4818 ℓ) := by
              rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
                ← Real.exp_nat_mul]
              congr 1; push_cast; ring
          _ ≤ ∏ i, ‖complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s)‖ ^ (2 * aux_sym_4818 ℓ) :=
              Finset.prod_le_prod₀ (fun i _ => by positivity)
                (fun i _ => pow_le_pow_left₀ (by positivity) (hS i) _)
      have h_step_22666 := h_step_41736 t s aux_sym_8993 aux_sym_8090
      rw [heq, norm_mul] at h_step_22666
      have h_step_5230 := lt_of_lt_of_le hp0 hP
      calc _ ≤ Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ)) /
              ‖∏ i, complexFinsetProdDef_2 Λ ℓ i (aux_sym_9820 Λ ℓ i t s) ^ (2 * aux_sym_4818 ℓ)‖ := by
            rw [le_div_iff₀ h_step_5230]; linarith
        _ ≤ Real.exp (-(14 / 10 * aux_sym_7793 ℓ * aux_sym_5232 ℓ)) /
              Real.exp (-(160 * (ℓ : ℝ) ^ 2 * aux_sym_8266.aux_sym_6392.A.aux_sym_6285 ℓ * aux_sym_4818 ℓ)) :=
            div_le_div_of_nonneg_left (Real.exp_pos _).le hp0 hP
        _ = aux_sym_584 := by rw [h_step_37186, ← Real.exp_sub]; congr 1; ring
  have hsub : Metric.closedBall (0 : ℂ) R ⊆ aux_sym_8452 Λ (fun i => Λ.complexDef_473 i / 2) (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) :=
    fun w hw => (key w (mem_closedBall_zero_iff.1 hw)).1
  have hdc : DiffContOnCl ℂ (fun w => MvPolynomial.eval
      (Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i)
      (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))) (Metric.ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0 : ℂ) h_step_12408.ne']
    exact (mvpoly_complex_lem_25 Λ (fun i => Λ.complexDef_473 i / 2) (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) _).mono hsub
  have hC : ∀ w ∈ Metric.sphere (0 : ℂ) R, ‖MvPolynomial.eval
      (Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i)
      (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))‖ ≤ aux_sym_584 :=
    fun w hw => (key w (by rw [mem_sphere_zero_iff_norm] at hw; exact hw.le)).2
  have h_step_38345 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k h_step_12408 hdc hC
  have aux_sym_2022 : aux_sym_9676 Λ F a k = iteratedDeriv k (fun w => MvPolynomial.eval
      (Λ.aux_sym_18 fun i => Λ.complexDef_473 i / 2 + w * (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) i)
      (mvpolyAlgHomComplexDef_14 (MvPolynomial.map (Int.castRingHom ℂ) F))) 0 := by
    rw [of_complex_lem_498 Λ (fun i => Λ.complexDef_473 i / 2) (Λ.aux_sym_3055 + (a : ℂ) • Λ.aux_sym_2416) _ k 0
      (hsub (Metric.mem_closedBall_self h_step_12408.le))]
    simp [aux_sym_9676, AuxNs420.aux_decl_421]
  rw [aux_sym_2022]
  refine h_step_38345.trans ?_
  rw [h_step_37186, h_step_40938]
  exact aux_le_lem_9194 ℓ k aux_sym_464 hk

end Proof

end

end aux_sym_8266.aux_sym_6392.AuxNs4534
