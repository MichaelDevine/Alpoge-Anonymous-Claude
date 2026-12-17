module

public import Proofs.Measure.MeasureZmodPrime83
public import Proofs.Measure.MeasurableMeasureExp12
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.Measure.MeasureExpLog8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4430.MeasureExpNs9

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

def aux_decl_670 (sc : AuxStruct286) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : AuxStruct286 where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  aux_sym_7862 := sc.aux_sym_7862
  aux_sym_1418 := sc.aux_sym_1418
  log_fld_46 := sc.log_fld_46.trans (by linarith [sc.aux_sym_5686])
  aux_sym_5686 := by linarith [sc.aux_sym_5686]
  aux_sym_10381 := hG
  aux_sym_1729 := by have := sc.aux_sym_5686; positivity
  aux_sym_2272 := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.aux_sym_5686]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  aux_sym_3445 := sc.aux_sym_3445
  fld_2523 := by
    have hT : 0 < sc.T := by linarith [sc.aux_sym_5686]
    refine sc.fld_2523.trans (pow_le_pow_left₀ (div_nonneg sc.aux_sym_1729.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  fld_1990 := by
    have he0 := sc.aux_sym_1729
    have h_step_41509 : 0 ≤ sc.G := by linarith [sc.aux_sym_10381, sc.aux_sym_5686]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.aux_sym_5686; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.fld_1990
    exact div_le_div_of_nonneg_left h_step_41509 he0 (by linarith)

theorem aux_lem_5180 (hS : expNnrealDef_4) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (s : AuxStruct286) (g : aux_sym_6503) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      AuxNs1802 c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.AuxNs3805 s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.AuxNs3805 (aux_decl_670 s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.AuxNs3805 (aux_decl_670 s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := nnreal_le_lem_34 hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ h_step_10179 Q _ hQ h_step_6634 J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, h_step_37521⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := h_step_10179
  have hT := s.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ s.T := by linarith
  have aux_sym_4786 : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans hW.2.2.1
  have h_step_45884 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_12965 : s.T ≤ g.β * s.T := le_mul_of_one_le_left aux_sym_4786.le hβ
  have h_step_8061 : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have h_step_47505 : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) h_step_8061 j
  have aux_sym_4670 : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := h_step_8061
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_12965 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_step_45884 (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_step_47505 _) (by positivity) aux_sym_4786.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ aux_sym_9572 (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have h_step_51153 : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨aux_sym_4670, h_step_51153, ?_, ?_⟩
  · exact aux_sym_9833.AuxNs1686.AuxNs3805.aux_decl_337 w J (sc' := aux_decl_670 s k aux_sym_4670 h_step_51153) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.aux_sym_1729]) le_rfl le_rfl J.hat
  have h_step_8670 : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have h_step_43722 : 2 * ((k + 1) * cH) ≤ C := by
    have aux_sym_7858 : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have aux_sym_6910 : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have h_step_1635 : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log h_step_1635 (hW.2.2.2.1.trans s.aux_le_lem_5434)
    rw [Real.log_pow] at h1
    linarith [s.log_le_lem_36]
  have h_step_41741 : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg h_step_45884
  have h_step_18580 : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) aux_sym_9572)
  have h_step_49865 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have h_step_32845 : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) h_step_41741
  have h_step_34840 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) h_step_41741
  have h_step_44204 : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have h_step_46586 : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) h_step_8061
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log aux_sym_4786 h_step_12965]
  have h_step_42976 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_step_8187 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set aux_sym_1090 : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have h_step_2996 : 1 ≤ aux_sym_1090 := by rw [hM1]; nlinarith
  have h_step_48248 : Real.log aux_sym_1090 ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have h_step_12781 : Real.log M2 ≤ 3 * s.T / 2 := by
    have h_step_33655 : 0 < s.Y := by linarith [s.aux_le_lem_6323]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left h_step_42976 (Nat.cast_nonneg _)
    have h2 := s.log_fld_46
    nlinarith
  set M : ℝ := max aux_sym_1090 M2 with hM
  have h_step_50255 : 1 ≤ M := h_step_2996.trans (le_max_left _ _)
  have h_step_14570 : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total aux_sym_1090 M2 with h | h
    · rw [hM, max_eq_right h]; exact h_step_12781
    · rw [hM, max_eq_left h]; exact h_step_48248
  have h_step_9729 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨h_step_9729.ne'⟩
  have h_step_43895 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_step_30845 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_step_44939 : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) h_step_30845
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, h_step_44939, ?_⟩
  · have h1 : aux_sym_1090 ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans h_step_43895
    have h_step_34208 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right h_step_37521 (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) h_step_34208
      _ = s.τ * aux_sym_1090 := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.aux_sym_3445.le
  · have aux_sym_5406 : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (h_step_47505 _).trans (pow_le_pow_right₀ aux_sym_9572 h_step_43722)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (h_step_47505 _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_step_45884 h_step_8670
    have he1 : s.e ≤ 1 := s.aux_sym_2272.trans (by rw [div_le_one aux_sym_4786]; exact aux_sym_9572)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.aux_sym_1729.le aux_sym_9572
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.aux_sym_1729.le aux_sym_4786.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) aux_sym_5406
      exact s.fld_2523.trans (h2.trans (h1.trans (he.trans h3)))
    have aux_sym_4200 : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast h_step_9729 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans h_step_43895
    have h_step_36235 : aux_sym_4585 cH s g ((4 * s.T) ^ (k + 1)) :=
      aux_lem_12702 hW ((by linarith : s.T ≤ 4 * s.T).trans h_step_44204) aux_sym_5406 hb
    exact hH w (aux_decl_670 s k aux_sym_4670 h_step_51153) g ((4 * s.T) ^ (k + 1)) h_step_44204 le_rfl h_step_36235 (hb.trans hG) hτ h_step_37521 a ⌈M⌉₊
      J.aux_sym_3831 hon J.le_one hQb aux_sym_4200

end aux_sym_10207.AuxNs4430.MeasureExpNs9
