module
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.Measure.MeasureZmodDist67

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
namespace AuxNs4016

section MatrixPrimeNs
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem aux_le_lem_10002 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : S ^ 10 ≤ wd := by
  have hS : (100 : ℝ) ≤ S := h_step_51115.aux_sym_2732.1
  have h_step_714 : 1 ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have h1 : S ^ 10 ≤ S ^ κ := pow_le_pow_right₀ (by linarith) h_step_51115.fld_1405
  have h2 : S ^ κ ≤ (S * g.expDef_36 L) ^ κ :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) h_step_714) κ
  have h3 : g.β ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211
    exact le_mul_of_one_le_right g.fld_2271.le h_step_714
  have h4 : g.auxDef_4211 L ≤ g.auxDef_4211 L * (m : ℝ) ^ (40 * κ + 2) :=
    le_mul_of_one_le_right (g.fld_2271.le.trans h3) (one_le_pow₀ hm1)
  linarith [h_step_51115.fld_2737, h_step_51115.fld_1878]

theorem aux_le_lem_10203 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {n q : ℕ}
    (hq : AuxNs5372 κ ω m ℓ S wd n q) (ι : Type) [Fintype ι] [DecidableEq ι] :
    AuxNs2627 ω S n (fun _ : ι => q) ∧ ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
  have hS : (100 : ℝ) ≤ S := h_step_51115.aux_sym_2732.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have h_step_40688 := aux_le_lem_10002 h_step_51115
  have hX : S ^ 11 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have : S ^ 10 ≤ 4 * ((m : ℝ) ^ 2 * wd) := by
      have h_step_45511 : 0 < wd := lt_of_lt_of_le (by positivity) h_step_40688
      have : wd ≤ (m : ℝ) ^ 2 * wd := le_mul_of_one_le_left h_step_45511.le (one_le_pow₀ hm1)
      linarith
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this (by linarith)
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := le_trans (one_le_pow₀ (by linarith)) hX
  have h_step_6856 : 8 * S ^ 40 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ := by
    have h_step_42554 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ hX1 h_step_51115.fld_1405
    have h_step_11541 : (S ^ 11) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 :=
      pow_le_pow_left₀ (by positivity) hX 10
    have h_step_48093 : (8 : ℝ) ≤ S ^ 70 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
    have : 8 * S ^ 40 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]
      calc 8 * S ^ 40 ≤ S ^ 70 * S ^ 40 := mul_le_mul_of_nonneg_right h_step_48093 (by positivity)
        _ = S ^ 110 := by ring
    linarith
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_step_51115.fld_1405] : κ ≠ 0)
    linarith [h_step_51115.fld_581, h_step_51115.fld_1188]
  have aux_sym_5417 : Real.log q ≤ S := by
    have h3 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [h_step_51115.fld_1188]) hℓ 2
      nlinarith
    have h4 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by linarith [h_step_51115.fld_1405])
    linarith [hq.2, h_step_51115.fld_1307]
  have hP : ∀ P ∈ ω.S, 8 * (P : ℝ) ^ n * S ^ 40 ≤ q := by
    intro P hP
    have := hq.1 P hP
    have h_step_43576 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
    nlinarith
  refine ⟨fun _ => ⟨aux_sym_5417, fun P hP' => ?_⟩, hP⟩
  have h_step_21241 := hP P hP'
  have h_step_43576 : (0 : ℝ) ≤ (P : ℝ) ^ n := by positivity
  have h_step_47146 : S ^ 20 ≤ S ^ 40 := pow_le_pow_right₀ (by linarith) (by norm_num)
  show 4 * (P : ℝ) ^ n * S ^ 20 ≤ q
  have : 4 * (P : ℝ) ^ n * S ^ 20 ≤ 8 * (P : ℝ) ^ n * S ^ 40 := by
    have : (0 : ℝ) ≤ S ^ 20 := by positivity
    nlinarith
  linarith

theorem aux_lem_11320 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {κ' n q : ℕ} (hκ : κ' ≤ κ)
    (hq : AuxNs5372 κ ω m ℓ S wd n q) : AuxNs5372 κ' ω m ℓ S wd n q := by
  have hS : (100 : ℝ) ≤ S := h_step_51115.aux_sym_2732.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have h_step_40688 := aux_le_lem_10002 h_step_51115
  have hX1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
    have h1 : (1 : ℝ) ≤ wd := le_trans (one_le_pow₀ (by linarith)) h_step_40688
    have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm1
    have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le h2 h1
    nlinarith
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 hκ) (by positivity)

theorem aux_lem_30259 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {q : ℕ}
    (hq : AuxNs5372 κ ω m ℓ S wd (2 * m) q) : AuxNs5372 κ ω m ℓ S wd 1 q := by
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have hm : 1 ≤ 2 * m := by
    have : 1 ≤ m := by exact_mod_cast hm1
    omega
  have hS : (100 : ℝ) ≤ S := h_step_51115.aux_sym_2732.1
  have h_step_45511 : 0 < wd := lt_of_lt_of_le (by positivity) (aux_le_lem_10002 h_step_51115)
  refine ⟨fun P hP => le_trans ?_ (hq.1 P hP), hq.2⟩
  have hP1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (le_trans (by norm_num) (ω.aux_sym_9979 P hP))
  exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ hP1 hm)
    (pow_nonneg (by positivity) _)

theorem aux_le_lem_4461 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {e : ℝ} (he0 : 0 ≤ e)
    (he : e ≤ ((m : ℝ) ^ 30)⁻¹) :
    (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S ≤ 1 ∧ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 3 / S ≤ 1 ∧
      (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
        (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S ≤ 1 ∧
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 + 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 *
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e) * (2 * m * ℓ) ≤
        (((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2 := by
  have hx : (10 : ℝ) ^ 6 ≤ m := h_step_51115.m_ge
  have hx0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hx
  have hx1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hx
  have h_step_37854 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have hA := h_step_51115.aux_sym_4136
  have h_step_52864 : (m : ℝ) ^ 30 ≤ S := le_trans (pow_le_pow_right₀ hx1 (by linarith [h_step_51115.fld_1405])) h_step_51115.fld_1307
  have hℓ : ℓ ≤ m := by
    have h1 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
    have : 200 * ℓ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h1 (by linarith [h_step_51115.fld_1405] : κ ≠ 0)
    linarith [h_step_51115.fld_581, h_step_51115.fld_1188]
  have h_step_6812 : 0 ≤ ℓ := by linarith [h_step_51115.fld_1188]
  set U : ℝ := ((m : ℝ) ^ 24)⁻¹ with hU
  have h_step_23455 : 0 ≤ U := by positivity
  have aux_sym_5336 : (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ ≤ 2 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hA
      _ = 2 * U * (m : ℝ) ^ 30 := by rw [hU]; field_simp
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ h_step_37854 hA 2
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have aux_sym_5555 : ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ ≤ 4 * U := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    calc ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := hA2
      _ ≤ 4 * (m : ℝ) ^ 14 := by
        have : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 14 := pow_le_pow_right₀ hx1 (by norm_num)
        linarith
      _ = 4 * U * (m : ℝ) ^ 38 := by rw [hU]; field_simp
  have h_step_21414 : ((m : ℝ) ^ 30)⁻¹ ≤ U := by
    rw [hU]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hx1 (by norm_num))
  have aux_sym_3657 : 1 / S ≤ U := by
    rw [one_div]
    exact le_trans (inv_anti₀ (by positivity) h_step_52864) h_step_21414
  have hS0 : 0 ≤ 1 / S := by
    have : (0 : ℝ) < S := lt_of_lt_of_le (by positivity) h_step_52864
    positivity
  have h_step_24557 : U ≤ 1 / 100 := by
    rw [hU, inv_le_comm₀ (by positivity) (by norm_num)]
    calc ((1 : ℝ) / 100)⁻¹ = 100 := by norm_num
      _ ≤ (m : ℝ) := by linarith
      _ ≤ (m : ℝ) ^ 24 := le_self_pow₀ hx1 (by norm_num)
  have ha0 : 0 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by positivity
  have aux_sym_989 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ := by positivity
  have h_step_45310 : 3 / S = 3 * (1 / S) := by ring
  have h_step_17716 : 4 / S = 4 * (1 / S) := by ring
  refine ⟨by linarith, by linarith, by rw [h_step_45310]; linarith, by rw [h_step_17716]; linarith, ?_⟩
  set E := (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S + ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) +
          (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 38)⁻¹ + 1 / S) + 4 / S + e with hE
  have h_step_53937 : E ≤ 16 * U := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_step_4308 : 0 ≤ E := by
    have : 4 / S = 4 * (1 / S) := by ring
    rw [hE, this]; linarith
  have h_step_18726 : 0 ≤ 2 * (m : ℝ) * ℓ := by positivity
  have hz : 2 * (m : ℝ) * ℓ ≤ 2 * (m : ℝ) * m := mul_le_mul_of_nonneg_left hℓ (by positivity)
  have hB0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 := by positivity
  have step : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2) ^ 2 * E * (2 * m * ℓ) ≤
      10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) := by
    have h1 : (((2 : ℝ) ^ h) ^ 2) ^ 2 ≤ ((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hA2 hB0
    have h2 := mul_le_mul h1 h_step_53937 h_step_4308 (by positivity)
    have h3 := mul_le_mul h2 hz h_step_18726 (by positivity)
    nlinarith
  have h_step_26588 : 10 ^ 4 * (((2 : ℝ) ^ h) ^ 2 * (4 * (m : ℝ) ^ 12)) * (16 * U) * (2 * m * m) =
      ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) := by
    rw [hU]; field_simp; norm_num
  have h_step_46769 : 2560000 * ((m : ℝ) ^ 10)⁻¹ ≤ ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have : (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx 6)
    calc (2560000 : ℝ) ≤ (m : ℝ) ^ 6 := this
      _ = ((m : ℝ) ^ 4)⁻¹ * (m : ℝ) ^ 10 := by field_simp
  have hsq : (((m : ℝ) ^ 2)⁻¹) ^ 2 = ((m : ℝ) ^ 4)⁻¹ := by rw [inv_pow, ← pow_mul]
  rw [hsq]
  have : ((2 : ℝ) ^ h) ^ 2 * (1280000 * ((m : ℝ) ^ 10)⁻¹) ≤ ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) hB0
  nlinarith

theorem aux_le_lem_163 (h_step_51115 : AuxNs2226 κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + 3 * S ^ 30 ≤ G ∧
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31 +
        ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * (5 * (m * (m * wd)) * (200 * ℓ) ^ κ)) + S ^ 31) +
        (((2 : ℝ) ^ h) ^ 2 * (m * wd) + S ^ 31) + S ^ 31 ≤
        ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3) ∧
      (((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ ω.Λ := by
  have hS : (100 : ℝ) ≤ S := h_step_51115.aux_sym_2732.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_step_51115.m_ge
  have h_step_47870 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
  have hκ := h_step_51115.fld_1405
  have h_step_714 : 1 ≤ g.expDef_36 L := by
    unfold aux_sym_6503.expDef_36
    exact Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
  have hk : S ^ 10 ≤ (k : ℝ) := le_trans (pow_le_pow_right₀ (by linarith) hκ) h_step_51115.aux_sym_4204
  have aux_sym_6640 : (1 : ℝ) ≤ k := le_trans (one_le_pow₀ (by linarith)) hk
  have h_step_16911 : S ^ 11 ≤ (k : ℝ) * S := by
    calc S ^ 11 = S ^ 10 * S := by ring
      _ ≤ (k : ℝ) * S := mul_le_mul_of_nonneg_right hk (by linarith)
  have h_step_52988 : (1 : ℝ) ≤ (k : ℝ) * S := le_trans (one_le_pow₀ (by linarith)) h_step_16911
  have hβ : S ^ 31 ≤ g.β := by
    have h1 : (S ^ 11) ^ 10 ≤ ((k : ℝ) * S) ^ 10 := pow_le_pow_left₀ (by positivity) h_step_16911 10
    have h2 : ((k : ℝ) * S) ^ 10 ≤ ((k : ℝ) * S) ^ κ := pow_le_pow_right₀ h_step_52988 hκ
    have h3 : ((k : ℝ) * S) ^ κ ≤ (k : ℝ) * ((k : ℝ) * S) ^ κ :=
      le_mul_of_one_le_left (by positivity) aux_sym_6640
    have h4 : S ^ 31 ≤ (S ^ 11) ^ 10 := by
      rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith [h_step_51115.fld_2382]
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hβ
  have hj : g.β ≤ g.auxDef_4211 L := by
    unfold aux_sym_6503.auxDef_4211
    exact le_mul_of_one_le_right g.fld_2271.le h_step_714
  have hj1 : (1 : ℝ) ≤ g.auxDef_4211 L := le_trans h_step_10953 hj
  have h_step_26083 : g.auxDef_4211 L ≤ wd := le_trans
    (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hm1)) h_step_51115.fld_1878
  have h_step_24868 : S ^ 31 ≤ wd := by linarith
  have h_step_36967 : (1 : ℝ) ≤ wd := by linarith
  have h_step_2670 : (m : ℝ) ^ 12 ≤ wd := by
    have h1 : (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ + 2) := pow_le_pow_right₀ hm1 (by omega)
    have h2 : (m : ℝ) ^ (40 * κ + 2) ≤ g.auxDef_4211 L * (m : ℝ) ^ (40 * κ + 2) :=
      le_mul_of_one_le_left (by positivity) hj1
    linarith [h_step_51115.fld_1878]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have hA2 : ((2 : ℝ) ^ h) ^ 2 ≤ 4 * (m : ℝ) ^ 12 := by
    have := pow_le_pow_left₀ (by positivity) h_step_51115.aux_sym_4136 2
    calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := this
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have hP1 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ h_step_47870
  have h_step_1237 : (200 * ℓ) ^ κ ≤ (m : ℝ) := h_step_51115.fld_581
  have hc3 : (11 : ℝ) ≤ (200 * ℓ) ^ 3 := by
    have h4 : (40000 : ℝ) ≤ 200 * ℓ := by linarith [h_step_51115.fld_1188]
    have h5 := pow_le_pow_left₀ (by norm_num) h4 3
    norm_num at h5
    linarith
  set A : ℝ := (2 : ℝ) ^ h with h_step_53407
  set M : ℝ := (m : ℝ) * wd with h_step_20107
  set aux_sym_3755 : ℝ := (200 * ℓ) ^ κ with h_step_44635
  have hM1 : wd ≤ M := le_mul_of_one_le_left (by linarith) hm1
  have h_step_54353 : 0 ≤ A ^ 2 * m * M * aux_sym_3755 := by positivity
  have hX1 : A * (A * m * M * aux_sym_3755) = A ^ 2 * m * M * aux_sym_3755 := by ring
  have h_step_50073 : A * (A * (5 * (m * M) * aux_sym_3755)) = 5 * (A ^ 2 * m * M * aux_sym_3755) := by ring
  have h_step_44034 : (1 : ℝ) ≤ m * aux_sym_3755 := one_le_mul_of_one_le_of_one_le hm1 hP1
  have h_step_54556 : (1 : ℝ) ≤ A ^ 2 := one_le_pow₀ hA1
  have h_step_32240 : A ^ 2 * M ≤ A ^ 2 * m * M * aux_sym_3755 := by
    have : A ^ 2 * m * M * aux_sym_3755 = A ^ 2 * M * (m * aux_sym_3755) := by ring
    rw [this]; exact le_mul_of_one_le_right (by positivity) h_step_44034
  have aux_sym_8470 : M ≤ A ^ 2 * m * M * aux_sym_3755 := le_trans (le_mul_of_one_le_left (by positivity) h_step_54556) h_step_32240
  have h_step_38412 : S ^ 31 ≤ A ^ 2 * m * M * aux_sym_3755 := by linarith
  have hXm : A ^ 2 * m * M * aux_sym_3755 ≤ 4 * (m : ℝ) ^ 15 * wd := by
    have h1 : A ^ 2 * m * M * aux_sym_3755 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := by
      have hmM : (0 : ℝ) ≤ m * M := by positivity
      calc A ^ 2 * m * M * aux_sym_3755 = A ^ 2 * (m * M) * aux_sym_3755 := by ring
        _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) * m := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right hA2 hmM)       h_step_1237 (by positivity) (by positivity)
        _ = (4 * (m : ℝ) ^ 12) * m * M * m := by ring
    calc A ^ 2 * m * M * aux_sym_3755 ≤ (4 * (m : ℝ) ^ 12) * m * M * m := h1
      _ = 4 * (m : ℝ) ^ 15 * wd := by rw [h_step_20107]; ring
  have h_step_33812 : (200 * ℓ) ^ (κ + 3) = aux_sym_3755 * (200 * ℓ) ^ 3 := by rw [h_step_44635, pow_add]
  refine ⟨?_, ?_, ?_⟩
  ·
    have aux_sym_4939 : 256 * (m : ℝ) ^ 15 * wd ≤ G := by
      have h_step_26305 : (m : ℝ) ^ 7 ≤ wd ^ 3 := by
        have : wd ≤ wd ^ 3 := le_self_pow₀ h_step_36967 (by norm_num)
        have : (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 12 := pow_le_pow_right₀ hm1 (by norm_num)
        linarith
      have : 256 * (m : ℝ) ^ 15 * wd ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
        have e : (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 = 256 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by ring
        rw [e]
        have e2 : 256 * (m : ℝ) ^ 15 * wd = 256 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
        rw [e2]
        exact mul_le_mul_of_nonneg_left h_step_26305 (by positivity)
      linarith [h_step_51115.fld_46]
    have aux_sym_7803 : 12 * S ^ 31 ≤ G := by
      have h_step_9170 : (12 : ℝ) ≤ S ^ 19 := le_trans (by norm_num) (le_trans hS (le_self_pow₀ (by linarith) (by norm_num)))
      have : 12 * S ^ 31 ≤ S ^ 50 := by
        calc 12 * S ^ 31 ≤ S ^ 19 * S ^ 31 := mul_le_mul_of_nonneg_right h_step_9170 (by positivity)
          _ = S ^ 50 := by ring
      linarith [h_step_51115.aux_sym_2732.2.1]
    have h_step_16240 : S ^ 30 ≤ S ^ 31 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [hX1, h_step_50073]
    nlinarith
  ·
    rw [hX1, h_step_50073, h_step_33812]
    have : 11 * (A ^ 2 * m * M * aux_sym_3755) ≤ A ^ 2 * m * M * (aux_sym_3755 * (200 * ℓ) ^ 3) := by
      have e : A ^ 2 * m * M * (aux_sym_3755 * (200 * ℓ) ^ 3) = (A ^ 2 * m * M * aux_sym_3755) * (200 * ℓ) ^ 3 := by ring
      rw [e, mul_comm 11]
      exact mul_le_mul_of_nonneg_left hc3 h_step_54353
    linarith
  ·
    have h_step_28503 : (200 * ℓ) ^ (κ + 3) ≤ (m : ℝ) ^ 2 := by
      have h1 : (200 * ℓ) ^ (κ + 3) ≤ (200 * ℓ) ^ (κ + κ) := pow_le_pow_right₀ h_step_47870 (by omega)
      have h2 : (200 * ℓ) ^ (κ + κ) = aux_sym_3755 * aux_sym_3755 := by rw [h_step_44635, pow_add]
      have h3 : aux_sym_3755 * aux_sym_3755 ≤ (m : ℝ) * m := mul_le_mul h_step_1237 h_step_1237 (by positivity) (by positivity)
      nlinarith
    have hpr : A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ 4 * (m : ℝ) ^ 16 * wd := by
      calc A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) ≤ (4 * (m : ℝ) ^ 12) * m * M * (m : ℝ) ^ 2 := by
            apply mul_le_mul _ h_step_28503 (by positivity) (by positivity)
            have hmM : (0 : ℝ) ≤ m * M := by positivity
            calc A ^ 2 * m * M = A ^ 2 * (m * M) := by ring
              _ ≤ (4 * (m : ℝ) ^ 12) * (m * M) := mul_le_mul_of_nonneg_right hA2 hmM
              _ = (4 * (m : ℝ) ^ 12) * m * M := by ring
        _ = 4 * (m : ℝ) ^ 16 * wd := by rw [h_step_20107]; ring
    have h_step_11788 : 0 ≤ A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3) := by positivity
    have hsq : (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ 16 * (m : ℝ) ^ 32 * wd ^ 2 := by
      calc (A ^ 2 * m * M * (200 * ℓ) ^ (κ + 3)) ^ 2 ≤ (4 * (m : ℝ) ^ 16 * wd) ^ 2 :=
            pow_le_pow_left₀ h_step_11788 hpr 2
        _ = 16 * (m : ℝ) ^ 32 * wd ^ 2 := by ring
    have aux_sym_1266 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
      have : (1 : ℝ) ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) h_step_36967
      nlinarith
    have aux_sym_5944 : 16 * (m : ℝ) ^ 32 * wd ^ 2 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 := by
      have h_step_31734 : (m : ℝ) ^ 12 ≤ wd ^ 8 := le_trans h_step_2670 (le_self_pow₀ h_step_36967 (by norm_num))
      have h_step_36010 : (1 : ℝ) ≤ S ^ 10 := one_le_pow₀ (by linarith)
      have e : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 = 4 ^ 10 * ((m : ℝ) ^ 20 * wd ^ 2) * wd ^ 8 * S ^ 10 := by ring
      rw [e]
      have e2 : 16 * (m : ℝ) ^ 32 * wd ^ 2 = 16 * ((m : ℝ) ^ 20 * wd ^ 2) * (m : ℝ) ^ 12 * 1 := by ring
      rw [e2]
      have hb : (0 : ℝ) ≤ (m : ℝ) ^ 20 * wd ^ 2 := by positivity
      apply mul_le_mul _ h_step_36010 (by norm_num) (by positivity)
      apply mul_le_mul _ h_step_31734 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right (by norm_num) hb
    have h_step_10123 : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ 10 ≤ (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ :=
      pow_le_pow_right₀ aux_sym_1266 hκ
    linarith [h_step_51115.fld_479]

end MatrixPrimeNs

end AuxNs4016
end aux_sym_9833
