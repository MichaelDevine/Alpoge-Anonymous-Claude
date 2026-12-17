module
public import Proofs.Measure.MeasureExpLogDefs4
public import Proofs.Measure.MeasurableMeasureExp16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833

theorem AuxNs5372.mono {κ κ' : ℕ} {ω : AuxNs26} {m : ℕ} {ℓ S wd : ℝ} {n q : ℕ}
    (hB : AuxNs5372 κ' ω m ℓ S wd n q) (hκ : κ ≤ κ') (h1 : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S) :
    AuxNs5372 κ ω m ℓ S wd n q := by
  refine ⟨fun P hP => le_trans ?_ (hB.1 P hP), hB.2⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hκ) (by positivity)

namespace AuxNs2226
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem aux_le_lem_10584 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : (10 : ℝ) ^ 6 ≤ m := hR.m_ge

theorem aux_lt_lem_311 (g : aux_sym_6503) (L : ℕ) : 0 < g.auxDef_4211 L :=
  mul_pos g.fld_2271 (Real.exp_pos _)

theorem aux_le_lem_4637 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : 1 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  exact le_trans (one_le_pow₀ hm) hR.fld_1307

theorem aux_le_lem_1933 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : (1 : ℝ) ≤ k :=
  le_trans (one_le_pow₀ hR.aux_le_lem_4637) hR.aux_sym_4204

theorem aux_le_lem_4901 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : 8 * g.auxDef_4211 L ≤ wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hj := aux_lt_lem_311 g L
  have h_step_21241 : (8 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) :=
    le_trans hm (le_self_pow₀ (by linarith) (by omega))
  nlinarith [hR.fld_1878]

theorem aux_lt_lem_1167 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : 0 < wd := by
  have := hR.aux_le_lem_4901; have := aux_lt_lem_311 g L; linarith

theorem aux_le_lem_7770 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : 8 * g.auxDef_4211 L ≤ (m : ℝ) * wd := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.aux_le_lem_4901; have := hR.aux_lt_lem_1167
  nlinarith

theorem aux_le_lem_1110 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) :
    8 * ((m : ℝ) * wd) ≤ (m : ℝ) ^ 2 * wd := by
  have hm : (8 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have := hR.aux_lt_lem_1167
  have : (m : ℝ) ^ 2 * wd = m * (m * wd) := by ring
  have hM : 0 < (m : ℝ) * wd := mul_pos (by linarith) (by assumption)
  rw [this]; nlinarith

end AuxNs2226

theorem exp_le_lem_250 (g : aux_sym_6503) : Real.exp g.η ≤ 50 / 49 := by
  have h := Real.exp_bound_div_one_sub_of_interval' g.fld_2681 (by linarith [g.fld_1681])
  have : 1 / (1 - g.η) ≤ 50 / 49 := by
    rw [div_le_div_iff₀ (by linarith [g.fld_1681]) (by norm_num)]; linarith [g.fld_1681]
  linarith

theorem sum_eq_lem_256 {A : ℕ} (f : Fin A × Fin A → ℝ) :
    ∑ x : Fin (A * A), f (finProdFinEquiv.symm x) = ∑ α : Fin A, ∑ a : Fin A, f (α, a) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm f, Fintype.sum_prod_type]

namespace AuxNs2226
variable {κ : ℕ} {ω : AuxNs26} {g : aux_sym_6503} {L m h k Y : ℕ} {ℓ S G wd : ℝ}

theorem exp_mem_lem_4 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {t : ℕ}
    (h1 : 0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (t * g.η))
    (h2 : g.β * Real.exp (t * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    g.β * Real.exp (t * g.η) / ((m : ℝ) ^ 2 * wd) ∈ Set.Icc (3 / 4 : ℝ) 2 := by
  have ha : 0 < (m : ℝ) ^ 2 * wd := by
    have := hR.aux_lt_lem_1167
    have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
    positivity
  have he := exp_le_lem_250 g
  constructor
  · rw [le_div_iff₀ ha]; linarith
  · rw [div_le_iff₀ ha]; nlinarith

theorem exp_lem_27 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {iA aux_sym_6470 : ℕ → ℕ}
    (hE : ∀ α < 2 ^ h, iA α ≤ aux_sym_6470 α ∧ aux_sym_6470 α ≤ g.K ∧
      0.8 * ((m : ℝ) * wd) ≤ g.β * Real.exp (iA α * g.η) ∧
      g.β * Real.exp (iA α * g.η) ≤ 1.3 * ((m : ℝ) * wd) * Real.exp g.η ∧
      0.8 * ((m : ℝ) ^ 2 * wd) ≤ g.β * Real.exp (aux_sym_6470 α * g.η) ∧
      g.β * Real.exp (aux_sym_6470 α * g.η) ≤ 1.3 * ((m : ℝ) ^ 2 * wd) * Real.exp g.η) :
    ExpStruct4 g L m (2 ^ h) k wd (fun α => g.β * Real.exp (aux_sym_6470 α * g.η) / ((m : ℝ) ^ 2 * wd)) iA aux_sym_6470 where
  m_ge := by have := hR.m_ge; exact_mod_cast (show (12 : ℝ) ≤ m by linarith)
  aux_sym_8143 := Nat.one_le_two_pow
  fld_2690 := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have : (m : ℝ) ≤ 2 ^ h := le_trans (le_self_pow₀ hm (by norm_num)) hR.aux_sym_10029
    exact_mod_cast this
  aux_sym_9473 := hR.aux_sym_9473
  fld_1439 := by
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hp : (m : ℝ) ≤ (m : ℝ) ^ 40 := le_self_pow₀ hm (by norm_num)
    have hpos : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
    calc (m : ℝ) * g.η ≤ (m : ℝ) * ((m : ℝ) ^ 40)⁻¹ :=
          mul_le_mul_of_nonneg_left hR.fld_1681 (by linarith)
      _ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hpos]; exact hp
  k_pos := by have := hR.aux_le_lem_1933; exact_mod_cast this
  aux_sym_6118 := hR.aux_lt_lem_1167
  aux_sym_1025 := fun α hα => hR.exp_mem_lem_4 (hE α hα).2.2.2.2.1 (hE α hα).2.2.2.2.2
  tiles := by
    intro α hα
    obtain ⟨h0, h1, h2, -, -, -⟩ := hE α hα
    refine ⟨?_, h0, h1⟩
    have hM := hR.aux_le_lem_7770
    have hj := aux_lt_lem_311 g L
    have hlt : g.β * Real.exp (L * g.η) < g.β * Real.exp (iA α * g.η) := by
      have : g.auxDef_4211 L = g.β * Real.exp (L * g.η) := rfl
      linarith
    have h3 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left hlt g.fld_2271.le)
    have h4 := lt_of_mul_lt_mul_right h3 g.fld_2681.le
    exact_mod_cast h4.le
  fld_356 := by
    intro α hα
    obtain ⟨-, -, -, -, h1, h2⟩ := hE α hα
    obtain ⟨hr1, aux_sym_4352⟩ := hR.exp_mem_lem_4 h1 h2
    have h_step_40688 := hR.aux_lt_lem_1167
    have hk := hR.aux_le_lem_1933
    have hj := aux_lt_lem_311 g L
    have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
    have hkj := hR.fld_2049
    rw [div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  top_eq := by
    intro α hα
    have ha : (m : ℝ) ^ 2 * wd ≠ 0 := by
      have := hR.aux_lt_lem_1167
      have hm : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hR.m_ge
      positivity
    exact div_mul_cancel₀ _ ha
  aux_sym_7602 := by
    intro α hα
    obtain ⟨-, -, h2, -, -, -⟩ := hE α hα
    have hM := hR.aux_le_lem_7770
    have hj := aux_lt_lem_311 g L
    linarith


theorem aux_le_lem_1928 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : g.β ≤ g.auxDef_4211 L / 3 := by
  have hk := hR.aux_le_lem_1933
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have aux_sym_9143 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk (one_le_pow₀ hm)
  have h_step_714 : 3 ≤ g.expDef_36 L := by have := hR.fld_1398; nlinarith
  show g.β ≤ g.β * g.expDef_36 L / 3
  have := g.fld_2271
  rw [le_div_iff₀ (by norm_num)]; nlinarith

theorem aux_le_lem_2702 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : 1 ≤ 4 * ((m : ℝ) ^ 2 * wd) * S := by
  have hS := hR.aux_le_lem_4637
  have hk := hR.aux_le_lem_1933
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have aux_sym_3668 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := one_le_pow₀ hm
  have aux_sym_9143 : (1 : ℝ) ≤ k * (m : ℝ) ^ 2 := one_le_mul_of_one_le_of_one_le hk aux_sym_3668
  have h_step_714 : 1 ≤ g.expDef_36 L := by have := hR.fld_1398; nlinarith
  have hβ : 1 ≤ g.β := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hS h_step_714)) hR.fld_2737
  have hj : 1 ≤ g.auxDef_4211 L := one_le_mul_of_one_le_of_one_le hβ h_step_714
  have h_step_40688 := hR.aux_le_lem_4901
  have h1 : 1 ≤ (m : ℝ) ^ 2 * wd := one_le_mul_of_one_le_of_one_le aux_sym_3668 (by linarith)
  nlinarith

theorem log_le_lem_339 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) {c : ℕ} (hc : 2 ≤ c) :
    2000 * Real.log m ≤ ℓ ^ c := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm
  have hS : ((40 * κ : ℕ) : ℝ) * Real.log m ≤ ℓ := by
    have := Real.log_le_log (pow_pos (by linarith) _) hR.fld_1307
    rw [Real.log_pow] at this; linarith [hR.log_fld_50]
  have hκ : (400 : ℝ) ≤ ((40 * κ : ℕ) : ℝ) := by
    have := hR.fld_1405; exact_mod_cast (by omega : 400 ≤ 40 * κ)
  have hℓ := hR.fld_1188
  have h2 : ℓ ^ 2 ≤ ℓ ^ c := pow_le_pow_right₀ (by linarith) hc
  nlinarith [mul_le_mul_of_nonneg_right hκ hlm]

theorem aux_le_lem_5845 (hR : AuxNs2226 κ ω g L m h k Y ℓ S G wd) : ((2 ^ h * 2 ^ h : ℕ) : ℝ) ≤ S ^ 3 := by
  have hm : (4 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
  have hA := hR.aux_sym_4136
  have hS := hR.aux_le_lem_4637
  have h_step_37854 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h12 : (2 : ℝ) ^ h * 2 ^ h ≤ 4 * (m : ℝ) ^ 12 := by
    calc (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) :=
          mul_le_mul hA hA h_step_37854 (by positivity)
      _ = 4 * (m : ℝ) ^ 12 := by ring
  have h13 : 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ (40 * κ) := by
    calc 4 * (m : ℝ) ^ 12 ≤ (m : ℝ) * (m : ℝ) ^ 12 :=
          mul_le_mul_of_nonneg_right hm (by positivity)
      _ = (m : ℝ) ^ 13 := by ring
      _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ (by linarith) (by have := hR.fld_1405; omega)
  push_cast
  calc (2 : ℝ) ^ h * 2 ^ h ≤ S := h12.trans (h13.trans hR.fld_1307)
    _ ≤ S ^ 3 := le_self_pow₀ hS (by norm_num)

end AuxNs2226

theorem aux_le_lem_380 {ℓ : ℝ} {κ' κ c : ℕ} (hℓ : 200 ≤ ℓ) (hκ' : κ' ≤ κ) (h_step_42554 : 10 ≤ κ) (hc : 3 * κ ≤ c) :
    4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ ^ c := by
  have h1 : (1 : ℝ) ≤ ℓ := by linarith
  have h2 : 200 * ℓ ≤ ℓ ^ 2 := by nlinarith
  calc 4 * (200 * ℓ) ^ (κ' + 3) ≤ ℓ * (ℓ ^ 2) ^ (κ' + 3) :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) h2 _) (pow_nonneg (by linarith) _)
          (by linarith)
    _ = ℓ ^ (2 * κ' + 7) := by ring
    _ ≤ ℓ ^ c := pow_le_pow_right₀ h1 (by omega)

end aux_sym_9833
