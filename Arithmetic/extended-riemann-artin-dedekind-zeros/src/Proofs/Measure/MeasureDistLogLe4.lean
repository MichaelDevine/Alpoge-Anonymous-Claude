module
public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureDistExp
public import Proofs.Measure.MeasureDistLogLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs2329

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200
open aux_sym_4249.aux_sym_1256.aux_sym_1069

private theorem dist_sum_le_of_finset_lem_4 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (aux_sym_4518 s u) (aux_sym_4518 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold aux_sym_4518
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_lem_19 _ _ _ _).trans (add_le_add le_rfl ih)

private theorem log_card_lem_14 {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type}
    [∀ α, Fintype (Γ α)] {S δ : ℝ} (hS : 100 ≤ S) (h_step_21803 : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (ω : AuxNs26)
    (hΛ : S ^ 70 ≤ ω.Λ) (hN : (Fintype.card σ : ℝ) ≤ S) {F : ∀ α, AuxStruct302 w (Γ α)} {R D o : ℝ}
    (hRS : R ≤ S) (h_step_48966 : D ≤ S) (h : ∀ α, AuxNs243 (F α) R D o) :
    AuxNs243 (AuxStruct302.aux_decl_151 F) (Fintype.card σ * R + δ)
      (Fintype.card σ * D + 2 * 10 ^ 5 * Fintype.card σ * (Fintype.card σ * R + 1) * Real.log S)
      (Fintype.card σ * o + δ) := by
  intro X hX
  have h_step_33693 : ∀ α, AuxNs2909 fun o => X o α := fun α =>
    ((aux_iff_lem_1763 (E := fun α o => X o α)).1 hX).1 α
  have h' : ∀ α, ∃ v, IsRat w.d v R D ∧ dist v ((F α).Y fun o => X o α) ≤ o := fun α => h α _ (h_step_33693 α)
  choose u hu hdu using h'
  obtain ⟨v, aux_sym_6589, h_step_37899, -⟩ := dist_log_le_of_finset_lem w.aux_sym_8186 ω hS h_step_21803 hδ₁ Finset.univ
    (by rw [Finset.card_univ]; exact hN) (u := u) (R := fun _ => R) (B := fun _ => D)
    (fun i _ => hu i) (fun _ _ => hRS) (fun _ _ => h_step_48966) hΛ
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at aux_sym_6589 h_step_37899
  refine ⟨v, aux_sym_6589, ?_⟩
  have hsum : dist (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤
      Fintype.card σ * o := by
    refine (dist_sum_le_of_finset_lem_4 _ _ _).trans ?_
    calc ∑ α, dist (u α) ((F α).Y fun o => X o α) ≤ ∑ _α : σ, o := Finset.sum_le_sum fun α _ => hdu α
      _ = Fintype.card σ * o := by simp
  have h_step_35581 := dist_triangle v (aux_sym_4518 Finset.univ u) (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α)
  show dist v (aux_sym_4518 Finset.univ fun α => (F α).Y fun o => X o α) ≤ Fintype.card σ * o + δ
  linarith

private theorem log_le_lem_83 {T G m ρ a p : ℝ} (hT : 10 ^ 6 ≤ T) (hG : T ^ 3 ≤ G) (hm0 : 0 ≤ m)
    (hm : m ≤ T ^ (1 / 1000 : ℝ)) (h_step_36804 : 1 ≤ ρ) (hρ : ρ ≤ 2 * T) (ha0 : 0 ≤ a) (hp0 : 0 ≤ p)
    (hap : a + p ≤ 2 * T) :
    ρ ≤ G ^ 2 ∧ m * G + (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    a + p ≤ G ^ 2 ∧ T ≤ G ^ 2 ∧
    ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      G ^ 2 / 4 ∧
    ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) + (G ^ 2) ^ 6 * Real.log (G ^ 16) +
      (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ G ^ 16 / 10 ^ 9 ∧
    ρ⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2) +
      (G ^ 2)⁻¹ ≤ G ^ 2 ∧
    ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
      T ^ (-((1 / 3 : ℝ) ^ 6)) := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_10464 : T ≤ T ^ 2 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_45260 : T ^ 3 = T * T ^ 2 := by ring
  have h_step_47979 : 1000 * T ^ 2 ≤ G :=
    calc 1000 * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = T ^ 3 := by ring
      _ ≤ G := hG
  have h_step_41943 : T ≤ G := by linarith [pow_two_nonneg T]
  have h_step_56194 : 2 * T ≤ G := by linarith [pow_two_nonneg T]
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have h_step_35702 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_2514 : (0 : ℝ) < G ^ 2 := by positivity
  have aux_sym_6035 : (0 : ℝ) < (G ^ 2)⁻¹ := by positivity
  have h_step_2080 : (G ^ 2)⁻¹ * G ^ 2 = 1 := inv_mul_cancel₀ h_step_2514.ne'
  have h_step_25236 : (1 : ℝ) ≤ G ^ 2 := one_le_pow₀ aux_sym_4939
  have hδ1 : (G ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_step_25236
  have h_step_47085 : G ^ 2 = G * G := by ring
  have h_step_25893 : m ≤ T := hm.trans (by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one _)
  have h_step_46111 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos h_step_41509).trans (by linarith)
  have h_step_8625 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos aux_sym_4786).trans (by linarith)
  have h_step_26677 : Real.log (G ^ 16) ≤ 16 * G := by rw [Real.log_pow]; push_cast; linarith
  have h_step_135 : 0 ≤ Real.log (G ^ 16) := Real.log_nonneg (one_le_pow₀ aux_sym_4939)
  have h_step_53237 : Real.log (T / (G ^ 2)⁻¹) ≤ 3 * G := by
    rw [div_inv_eq_mul, Real.log_mul aux_sym_4786.ne' h_step_2514.ne', Real.log_pow]; push_cast; linarith
  have h_step_55029 : 0 ≤ Real.log (T / (G ^ 2)⁻¹) :=
    Real.log_nonneg (by rw [div_inv_eq_mul]; nlinarith)
  have h_step_43070 : m * G ≤ T * G := mul_le_mul_of_nonneg_right h_step_25893 h_step_41509.le
  have h_step_902 : 0 ≤ T * G := by positivity
  have hD1 : m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 7 * 10 ^ 6 * (T ^ 2 * G ^ 2) := by
    have e1 : (1 : ℝ) ≤ T * G := one_le_mul_of_one_le_of_one_le aux_sym_9572 aux_sym_4939
    have e2 : m * G + 1 ≤ 2 * (T * G) := by linarith
    have aux_sym_7858 : 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) ≤ 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) := by
      have : 0 ≤ m * G + 1 := by positivity
      gcongr
    have aux_sym_755 : T * G ≤ T ^ 2 * G ^ 2 := mul_le_mul aux_sym_10464 h_step_35702 h_step_41509.le (by positivity)
    have aux_sym_6595 : 2 * 10 ^ 5 * T * (2 * (T * G)) * (16 * G) = 6400000 * (T ^ 2 * G ^ 2) := by ring
    linarith
  have h_step_17732 : 0 ≤ m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16) := by positivity
  have h_step_29897 : T ^ 2 * G ^ 2 ≤ G ^ 4 := by
    have : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
    calc T ^ 2 * G ^ 2 ≤ G ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = G ^ 4 := by ring
  have aux_sym_4670 : G ^ 4 ≤ G ^ 14 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_35680 : (10 : ℝ) ^ 18 ≤ G ^ 2 := by
    have aux_sym_10106 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) hT 3
    have : (10 : ℝ) ^ 18 ≤ G := by norm_num at aux_sym_10106 ⊢; linarith
    linarith
  have h_step_33487 : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ 16 * G ^ 13 := by
    have : (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) :=
      mul_le_mul_of_nonneg_left h_step_26677 (by positivity)
    calc (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (G ^ 2) ^ 6 * (16 * G) := this
      _ = 16 * G ^ 13 := by ring
  have h_step_45095 : G ^ 13 ≤ G ^ 14 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_31608 : 10 ^ 9 * (10 ^ 8 * G ^ 14) ≤ G ^ 16 := by
    have e : G ^ 16 = 10 ^ 18 * G ^ 14 + (G ^ 2 - 10 ^ 18) * G ^ 14 := by ring
    have : (0 : ℝ) ≤ (G ^ 2 - 10 ^ 18) * G ^ 14 := mul_nonneg (by linarith) (by positivity)
    nlinarith
  have h_step_49090 : ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 ≤
      250 * (T ^ 2 * G) := by
    have f1 : ρ * (m * G + (G ^ 2)⁻¹) ≤ 2 * T * (T * G + 1) :=
      mul_le_mul hρ (by linarith) (by positivity) (by linarith)
    have f2 : 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) ≤ 20 * (3 * T) * T * (4 * G) := by
      gcongr
      · linarith
      · linarith
    have aux_sym_2616 : T ≤ T ^ 2 * G := le_trans aux_sym_10464 (le_mul_of_one_le_right (by positivity) aux_sym_4939)
    have h_step_34432 : 2 * T * (T * G + 1) = 2 * (T ^ 2 * G) + 2 * T := by ring
    have h_step_10618 : 20 * (3 * T) * T * (4 * G) = 240 * (T ^ 2 * G) := by ring
    linarith
  have h_step_6737 : 250 * (T ^ 2 * G) ≤ G ^ 2 / 4 := by
    have : 1000 * T ^ 2 * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_47979 h_step_41509.le
    have e : 250 * (T ^ 2 * G) = (1000 * T ^ 2 * G) / 4 := by ring
    rw [e, h_step_47085]
    linarith
  have aux_sym_1386 : 2 * T * G ≤ G * G := mul_le_mul_of_nonneg_right h_step_56194 h_step_41509.le
  have h_step_16275 : 0 ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2 := by positivity
  have h_step_16085 : ρ⁻¹ * (ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) +
      a + 2) ≤ ρ * (m * G + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + 20 * (a + p + 1) * T * (1 + Real.log (T / (G ^ 2)⁻¹)) + a + 2 :=
    mul_le_of_le_one_left h_step_16275 (inv_le_one_of_one_le₀ h_step_36804)
  refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, h_step_49090.trans h_step_6737, ?_, ?_, by linarith, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]
    linarith
  · have g1 : ρ * (m * G + 2 * 10 ^ 5 * m * (m * G + 1) * Real.log (G ^ 16)) ≤ (2 * T) * (7 * 10 ^ 6 * G ^ 4) :=
      mul_le_mul hρ (hD1.trans (by linarith)) h_step_17732 (by linarith)
    have g2 : (a + 2) * (G ^ 2) ^ 6 * Real.log (G ^ 16) ≤ (2 * T + 2) * (16 * G ^ 13) := by
      rw [mul_assoc]
      exact mul_le_mul (by linarith) h_step_33487 (by positivity) (by linarith)
    have aux_sym_8244 : T * G ^ 4 ≤ G ^ 14 := by
      have e : G ^ 5 ≤ G ^ 14 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      have e' : T * G ^ 4 ≤ G * G ^ 4 := mul_le_mul_of_nonneg_right h_step_41943 (by positivity)
      have e'' : G * G ^ 4 = G ^ 5 := by ring
      linarith
    have aux_sym_1654 : (2 * T) * (7 * 10 ^ 6 * G ^ 4) = 14000000 * (T * G ^ 4) := by ring
    have aux_sym_4651 : (2 * T + 2) * (16 * G ^ 13) = 32 * (T * G ^ 13) + 32 * G ^ 13 := by ring
    have aux_sym_10718 : T * G ^ 13 ≤ G ^ 14 := by
      have : G ^ 14 = G * G ^ 13 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right h_step_41943 (by positivity)
    rw [le_div_iff₀ (by norm_num)]
    linarith
  · exact (inv_le_one_of_one_le₀ h_step_36804).trans h_step_25236
  ·
    have h_step_22640 : (0 : ℝ) < ρ := by linarith
    have hY : 0 ≤ (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ := by positivity
    have aux_sym_5336 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) =
        m * (1 / T) + (G ^ 2)⁻¹ + ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) := by
      field_simp
      ring
    have aux_sym_5555 : ρ⁻¹ * ((G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) ≤
        (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ :=
      mul_le_of_le_one_left hY (inv_le_one_of_one_le₀ h_step_36804)
    have aux_sym_3657 : (2 * (a + p) + a + 3) * (G ^ 2)⁻¹ ≤ (6 * T + 3) * (G ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) aux_sym_6035.le
    have aux_sym_9236 : (12 * T) * (G ^ 2)⁻¹ ≤ 1 / T := by
      rw [le_div_iff₀ aux_sym_4786]
      have : 12 * T * T ≤ G ^ 2 := by linarith [pow_two T, aux_sym_10464]
      calc 12 * T * (G ^ 2)⁻¹ * T = (12 * T * T) * (G ^ 2)⁻¹ := by ring
        _ ≤ G ^ 2 * (G ^ 2)⁻¹ := mul_le_mul_of_nonneg_right this aux_sym_6035.le
        _ = 1 := by rw [mul_comm]; exact h_step_2080
    have aux_sym_4183 : ρ⁻¹ * (ρ * (m * (1 / T) + (G ^ 2)⁻¹) + (G ^ 2)⁻¹ + (2 * (a + p) + a + 3) * (G ^ 2)⁻¹) + (G ^ 2)⁻¹ ≤
        (m + 1) / T := by
      rw [aux_sym_5336]
      have : m * (1 / T) + 1 / T = (m + 1) / T := by ring
      have h_step_50908 : (G ^ 2)⁻¹ ≤ T * (G ^ 2)⁻¹ := le_mul_of_one_le_left aux_sym_6035.le aux_sym_9572
      have aux_sym_8197 : (6 * T + 3) * (G ^ 2)⁻¹ = 6 * (T * (G ^ 2)⁻¹) + 3 * (G ^ 2)⁻¹ := by ring
      have h_step_33036 : (12 * T) * (G ^ 2)⁻¹ = 12 * (T * (G ^ 2)⁻¹) := by ring
      linarith
    refine aux_sym_4183.trans ?_
    have hx : (1 / 2 : ℝ) + 1 / 1000 ≤ 1 - (1 / 3 : ℝ) ^ 6 := by norm_num
    have h_step_17829 : T ^ ((1 / 2 : ℝ) + 1 / 1000) ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 hx
    rw [Real.rpow_add aux_sym_4786] at h_step_17829
    have hsq : (2 : ℝ) ≤ T ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt' (by norm_num)).2 (by linarith)
    have h_step_22576 : (1 : ℝ) ≤ T ^ (1 / 1000 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
    have h_step_49017 : 2 * T ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 2 : ℝ) * T ^ (1 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_right hsq (by linarith)
    have hm1 : m + 1 ≤ T ^ (1 - (1 / 3 : ℝ) ^ 6) := by linarith
    rw [show -((1 / 3 : ℝ) ^ 6) = (1 - (1 / 3 : ℝ) ^ 6) - 1 by ring, Real.rpow_sub aux_sym_4786, Real.rpow_one]
    exact div_le_div_of_nonneg_right hm1 aux_sym_4786.le

theorem log_nnreal_le_lem_19 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {h η β : ℝ} {r : ℕ}
    {k₀ : ℤ} {Θ z lo U h_step_38513 US zc δ δ₁ o e Λ : ℝ} {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {st : aux_sym_4585 Φ β r → ℕ → ℝ → ℝ≥0},
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc δ δ₁ o e Λ → Real.log Q ≤ sc.T →
    ∀ ζ : ∀ x : aux_sym_4585 Φ β r, ZmodDistLogStruct2 w sc Q (st x), (∀ x, aux_sym_7357.ZmodNnrealStruct (ζ x)) → ∀ i : Fin 3,
    AuxNs5581 (aux_sym_9018 (β := β) (some (auxDef_8627 i)) Q' (AuxStruct302.aux_decl_151 fun x => (ζ x).toAuxStruct302)) (sc.G ^ 2) (aux_sym_7357.aux_decl_302 sc 6) := by
  refine ⟨3000, ?_⟩
  intro w sc Φ _ _ h η β r k₀ Θ z lo U h_step_38513 US zc δ δ₁ o e Λ Q Q' _ _ st h_step_46287 h_step_51115 hQ ζ hζ i
  have env := h_step_51115.env
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set G := sc.G with h_step_15761
  set T := sc.T with h_step_53689
  have aux_sym_2979 : (10 : ℝ) ^ 6 ≤ T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) env.aux_sym_4140.1
  have h_step_23650 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ aux_sym_9572) env.aux_sym_10381
  have h_step_41943 : T ^ 3 ≤ G :=
    calc T ^ 3 ≤ T ^ 3000 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
      _ ≤ (h * T) ^ 3000 := pow_le_pow_left₀ aux_sym_4786.le (le_mul_of_one_le_left aux_sym_4786.le h_step_23650) _
      _ ≤ G := env.fld_2759
  have aux_sym_4939 : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ aux_sym_9572) h_step_41943
  have h_step_41509 : (0 : ℝ) < G := by linarith
  have h_step_26694 : (10 : ℝ) ^ 18 ≤ G := by
    have aux_sym_10106 : ((10 : ℝ) ^ 6) ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) aux_sym_2979 3
    norm_num at aux_sym_10106 ⊢
    linarith
  have h_step_36391 : G ^ 3000 ≤ sc.ω.Λ := env.fld_2092
  have h_step_25893 : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ T ^ (1 / 1000 : ℝ) := env.aux_sym_2731
  have hm0 : (0 : ℝ) ≤ Fintype.card (aux_sym_4585 Φ β r) := Nat.cast_nonneg _
  have h_step_51316 : T ^ (1 / 1000 : ℝ) ≤ T := by
    calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = T := Real.rpow_one _
  have h_step_45916 := h_step_46287.fld_2271
  have h_step_3022 := h_step_46287.fld_1526
  have h_step_42797 : (20 : ℝ) ≤ Θ := by
    have : (20 : ℝ) ≤ 1 / β := by rw [le_div_iff₀ h_step_45916]; linarith
    linarith [h_step_51115.fld_472]
  have aux_sym_7601 : Θ ≤ T := by
    have h1 : Θ ≤ Θ ^ 3000 := le_self_pow₀ (by linarith) (by norm_num)
    linarith [env.fld_1300]
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h_step_46287.fld_2639
  have h_step_27763 : 2 * (r : ℝ) ≤ aux_sym_637 β r := by
    have h1 : 60 * (r : ℝ) / β ≤ (aux_sym_637 β r : ℝ) := by unfold aux_sym_637; exact Nat.le_ceil _
    have h2 : 60 * (r : ℝ) ≤ 60 * (r : ℝ) / β := by
      rw [le_div_iff₀ h_step_45916]; nlinarith
    linarith
  have h_step_30705 : (aux_sym_637 β r : ℝ) ≤ T := le_trans h_step_51115.fld_2346 aux_sym_7601
  have h_step_43467 : ((aux_sym_3513 β r : ℝ≥0) : ℝ) = (aux_sym_637 β r : ℝ) + 2 * r := by simp [aux_sym_3513]
  have hpc : (((2 * r : ℝ≥0)) : ℝ) = 2 * r := by push_cast; ring
  have key := log_le_lem_83 (T := T) (G := G) (m := (Fintype.card (aux_sym_4585 Φ β r) : ℝ))
    (ρ := ((aux_sym_3513 β r : ℝ≥0) : ℝ)) (a := (aux_sym_637 β r : ℝ)) (p := (((2 * r : ℝ≥0)) : ℝ)) aux_sym_2979 h_step_41943 hm0 h_step_25893
    (by rw [h_step_43467]; linarith) (by rw [h_step_43467]; linarith) (Nat.cast_nonneg _) (by rw [hpc]; positivity)
    (by rw [hpc]; linarith)
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150, aux_sym_9378, aux_sym_7587, aux_sym_1301, aux_sym_1847⟩ := key
  have aux_sym_7803 : G ≤ G ^ 2 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_37597 : G ≤ G ^ 16 := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_2514 : (0 : ℝ) < G ^ 2 := by positivity
  have h_step_10213 : AuxStruct74 (G ^ 16) (G ^ 2) (G ^ 2)⁻¹ :=
    { fld_1307 := by linarith
      fld_2679 := by  linarith only [h_step_26694, aux_sym_7803]
      fld_526 := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
      fld_780 := le_of_eq (by rw [← pow_mul])
      fld_1423 := by rw [one_div]
      fld_2776 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_4939)
      aux_sym_7314 := ⟨sc.ω, by
        rw [← pow_mul]
        exact (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_36391⟩ }
  have hcell : ∀ x, AuxNs243 (ζ x).toAuxStruct302 G G (1 / T) := fun x X hX => (hζ x).approx X hX
  have hpi := log_card_lem_14 (S := G ^ 16) (δ := (G ^ 2)⁻¹) (by linarith)
    (by rw [one_div]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_4939 (by norm_num)))
    h_step_10213.fld_2776 sc.ω (by rw [← pow_mul]; exact (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_36391)
    (by linarith [le_trans (le_self_pow₀ aux_sym_9572 (by norm_num : (3 : ℕ) ≠ 0)) h_step_41943]) h_step_37597 h_step_37597 hcell
  have hH : Real.log (∏ _α : aux_sym_4585 Φ β r, (Q : ℝ)) ≤ T ^ 2 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    have : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) * Real.log Q ≤ T * T :=
      mul_le_mul (h_step_25893.trans h_step_51316) hQ (Real.log_natCast_nonneg Q) aux_sym_4786.le
    nlinarith
  have h2 := aux_lem_31831 h_step_10213 (aux_sym_3513 β r : ℝ≥0) aux_sym_5336 aux_sym_5555 aux_sym_3657 hpi
  have h3 := aux_sym_86.log_lem_4 (q' := fun _ : aux_sym_4585 Φ β r => Q') h_step_10213 (some (auxDef_8627 i)) (2 * r : ℝ≥0) aux_sym_9236
    (σ := T) aux_sym_9572 aux_sym_4183 hH (aux_sym_7150.trans (by linarith)) aux_sym_9378 h2
  have h4 := aux_lem_31831 h_step_10213 ((aux_sym_3513 β r : ℝ≥0)⁻¹) (by rw [NNReal.coe_inv]; exact aux_sym_7587) (aux_sym_7150.trans (by linarith)) aux_sym_9378 h3
  unfold aux_sym_9018
  refine aux_sym_10207.aux_sym_5838.aux_lem_11380 (aux_lem_32701 h4 (by rw [NNReal.coe_inv]; exact aux_sym_1301) le_rfl ?_)
  rw [NNReal.coe_inv]
  exact aux_sym_1847

end aux_sym_10207.AuxNs2329
