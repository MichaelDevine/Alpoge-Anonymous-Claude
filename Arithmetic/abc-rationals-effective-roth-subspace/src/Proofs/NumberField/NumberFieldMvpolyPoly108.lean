import Proofs.WittVector.WittNumberFieldMvpoly48
import Proofs.WittVector.WittNumberFieldMvpoly49
import Proofs.NumberField.NumberFieldPlaceMvpoly125
import Proofs.NumberField.NumberFieldPlaceMvpoly119

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D aux_sym_4249.AuxNs4096.aux_sym_9450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

def auxDef_7748 (cm aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  cm a N d + aux_sym_8218 a N d * (cm a N d + 1)

private theorem log_le_of_number_field_lem_19 {F : Type} [Field F] [NumberField F]
    (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F) :
    1 + Real.log |(discr F : ℝ)| ≤ numberFieldDef_65 G α β lam := by
  unfold numberFieldDef_65
  linarith [aux_le_lem_2261 G, aux_sym_6339 α, aux_sym_6339 β, le_of_mvpoly_lem_153 lam]

theorem number_field_mvpoly_ne_zero_lem_2 :
    ∀ (a N d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ (G : (AuxStruct153 F)[X]) (α β : F) (lam : AuxStruct153 F), AuxStruct29 a N G α β lam →
    ∀ s t : F, G.eval₂ (MvPolynomial.eval ![1, t]) s = 0 →
      1 ≤ d ∧ 1 ≤ numberFieldDef_65 G α β lam ∧ 1 + Real.log |(discr F : ℝ)| ≤ numberFieldDef_65 G α β lam ∧
      (aux_sym_4157.ht t ≤ (auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872) a N d *
        numberFieldDef_65 G α β lam ∨
       ∃ (aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]) (α₁ β₁ : 𝓞 F) (h_step_20242 : MvPolynomial (Fin 2) (𝓞 F))
         (m0 : 𝓞 F)
         (z : Fin 5 → 𝓞 F),
        MvpolyPolyCoeffStruct2 a N aux_sym_5294 ∧
        AuxStruct29 a N (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (α₁ : F) (β₁ : F) (h_step_20242.map (algebraMap (𝓞 F) F)) ∧
        (∀ i m, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff m : 𝓞 F) : F))) ≤ (auxDef_7748
          (auxDef_14258 auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam) ∧
        Real.log (max 1 (house ((α₁ : 𝓞 F) : F))) ≤ (auxDef_7748 (auxDef_14258
          auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam ∧
        Real.log (max 1 (house ((β₁ : 𝓞 F) : F))) ≤ (auxDef_7748 (auxDef_14258
          auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam ∧
        (∀ m, Real.log (max 1 (house ((h_step_20242.coeff m : 𝓞 F) : F))) ≤ (auxDef_7748 (auxDef_14258
          auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam) ∧
        Real.log (max 1 (house ((m0 : 𝓞 F) : F))) ≤ (auxDef_7748 (auxDef_14258
          auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam ∧
        (∀ i, (mvpolyDef_220 aux_sym_5294 m0 i).totalDegree ≤ auxDef_3609 a N d ∧
          (∀ m, Real.log (max 1 (house (((mvpolyDef_220 aux_sym_5294 m0 i).coeff m : 𝓞 F) : F))) ≤
            (auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872) a N d *
              numberFieldDef_65 G α β lam) ∧
          MvPolynomial.eval z (mvpolyDef_220 aux_sym_5294 m0 i) = 0) ∧
        (∀ l, Real.log (max 1 (house ((z l : 𝓞 F) : F))) ≤ auxDef_4596 a l * (aux_sym_4157.ht t +
          (auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872) a N d * numberFieldDef_65
            G α β lam)) ∧
        (d : ℝ) * (aux_sym_4157.ht t - (auxDef_7748 (auxDef_14258 auxDef_8448)
          auxDef_4872) a N d * numberFieldDef_65 G α β lam) ≤ aux_sym_17 (Algebra.norm ℤ (z 0)) ∧
        aux_sym_17 (Algebra.norm ℤ (z 0)) ≤ (d : ℝ) * (aux_sym_4157.ht t + (auxDef_7748 (auxDef_14258
          auxDef_8448) auxDef_4872) a N d * numberFieldDef_65 G α β lam) ∧
        m0 ≠ 0 ∧ z 0 ≠ 0 ∧
        MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0 ∧
        MvPolynomial.eval ![((z 0 : 𝓞 F) : F), ((z 2 : 𝓞 F) : F)] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative
          (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0) := by
  intro a N d F _ _ hd G α β lam hD s t hst
  have hX := log_le_of_number_field_lem_19 G α β lam
  have hL := log_le_lem_384 F
  refine ⟨hd ▸ Module.finrank_pos, by linarith, hX, ?_⟩
  have aux_sym_7610 : (0 : ℝ) ≤ auxDef_14258 auxDef_8448 a N d := Nat.cast_nonneg _
  have h_step_9736 : (0 : ℝ) ≤ auxDef_4872 a N d := Nat.cast_nonneg _
  have hc : (auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872 a N d : ℝ) =
      auxDef_14258 auxDef_8448 a N d +
        auxDef_4872 a N d * (auxDef_14258 auxDef_8448 a N d + 1) := by
    push_cast [auxDef_7748]
    ring
  rw [hc]
  rcases aux_sym_7973 a N d F hd G α β lam hD s t hst with h_step_41736 |
    ⟨aux_sym_5294, α₁, β₁, h_step_20242, s', t', h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_3145, h1t, aux_sym_5102, hlo, aux_sym_10764, hw⟩
  · left
    have h1 : (0 : ℝ) ≤ auxDef_14258 auxDef_8448 a N d + 1 := by linarith
    nlinarith [mul_nonneg (mul_nonneg h_step_9736 h1) (by linarith : (0 : ℝ) ≤ numberFieldDef_65 G α β lam)]
  right
  obtain ⟨m0, z, h_step_40165, hm0, hz, h_step_50089, h_step_46294, h_step_16760, h_step_18726, hxz⟩ :=
    number_field_place_ne_zero_lem_3 a N d F hd aux_sym_5294 s' t' _ (mul_nonneg aux_sym_7610 (by linarith)) hD.a1 hD.N2
      h_step_41516 aux_sym_4071 aux_sym_3145 h1t aux_sym_5102 hw
  generalize numberFieldDef_65 G α β lam = X at *
  generalize (auxDef_14258 auxDef_8448 a N d : ℝ) = cm at *
  generalize (auxDef_4872 a N d : ℝ) = aux_sym_8218 at *
  have h_step_54353 : 0 ≤ X := by linarith
  have h_step_50450 : cm * X ≤ (cm + aux_sym_8218 * (cm + 1)) * X := by
    nlinarith [mul_nonneg (mul_nonneg h_step_9736 (by linarith : 0 ≤ cm + 1)) h_step_54353]
  have h_step_26473 : aux_sym_8218 * (1 + cm * X + Real.log |(discr F : ℝ)|) ≤ (cm + aux_sym_8218 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_step_9736 (sub_nonneg.2 hX), mul_nonneg aux_sym_7610 h_step_54353]
  have hqm : aux_sym_8218 * (1 + cm * X + Real.log |(discr F : ℝ)|) + cm * X ≤ (cm + aux_sym_8218 * (cm + 1)) * X := by
    nlinarith [mul_nonneg h_step_9736 (sub_nonneg.2 hX)]
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  refine ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, fun i m => (aux_sym_4071 i m).trans h_step_50450, h_step_45747.trans h_step_50450,
    h_step_38914.trans h_step_50450, fun m => (aux_sym_446 m).trans h_step_50450, hm0.trans h_step_26473,
    fun i => ⟨(h_step_40165 i).1, fun m => ((h_step_40165 i).2.1 m).trans h_step_26473, (h_step_40165 i).2.2⟩, fun l => ?_, ?_, ?_,
    h_step_16760, h_step_18726, aux_sym_3145, hxz⟩
  · have hwt : 0 ≤ auxDef_4596 a l := by fin_cases l <;> simp [auxDef_4596]
    exact (hz l).trans (mul_le_mul_of_nonneg_left (by linarith) hwt)
  · exact (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653).trans h_step_50089
  · exact h_step_46294.trans (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653)

def auxDef_4765 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  (c1 a N d + 1) * (aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * (4 * auxDef_9966 a N + 4)

theorem aux_le_lem_8764 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) (a N d J₀ Q : ℕ) :
    J₀ + 1 ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    Q ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    c1 a N d * Q ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    c1 a N d + 1 ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    (aux_sym_10146 a N d + aux_sym_4544 a N d) * (c1 a N d + 1) ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) ∧
    2 * (2 * auxDef_9966 a N + 1) * c1 a N d ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) := by
  unfold auxDef_4765
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc J₀ + 1 ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc Q ≤ 1 * 1 * 1 * (J₀ + Q + 1) := by omega
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d * Q ≤ (c1 a N d + 1) * 1 * 1 * (J₀ + Q + 1) := by
          rw [mul_one, mul_one]
          exact Nat.mul_le_mul (by omega) (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc c1 a N d + 1 = (c1 a N d + 1) * 1 * 1 * 1 := by ring
      _ ≤ _ := by gcongr <;> omega
  · calc (aux_sym_10146 a N d + aux_sym_4544 a N d) * (c1 a N d + 1)
        ≤ (c1 a N d + 1) * (aux_sym_10146 a N d + aux_sym_4544 a N d + 1) * 1 * 1 := by
          rw [mul_one, mul_one, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by gcongr <;> omega
  · calc 2 * (2 * auxDef_9966 a N + 1) * c1 a N d ≤
          (c1 a N d + 1) * 1 * (4 * auxDef_9966 a N + 4) * 1 := by
          nlinarith
      _ ≤ _ := by gcongr <;> omega

private theorem aux_le_lem_2414 {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) (hd : 1 ≤ d) :
    2 * (10 * max a d) ≤ d * auxDef_3609 a N d ∧
      1 + 4 * d * (a * N ^ 2 + 1) ≤ 10 * max a d * auxDef_3609 a N d := by
  unfold auxDef_3609 auxDef_6314
  have hu : a * N ^ 2 ≤ a ^ 2 * N ^ 4 :=
    Nat.mul_le_mul (Nat.le_self_pow two_ne_zero a) (Nat.pow_le_pow_right (by omega) (by norm_num))
  have hau : a ≤ a * N ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
  have hmax : max a d ≤ a + d := max_le (by omega) (by omega)
  have h_step_21920 : 1 ≤ max a d := le_trans ha (le_max_left a d)
  have hda : d ≤ a * d := Nat.le_mul_of_pos_left d ha
  constructor
  · calc 2 * (10 * max a d) ≤ 2 * (d + 1) * (100 * a + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (auxDef_9966 a N + 100 * a ^ 2 * N ^         4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ d * (2 * (d + 1) * (auxDef_9966 a N + 100 * a ^ 2 *        N ^ 4 + 5)) :=
        Nat.le_mul_of_pos_left _ hd
  · calc 1 + 4 * d * (a * N ^ 2 + 1) ≤ 2 * (d + 1) * (100 * (a * N ^ 2) + 5) := by nlinarith
      _ ≤ 2 * (d + 1) * (auxDef_9966 a N + 100 * a ^ 2 * N ^ 4 + 5) :=
        Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ 10 * max a d * (2 * (d + 1) * (auxDef_9966 a N + 100 * a ^ 2 * N ^ 4 +        5)) :=
          Nat.le_mul_of_pos_left _ (by omega)

theorem aux_le_lem_3081 (c1 aux_sym_10146 aux_sym_4544 : ℕ → ℕ → ℕ → ℕ) :
    ∀ (a N d J₀ Q : ℕ), 1 ≤ a → 2 ≤ N → 1 ≤ d → ∀ (X h lx lE : ℝ), 1 ≤ X →
      ((auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) : ℕ) : ℝ) * X < h →
      (d : ℝ) * (h - c1 a N d * X) ≤ lx → lx ≤ (d : ℝ) * (h + c1 a N d * X) →
      lE ≤ (aux_sym_10146 a N d : ℝ) * (1 + c1 a N d * X) + aux_sym_4544 a N d * (1 + c1 a N d * X) +
        2 * d * (a * N ^ 2 + 1) * (h + c1 a N d * X) →
      0 < (10 * max a d : ℕ) * h ∧ (J₀ : ℝ) ≤ (10 * max a d : ℕ) * h ∧ (Q : ℝ) * X ≤ (10 * max a d :
        ℕ) * h ∧
      (Q : ℝ) * (c1 a N d * X) ≤ (10 * max a d : ℕ) * h ∧
      0 ≤ (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * ((10 * max a d : ℕ) * h) = h + c1 a N d * X ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) ≤ 1 / 5 ∧
      (h + c1 a N d * X) / ((10 * max a d : ℕ) * h) * a ≤ 1 / 5 ∧
      lx ≤ (10 * max a d : ℕ) * h / 5 ∧
      (d * auxDef_9966 a N * ((h + c1 a N d * X) / ((10 * max a d : ℕ) * h)) : ℝ) +
          1 / auxDef_3609 a N d ≤
        (auxDef_9966 a N + 1 : ℕ) * (lx / ((10 * max a d : ℕ) * h)) ∧
      lE ≤ auxDef_3609 a N d * ((10 * max a d : ℕ) * h) := by
  intro a N d J₀ Q ha hN hd X h lx lE hX h_step_34892 hlo aux_sym_10764 h_step_3645
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183, aux_sym_7150⟩ := aux_le_lem_8764 c1 aux_sym_10146 aux_sym_4544 a N d J₀ Q
  obtain ⟨s1, s2⟩ := aux_le_lem_2414 ha hN hd
  have h_step_54353 : (0 : ℝ) ≤ X := by linarith
  have below : ∀ u : ℕ, u ≤ auxDef_4765 c1 aux_sym_10146 aux_sym_4544 a N d * (J₀ + Q + 1) → (u : ℝ) * X < h :=
    fun u hu => lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) h_step_54353) h_step_34892
  have e1 := below _ aux_sym_5336
  have e2 := below _ aux_sym_5555
  have aux_sym_7858 := below _ aux_sym_3657
  have aux_sym_755 := below _ aux_sym_9236
  have aux_sym_6595 := below _ aux_sym_4183
  have aux_sym_8197 := below _ aux_sym_7150
  push_cast at e1 e2 aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
  have r1 : (2 : ℝ) * ((10 * max a d : ℕ) : ℝ) ≤ d * auxDef_3609 a N d := by
    exact_mod_cast s1
  have r2 : (1 : ℝ) + 4 * d * (a * N ^ 2 + 1) ≤
      ((10 * max a d : ℕ) : ℝ) * auxDef_3609 a N d := by
    exact_mod_cast s2
  have h_step_48268 : (10 : ℝ) * a ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_left a d
    exact_mod_cast (by omega : 10 * a ≤ 10 * max a d)
  have h_step_26084 : (10 : ℝ) * d ≤ ((10 * max a d : ℕ) : ℝ) := by
    have := le_max_right a d
    exact_mod_cast (by omega : 10 * d ≤ 10 * max a d)
  have aux_sym_5026 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have aux_sym_3555 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have aux_sym_6142 : (0 : ℝ) < auxDef_3609 a N d := by
    have : 0 < auxDef_3609 a N d := by
      unfold auxDef_3609 auxDef_6314; positivity
    exact_mod_cast this
  rw [Nat.cast_add_one]
  set m : ℝ := ((10 * max a d : ℕ) : ℝ)
  set c : ℝ := (c1 a N d : ℝ)
  set k : ℝ := (auxDef_3609 a N d : ℝ)
  set n : ℝ := (auxDef_9966 a N : ℝ)
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have aux_sym_1930 : 0 ≤ n := Nat.cast_nonneg _
  have h_step_1168 : 0 ≤ c * X := mul_nonneg hc0 h_step_54353
  have aux_sym_8602 : 0 < h := by linarith
  have aux_sym_5952 : 0 < m * h := mul_pos (by linarith) aux_sym_8602
  have h_step_20972 : 10 * h ≤ m * h := mul_le_mul_of_nonneg_right (by linarith) aux_sym_8602.le
  have h2h : h + c * X ≤ 2 * h := by linarith
  refine ⟨aux_sym_5952, ?_, by linarith, by linarith, div_nonneg (by linarith) aux_sym_5952.le,
    div_mul_cancel₀ _ aux_sym_5952.ne', ?_, ?_, ?_, ?_, ?_⟩
  · linarith [mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg J₀ : (0 : ℝ) ≤ J₀)]
  · rw [div_le_iff₀ aux_sym_5952]
    linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ aux_sym_5952]
    linarith [mul_le_mul_of_nonneg_right h2h (by linarith : (0 : ℝ) ≤ a),
      mul_le_mul_of_nonneg_right h_step_48268 aux_sym_8602.le]
  · linarith [mul_le_mul_of_nonneg_left h2h (by linarith : (0 : ℝ) ≤ d),
      mul_le_mul_of_nonneg_right h_step_26084 aux_sym_8602.le]
  · have g1 : (n + 1) * (d * (h - c * X)) ≤ (n + 1) * lx :=
      mul_le_mul_of_nonneg_left hlo (by linarith)
    have g2 : (d : ℝ) * (2 * (2 * n + 1) * c * X) ≤ d * h :=
      mul_le_mul_of_nonneg_left aux_sym_8197.le (by linarith)
    have key : d * h / 2 ≤ (n + 1) * lx - d * n * (h + c * X) := by linarith
    have aux_sym_4295 : 1 / k ≤ ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
      rw [div_le_div_iff₀ aux_sym_6142 aux_sym_5952]
      linarith [mul_le_mul_of_nonneg_right key aux_sym_6142.le, mul_le_mul_of_nonneg_right r1 aux_sym_8602.le]
    calc (d : ℝ) * n * ((h + c * X) / (m * h)) + 1 / k
        ≤ d * n * ((h + c * X) / (m * h)) + ((n + 1) * lx - d * n * (h + c * X)) / (m * h) := by
          linarith
      _ = (n + 1) * (lx / (m * h)) := by ring
  · have f1 : ((aux_sym_10146 a N d : ℝ) + aux_sym_4544 a N d) * (1 + c * X) ≤
        ((aux_sym_10146 a N d : ℝ) + aux_sym_4544 a N d) * ((c + 1) * X) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have f2 : (2 * d * (a * N ^ 2 + 1) : ℝ) * (h + c * X) ≤
        (2 * d * (a * N ^ 2 + 1) : ℝ) * (2 * h) :=
      mul_le_mul_of_nonneg_left h2h (by positivity)
    linarith [mul_le_mul_of_nonneg_right r2 aux_sym_8602.le]

def auxDef_8212 (aux_sym_8218 : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ :=
  auxDef_4765 (auxDef_7748 (auxDef_14258 auxDef_8448) aux_sym_8218)
    (auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623) (auxDef_10293 auxDef_8448)

theorem aux_lem_26089 : wittNumberFieldMvpolyDef_4 (auxDef_8212 auxDef_4872) := by
  intro a N d J₀ Q F _ _ hd G α β lam hD s t hst h_step_34892
  obtain ⟨aux_sym_1538, hX1, hXD, aux_sym_4595⟩ := number_field_mvpoly_ne_zero_lem_2 a N d F hd G α β lam hD s t hst
  have hc1 := (aux_le_lem_8764 (auxDef_7748 (auxDef_14258 auxDef_8448)
    auxDef_4872) (auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623)
    (auxDef_10293 auxDef_8448) a N d J₀ Q).2.2.2.1
  have hcR : (auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872 a N d : ℝ) *
      numberFieldDef_65 G α β lam < aux_sym_4157.ht t :=
    (mul_lt_mul_of_pos_right (Nat.cast_lt.2 hc1) (by linarith)).trans h_step_34892
  rcases aux_sym_4595 with h_step_41736 | ⟨aux_sym_5294, α₁, β₁, h_step_20242, m0, z, h_step_41516, h_step_9309, aux_sym_4071, h_step_45747, h_step_38914, aux_sym_446, aux_sym_7610, h_step_40165, hz,
    hlo, aux_sym_10764, hm0, h_step_18726, aux_sym_3145, hxz⟩
  · linarith
  obtain ⟨E₃, aux_sym_3652, h_step_21444, h_step_29144⟩ := witt_number_field_ne_zero_lem a N d F hd aux_sym_5294 α₁ β₁ h_step_20242 _
    (by positivity) h_step_41516 h_step_9309 aux_sym_3145 aux_sym_4071 h_step_45747 h_step_38914 aux_sym_446
  set c1 := auxDef_7748 (auxDef_14258 auxDef_8448) auxDef_4872
  have hΛ : 0 ≤ (c1 a N d : ℝ) * numberFieldDef_65 G α β lam := by positivity
  have h_step_19906 : Real.log (max 1 (house ((z 0 : 𝓞 F) : F))) ≤
      aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam := by simpa [auxDef_4596] using hz 0
  have h_step_21560 : Real.log (max 1 (house ((z 2 : 𝓞 F) : F))) ≤
      aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam := by simpa [auxDef_4596] using hz 2
  obtain ⟨E, h_step_4308, h_step_11519, h_step_3645, h_step_36968⟩ := witt_number_field_ne_zero_lem_4 a N d F hd aux_sym_5294 m0 z E₃ _ _ hΛ
    (by linarith) aux_sym_3652 h_step_41516 aux_sym_4071 aux_sym_7610 h_step_19906 h_step_21560 hm0 h_step_18726 aux_sym_3145 hxz fun q => (h_step_40165 q).2.2
  obtain ⟨h_step_15765, h_step_35628, h_step_12133, aux_sym_9943, h_step_31128, h_step_47702, h_step_14453, h_step_1968, h_step_13788, h_step_33369, h_step_18418⟩ :=
    aux_le_lem_3081 c1 (auxDef_9253 (auxDef_10309 auxDef_8448) auxDef_6623)
      (auxDef_10293 auxDef_8448) a N d J₀ Q hD.a1 hD.N2 aux_sym_1538 _ _ _ (aux_sym_17 E) hX1 h_step_34892 hlo aux_sym_10764
      (by linarith)
  generalize ((10 * max a d : ℕ) : ℝ) * aux_sym_4157.ht t = J at *
  generalize (aux_sym_4157.ht t + c1 a N d * numberFieldDef_65 G α β lam) / J = τ at *
  refine ⟨J, aux_sym_5294, m0, z, τ, E, h_step_35628, (mul_le_mul_of_nonneg_left hXD (Nat.cast_nonneg Q)).trans h_step_12133,
    h_step_31128, fun l => ⟨?_, ?_⟩, fun i => ⟨(h_step_40165 i).1, fun m => ?_, (h_step_40165 i).2.2⟩, h_step_13788, h_step_33369, h_step_4308, h_step_18418,
    fun p _ σ h_step_43532 hkp => ?_⟩
  · exact (hz l).trans_eq (by linear_combination (-(auxDef_4596 a l)) * h_step_47702)
  · fin_cases l <;> simp [auxDef_4596] <;> linarith
  · exact (mul_le_mul_of_nonneg_left ((h_step_40165 i).2.1 m) (Nat.cast_nonneg Q)).trans aux_sym_9943
  · obtain ⟨h_step_22821, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩ := h_step_36968 p σ h_step_43532
    exact ⟨_, _, _, h_step_22821, h_step_29144 p σ (fun h => h_step_43532 (h.trans h_step_11519)) hkp, h_step_44633, h_step_14128, hx', hm', h_step_49645⟩

end aux_sym_4781.AuxNs6255
