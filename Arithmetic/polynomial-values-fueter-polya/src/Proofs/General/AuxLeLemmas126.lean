module
public import Proofs.Finset.FinsetLe8
public import Proofs.General.AuxLeLemmas127

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
namespace AuxNs2855

theorem aux_le_lem_5886 {x y : ℤ} (h : x ≠ y) : (1 : ℝ) ≤ |(x : ℝ) - y| := by
  have h' : (1 : ℤ) ≤ |x - y| := Int.one_le_abs (sub_ne_zero.mpr h)
  have h'' : (1 : ℝ) ≤ ((|x - y| : ℤ) : ℝ) := by exact_mod_cast h'
  simpa using h''

theorem aux_le_lem_10456 {q₀ q₁ q₂ a b X : ℝ} (ha : 1 ≤ |a|) (hb : 1 ≤ |b|) (hab : 1 ≤ |a - b|)
    (h₀ : |q₀| ≤ X) (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X)
    (h₂ : |q₀ + q₁ * b + q₂ * b ^ 2| ≤ |b| * X) : |q₂| ≤ 3 * X := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at ha
  have aux_sym_989 : b ≠ 0 := by rintro rfl; norm_num at hb
  have h_step_6154 : a - b ≠ 0 := by intro h; rw [h] at hab; norm_num at hab
  have h_step_40803 : b - a ≠ 0 := by intro h; apply h_step_6154; linarith
  have aux_sym_8526 : q₂ = q₀ / (a * b) + (q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b)) +
      (q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a)) := by
    field_simp
    ring
  have t₀ : |q₀ / (a * b)| ≤ X := by
    rw [abs_div, abs_mul]
    exact (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le ha hb)).trans h₀
  have t₁ : |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| ≤ X := by
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hab (mul_nonneg hX (abs_nonneg a))
    linarith
  have t₂ : |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| ≤ X := by
    have hba : 1 ≤ |b - a| := by rwa [abs_sub_comm]
    rw [abs_div, abs_mul, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hba (mul_nonneg hX (abs_nonneg b))
    linarith
  rw [aux_sym_8526]
  calc _ ≤ |q₀ / (a * b)| + |(q₀ + q₁ * a + q₂ * a ^ 2) / (a * (a - b))| +
        |(q₀ + q₁ * b + q₂ * b ^ 2) / (b * (b - a))| := abs_add_three _ _ _
    _ ≤ 3 * X := by linarith

theorem aux_le_lem_1083 {q₀ q₁ q₂ a X : ℝ} (ha : 1 ≤ |a|) (h₀ : |q₀| ≤ X)
    (h₁ : |q₀ + q₁ * a + q₂ * a ^ 2| ≤ |a| * X) : |q₁| ≤ 2 * X + |q₂| * |a| := by
  have hX : 0 ≤ X := (abs_nonneg _).trans h₀
  have aux_sym_8526 : q₁ * a = (q₀ + q₁ * a + q₂ * a ^ 2) - q₀ - q₂ * a ^ 2 := by ring
  have h : |q₁| * |a| ≤ |a| * X + X + |q₂| * |a| ^ 2 := by
    rw [← abs_mul, aux_sym_8526]
    calc _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2 - q₀| + |q₂ * a ^ 2| := abs_sub _ _
      _ ≤ |q₀ + q₁ * a + q₂ * a ^ 2| + |q₀| + |q₂ * a ^ 2| := by gcongr; exact abs_sub _ _
      _ ≤ _ := by rw [abs_mul, abs_pow]; linarith
  have ha0 : 0 < |a| := by linarith
  have h_step_5195 : X ≤ |a| * X := le_mul_of_one_le_left hX ha
  have h' : |q₁| * |a| ≤ (2 * X + |q₂| * |a|) * |a| := by nlinarith
  exact le_of_mul_le_mul_right h' ha0

theorem aux_le_lem_3794 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {r e : ℝ} (he : 0 < e) (K₂ : ℝ)
    (hK₂ : 1 ≤ K₂) : ∃ aux_sym_2985 : ℝ, 0 ≤ aux_sym_2985 ∧ ∀ s u₀ v₀ a b : ℝ, 1 ≤ s → AuxNs6425 e s u₀ v₀ →
      |sumDef_162 (auxDef_7760 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_162 (auxDef_7760 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 → 1 ≤ |a| → |a| ≤ s ^ 12 →
      |b| ≤ K₂ * |a| * s ^ 6 →
      |auxDef_8631 (auxDef_7760 r + γ) 1 0 u₀ v₀ * a + auxDef_8631 (auxDef_7760 r + γ) 0 1 u₀ v₀ * b| ≤
        aux_sym_2985 * a ^ 2 * s ^ 30 := by
  have hW : aux_sym_5568 (auxDef_7760 r + γ) 54 := (aux_lem_25810 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  set C : ℝ := 20 * auxDef_8181 (auxDef_7760 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 with hC
  have aux_sym_9176 : 0 ≤ C := by have := aux_le_lem_4876 (auxDef_7760 r + γ); positivity
  refine ⟨C + 2, by linarith, ?_⟩
  intro s u₀ v₀ a b hs aux_sym_903 h0 h1 aux_sym_4153 ha hb
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at aux_sym_4153
  have h_step_39571 : 0 < |a| := by linarith
  obtain ⟨hu, aux_sym_6589⟩ := aux_sym_903.aux_lem_262 he hs
  have hm : |b / a| ≤ K₂ * s ^ 6 := by
    rw [abs_div, div_le_iff₀ h_step_39571]
    linarith
  have key := aux_le_lem_7331 hW (N := 2) (by norm_num) hK hK₂ hs hu aux_sym_6589 hm ha
  rw [aux_lem_18934, div_mul_cancel₀ b ha0] at key
  norm_num at key
  have aux_sym_8385 :
      (auxDef_8631 (auxDef_7760 r + γ) 1 0 u₀ v₀
          + auxDef_8631 (auxDef_7760 r + γ) 0 1 u₀ v₀ * (b / a)) * a
        = auxDef_8631 (auxDef_7760 r + γ) 1 0 u₀ v₀ * a
          + auxDef_8631 (auxDef_7760 r + γ) 0 1 u₀ v₀ * b := by
    field_simp
  rw [aux_sym_8385] at key
  have hCe : 20 * auxDef_8181 (auxDef_7760 r + γ) * (1 + e⁻¹) ^ 7 * K₂ ^ 3 = C := by rw [hC, one_div]
  rw [hCe] at key
  have aux_sym_2090 : 1 ≤ a ^ 2 := by nlinarith [sq_abs a]
  have h_step_47155 : s ^ 27 ≤ a ^ 2 * s ^ 30 := by
    calc s ^ 27 ≤ s ^ 30 := pow_le_pow_right₀ hs (by norm_num)
      _ ≤ a ^ 2 * s ^ 30 := le_mul_of_one_le_left (by positivity) aux_sym_2090
  rw [abs_le] at key h0 h1 ⊢
  constructor <;> nlinarith [key.1, key.2, h0.1, h0.2, h1.1, h1.2]

theorem aux_le_lem_3679 {a a' b b' h_step_12414 h_step_50102 aux_sym_2985 c s r e : ℝ} (hs : 0 < s) (h_step_53928 : 0 ≤ aux_sym_2985)
    (aux_sym_8919 : 0 < r * e ^ 2) (h₁ : |h_step_12414 * a + h_step_50102 * b| ≤ aux_sym_2985 * a ^ 2 * s ^ 30)
    (h₂ : |h_step_12414 * a' + h_step_50102 * b'| ≤ aux_sym_2985 * a' ^ 2 * s ^ 30) (hT : r * e ^ 2 * s ^ 36 ≤ |h_step_50102|)
    (ha : |a| ≤ c * s ^ 2) (ha' : |a'| ≤ c * s ^ 2) (hc : 2 * aux_sym_2985 * c ^ 3 ≤ r * e ^ 2 / 2) :
    |a * b' - a' * b| ≤ 1 / 2 := by
  have aux_sym_6395 : (a * b' - a' * b) * h_step_50102 =
      a * (h_step_12414 * a' + h_step_50102 * b') - a' * (h_step_12414 * a + h_step_50102 * b) := by ring
  have h_step_35424 : 0 ≤ c * s ^ 2 := (abs_nonneg a).trans ha
  have e₁ : a' ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a']; gcongr
  have e₂ : a ^ 2 ≤ (c * s ^ 2) ^ 2 := by rw [← sq_abs a]; gcongr
  have h_step_819 : |a| * a' ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a| * a' ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have h_step_53805 : |a'| * a ^ 2 ≤ c ^ 3 * s ^ 6 := by
    calc |a'| * a ^ 2 ≤ (c * s ^ 2) * (c * s ^ 2) ^ 2 := by gcongr
      _ = c ^ 3 * s ^ 6 := by ring
  have k₁ : |a * b' - a' * b| * |h_step_50102| ≤ 2 * aux_sym_2985 * c ^ 3 * s ^ 36 := by
    rw [← abs_mul, aux_sym_6395]
    calc _ ≤ |a * (h_step_12414 * a' + h_step_50102 * b')| + |a' * (h_step_12414 * a + h_step_50102 * b)| := abs_sub _ _
      _ ≤ |a| * (aux_sym_2985 * a' ^ 2 * s ^ 30) + |a'| * (aux_sym_2985 * a ^ 2 * s ^ 30) := by
          rw [abs_mul, abs_mul]; gcongr
      _ = aux_sym_2985 * s ^ 30 * (|a| * a' ^ 2 + |a'| * a ^ 2) := by ring
      _ ≤ aux_sym_2985 * s ^ 30 * (c ^ 3 * s ^ 6 + c ^ 3 * s ^ 6) := by gcongr
      _ = 2 * aux_sym_2985 * c ^ 3 * s ^ 36 := by ring
  have k₂ : |a * b' - a' * b| * (r * e ^ 2 * s ^ 36) ≤ (1 / 2) * (r * e ^ 2 * s ^ 36) := by
    calc _ ≤ |a * b' - a' * b| * |h_step_50102| := by gcongr
      _ ≤ 2 * aux_sym_2985 * c ^ 3 * s ^ 36 := k₁
      _ ≤ (r * e ^ 2 / 2) * s ^ 36 := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right k₂ (by positivity)

theorem aux_le_lem_6628 {H₀ H₁ H₂ p₁ p₂ a a' c s C₃ : ℝ} (hs : 1 ≤ s) (hc1 : c ≤ 1) (h_step_28926 : 0 ≤ C₃)
    (aux_sym_4153 : 1 ≤ |a|) (h_step_24842 : 1 ≤ |a'|) (aux_sym_9233 : 1 ≤ |a - a'|) (ha : |a| ≤ c * s ^ 2)
    (ha' : |a'| ≤ c * s ^ 2) (h₀ : |H₀| ≤ s ^ 27) (h₁ : |H₁| ≤ s ^ 27) (h₂ : |H₂| ≤ s ^ 27)
    (j₁ : |H₁ - (H₀ + p₁ * a + p₂ * a ^ 2)| ≤ C₃ * |a| ^ 3 * s ^ 18)
    (j₂ : |H₂ - (H₀ + p₁ * a' + p₂ * a' ^ 2)| ≤ C₃ * |a'| ^ 3 * s ^ 18)
    (h_step_39230 : 5 * (1 + C₃) ≤ s) : |p₁| ≤ s ^ 33 ∧ |p₂| ≤ 3 * ((1 + C₃) * s ^ 27) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s ^ 27 + C₃ * s ^ 22 := ⟨_, rfl⟩
  have hq : ∀ t H : ℝ, 1 ≤ |t| → |t| ≤ c * s ^ 2 → |H| ≤ s ^ 27 →
      |H - (H₀ + p₁ * t + p₂ * t ^ 2)| ≤ C₃ * |t| ^ 3 * s ^ 18 →
      |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |t| * X := by
    intro t H aux_sym_799 ht hH hj
    have aux_sym_1270 : |t| ^ 2 ≤ s ^ 4 := by
      calc |t| ^ 2 ≤ (c * s ^ 2) ^ 2 := by gcongr
        _ ≤ (1 * s ^ 2) ^ 2 := by gcongr; linarith [abs_nonneg t]
        _ = s ^ 4 := by ring
    have hQ : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ s ^ 27 + C₃ * |t| ^ 3 * s ^ 18 := by
      have := abs_sub_abs_le_abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
      rw [sub_sub_cancel] at this
      have h' : |H₀ + p₁ * t + p₂ * t ^ 2| ≤ |H| + |H - (H₀ + p₁ * t + p₂ * t ^ 2)| := by
        have := abs_sub H (H - (H₀ + p₁ * t + p₂ * t ^ 2))
        rwa [sub_sub_cancel] at this
      linarith
    have hst : s ^ 27 ≤ |t| * s ^ 27 := le_mul_of_one_le_left (by positivity) aux_sym_799
    have hC : C₃ * |t| ^ 3 * s ^ 18 ≤ |t| * (C₃ * s ^ 22) := by
      calc C₃ * |t| ^ 3 * s ^ 18 = |t| * (C₃ * |t| ^ 2 * s ^ 18) := by ring
        _ ≤ |t| * (C₃ * s ^ 4 * s ^ 18) := by gcongr
        _ = |t| * (C₃ * s ^ 22) := by ring
    rw [hX]
    nlinarith
  have hq₁ := hq a H₁ aux_sym_4153 ha h₁ j₁
  have hq₂ := hq a' H₂ h_step_24842 ha' h₂ j₂
  have h_step_54353 : |H₀| ≤ X := by
    have : 0 ≤ C₃ * s ^ 22 := by positivity
    linarith
  have hp₂ : |p₂| ≤ 3 * X := aux_le_lem_10456 aux_sym_4153 h_step_24842 aux_sym_9233 h_step_54353 hq₁ hq₂
  have hp₁ : |p₁| ≤ 2 * X + |p₂| * |a| := aux_le_lem_1083 aux_sym_4153 h_step_54353 hq₁
  have hXs : X ≤ (1 + C₃) * s ^ 27 := by
    have : s ^ 22 ≤ s ^ 27 := pow_le_pow_right₀ hs (by norm_num)
    have : C₃ * s ^ 22 ≤ C₃ * s ^ 27 := by gcongr
    linarith
  have h_step_42855 : 0 ≤ X := (abs_nonneg _).trans h_step_54353
  refine ⟨?_, by linarith⟩
  have h_step_6837 : s ≤ s ^ 4 := by
    calc s = s ^ 1 := (pow_one s).symm
      _ ≤ s ^ 4 := pow_le_pow_right₀ hs (by norm_num)
  have hac : |a| ≤ s ^ 2 := by
    calc |a| ≤ c * s ^ 2 := ha
      _ ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
  have hX1 : X ≤ X * s ^ 2 := le_mul_of_one_le_right h_step_42855 (one_le_pow₀ hs)
  have hpa : |p₂| * |a| ≤ 3 * X * s ^ 2 := by
    calc |p₂| * |a| ≤ (3 * X) * s ^ 2 := by gcongr
      _ = 3 * X * s ^ 2 := by ring
  calc |p₁| ≤ 5 * X * s ^ 2 := by linarith
    _ ≤ 5 * ((1 + C₃) * s ^ 27) * s ^ 2 := by gcongr
    _ = (5 * (1 + C₃)) * s ^ 29 := by ring
    _ ≤ s ^ 4 * s ^ 29 := by gcongr; linarith
    _ = s ^ 33 := by ring

theorem aux_eq_zero_lem_47 {γ : ℕ → ℕ → ℝ} (hγ : aux_sym_5568 γ 48) {r e : ℝ} (hr : 0 < r) (he : 0 < e) :
    ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧ ∀ s u₀ v₀ a b a' b' : ℝ, s₀ ≤ s →
      AuxNs6425 e s u₀ v₀ → AuxNs6425 e s (u₀ + a) (v₀ + b) → AuxNs6425 e s (u₀ + a') (v₀ + b') →
      |sumDef_162 (auxDef_7760 r + γ) u₀ v₀| ≤ s ^ 27 →
      |sumDef_162 (auxDef_7760 r + γ) (u₀ + a) (v₀ + b)| ≤ s ^ 27 →
      |sumDef_162 (auxDef_7760 r + γ) (u₀ + a') (v₀ + b')| ≤ s ^ 27 →
      1 ≤ |a| → 1 ≤ |a'| → 1 ≤ |a - a'| → |a| ≤ c * s ^ 2 → |a'| ≤ c * s ^ 2 →
      (|a * b' - a' * b| ≤ 1 / 2 → a * b' - a' * b = 0) → False := by
  obtain ⟨K₂, s₁, hK₂, hs₁, h_step_44231⟩ := aux_le_lem_10324 hγ hr he
  obtain ⟨s₃, hs₃, h_step_37899⟩ := aux_le_lem_642 hγ hr he
  obtain ⟨aux_sym_2985, h_step_53928, aux_sym_8385⟩ := aux_le_lem_3794 hγ (r := r) he K₂ hK₂
  obtain ⟨κ, s₄, hκ, hs₄, h_step_17468⟩ := aux_le_lem_3678 hγ hr he
  have hW : aux_sym_5568 (auxDef_7760 r + γ) 54 := (aux_lem_25810 r).add (hγ.mono (by norm_num))
  have hK : (1 : ℝ) ≤ 1 + 1 / e := by
    have : 0 < 1 / e := by positivity
    linarith
  obtain ⟨C₃, h_step_28926⟩ : ∃ C : ℝ, C = 20 * auxDef_8181 (auxDef_7760 r + γ) * (1 + 1 / e) ^ 7 * K₂ ^ 3 :=
    ⟨_, rfl⟩
  have h_step_19396 : 0 ≤ C₃ := by rw [h_step_28926]; have := aux_le_lem_4876 (auxDef_7760 r + γ); positivity
  have aux_sym_8919 : 0 < r * e ^ 2 := by positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = min 1 (r * e ^ 2 / (4 * (aux_sym_2985 + 1))) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ lt_min one_pos (by positivity)
  have hc1 : c ≤ 1 := hc ▸ min_le_left _ _
  have aux_sym_514 : c ≤ r * e ^ 2 / (4 * (aux_sym_2985 + 1)) := hc ▸ min_le_right _ _
  have hc3 : 2 * aux_sym_2985 * c ^ 3 ≤ r * e ^ 2 / 2 := by
    have h4 : 4 * (aux_sym_2985 + 1) * c ≤ r * e ^ 2 := by
      rw [le_div_iff₀ (by positivity)] at aux_sym_514; linarith
    have : c ^ 3 ≤ c := by
      calc c ^ 3 ≤ c ^ 1 := pow_le_pow_of_le_one hc0.le hc1 (by norm_num)
        _ = c := pow_one c
    calc 2 * aux_sym_2985 * c ^ 3 ≤ 2 * aux_sym_2985 * c := by gcongr
      _ ≤ 2 * (aux_sym_2985 + 1) * c := by gcongr; linarith
      _ = (4 * (aux_sym_2985 + 1) * c) / 2 := by ring
      _ ≤ r * e ^ 2 / 2 := by gcongr
  have h3 : 0 ≤ 3 * (1 + C₃) / κ := by positivity
  refine ⟨c, 1 + s₁ + s₃ + s₄ + 3 * (1 + C₃) / κ + 5 * (1 + C₃), hc0, by linarith, ?_⟩
  intro s u₀ v₀ a b a' b' hs hb₀ hb₁ hb₂ hv₀ hv₁ hv₂ aux_sym_4153 h_step_24842 aux_sym_9233 ha ha' hD
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 < s := by linarith
  have hcs : c * s ^ 2 ≤ s ^ 12 := by
    calc c * s ^ 2 ≤ 1 * s ^ 2 := by gcongr
      _ = s ^ 2 := one_mul _
      _ ≤ s ^ 12 := pow_le_pow_right₀ hs1 (by norm_num)
  obtain ⟨hu, aux_sym_6589⟩ := hb₀.aux_lem_262 he hs1
  have aux_sym_8090 : |b| ≤ K₂ * |a| * s ^ 6 := by
    have := h_step_44231 s u₀ v₀ (u₀ + a) (v₀ + b) (by linarith) hb₀ hb₁ hv₀ hv₁ (by simpa using aux_sym_4153)
      (by simpa using ha.trans hcs)
    simpa using this
  have h_step_14982 : |b'| ≤ K₂ * |a'| * s ^ 6 := by
    have := h_step_44231 s u₀ v₀ (u₀ + a') (v₀ + b') (by linarith) hb₀ hb₂ hv₀ hv₂ (by simpa using h_step_24842)
      (by simpa using ha'.trans hcs)
    simpa using this
  have hl₁ := aux_sym_8385 s u₀ v₀ a b hs1 hb₀ hv₀ hv₁ aux_sym_4153 (ha.trans hcs) aux_sym_8090
  have hl₂ := aux_sym_8385 s u₀ v₀ a' b' hs1 hb₀ hv₀ hv₂ h_step_24842 (ha'.trans hcs) h_step_14982
  have hT := h_step_37899 s u₀ v₀ (by linarith) hb₀ hv₀
  have hD0 : a * b' - a' * b = 0 := hD (aux_le_lem_3679 hs0 h_step_53928 aux_sym_8919 hl₁ hl₂ hT ha ha' hc3)
  have ha0 : a ≠ 0 := by rintro rfl; norm_num at aux_sym_4153
  have h_step_39571 : 0 < |a| := by linarith
  obtain ⟨m, h_step_11530⟩ : ∃ m : ℝ, m = b / a := ⟨_, rfl⟩
  have hmb : m * a = b := by rw [h_step_11530]; exact div_mul_cancel₀ b ha0
  have h_step_46063 : m * a' = b' := by
    rw [h_step_11530, div_mul_eq_mul_div, div_eq_iff ha0]; linarith
  have hm : |m| ≤ K₂ * s ^ 6 := by
    rw [h_step_11530, abs_div, div_le_iff₀ h_step_39571]; linarith
  have j₁ := aux_le_lem_7331 hW (N := 3) (by norm_num) hK hK₂ hs1 hu aux_sym_6589 hm (ha.trans hcs)
  have j₂ := aux_le_lem_7331 hW (N := 3) (by norm_num) hK hK₂ hs1 hu aux_sym_6589 hm (ha'.trans hcs)
  rw [aux_lem_4270, hmb, ← h_step_28926] at j₁
  rw [aux_lem_4270, h_step_46063, ← h_step_28926] at j₂
  obtain ⟨hp₁, hp₂⟩ := aux_le_lem_6628 hs1 hc1 h_step_19396 aux_sym_4153 h_step_24842 aux_sym_9233 ha ha' hv₀ hv₁ hv₂ j₁ j₂
    (by linarith)
  have hκs := h_step_17468 s u₀ v₀ m (by linarith) hb₀ hv₀ hp₁
  have h_step_49251 : 3 * (1 + C₃) / κ < s ^ 3 := by
    have : s ≤ s ^ 3 := by
      calc s = s ^ 1 := (pow_one s).symm
        _ ≤ s ^ 3 := pow_le_pow_right₀ hs1 (by norm_num)
    linarith
  rw [div_lt_iff₀ hκ] at h_step_49251
  have : 3 * ((1 + C₃) * s ^ 27) < κ * s ^ 30 := by
    calc 3 * ((1 + C₃) * s ^ 27) = 3 * (1 + C₃) * s ^ 27 := by ring
      _ < s ^ 3 * κ * s ^ 27 := by gcongr
      _ = κ * s ^ 30 := by ring
  linarith

theorem aux_eq_zero_lem_1176 (x₁ y₁ x₂ y₂ : ℤ) (h : |(x₁ : ℝ) * y₂ - x₂ * y₁| ≤ 1 / 2) :
    (x₁ : ℝ) * y₂ - x₂ * y₁ = 0 := by
  have hc : ((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ) = (x₁ : ℝ) * y₂ - x₂ * y₁ := by push_cast; ring
  rw [← hc] at h ⊢
  by_contra aux_sym_8036
  have h0 : x₁ * y₂ - x₂ * y₁ ≠ 0 := by exact_mod_cast aux_sym_8036
  have h1 : (1 : ℝ) ≤ |((x₁ * y₂ - x₂ * y₁ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  linarith

end AuxNs2855

open AuxNs2855 in
theorem aux_sym_9108 : auxDef_13641 := by
  intro g r e hr he hg
  obtain ⟨c, s₀, hc, hs₀, H⟩ := aux_eq_zero_lem_47 (aux_lem_5043 hg) (r := (r : ℝ)) (by exact_mod_cast hr) he
  refine ⟨c, s₀ ^ 12, hc, fun Y hY z hinj h_step_3053 aux_sym_903 => ?_⟩
  by_contra aux_sym_8036
  simp only [not_exists, not_lt] at aux_sym_8036
  have h_step_33655 : 0 ≤ Y := le_trans (by positivity) hY
  obtain ⟨s, h_step_2211⟩ : ∃ s : ℝ, s = Y ^ (1 / 12 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := h_step_2211 ▸ Real.rpow_nonneg h_step_33655 _
  have aux_sym_5406 : ∀ (n : ℕ) (x : ℝ), x = n / 12 → Y ^ x = s ^ n := by
    intro n x hx
    rw [h_step_2211, ← Real.rpow_natCast, ← Real.rpow_mul h_step_33655, hx]
    congr 1
    ring
  have h_step_50414 : Y = s ^ 12 := by rw [← aux_sym_5406 12 1 (by norm_num), Real.rpow_one]
  have h_step_17156 : Y ^ (1 / 6 : ℝ) = s ^ 2 := aux_sym_5406 2 _ (by norm_num)
  have h32 : Y ^ (3 / 2 : ℝ) = s ^ 18 := aux_sym_5406 18 _ (by norm_num)
  have h_step_42300 : Y ^ (9 / 4 : ℝ) = s ^ 27 := aux_sym_5406 27 _ (by norm_num)
  have hs : s₀ ≤ s := by
    rw [h_step_50414] at hY
    exact le_of_pow_le_pow_left₀ (by norm_num) hs0 hY
  rw [h_step_17156] at h_step_3053
  rw [h32, h_step_50414] at aux_sym_903
  rw [h_step_42300] at aux_sym_8036
  have h_step_9610 : ∀ i, AuxNs6425 e s ((z i).1 : ℝ) ((z i).2 : ℝ) := aux_sym_903
  have aux_sym_1515 : ∀ i, |sumDef_162 (auxDef_7760 r + coeffDef_31 g) ((z i).1 : ℝ) ((z i).2 : ℝ)| ≤ s ^ 27 := by
    intro i
    rw [← aux_lem_611 hg]
    exact aux_sym_8036 i
  have hne' : ∀ i j : Fin 3, i ≠ j → (z i).1 ≠ (z j).1 := fun i j hij h => hij (hinj h)
  have hw : ∀ i j, |((z i).1 : ℝ) - (z j).1| ≤ c * s ^ 2 := fun i j =>
    abs_sub_le_iff.mpr ⟨h_step_3053 i j, h_step_3053 j i⟩
  refine H s ((z 0).1) ((z 0).2) (((z 1).1 : ℝ) - (z 0).1) (((z 1).2 : ℝ) - (z 0).2)
    (((z 2).1 : ℝ) - (z 0).1) (((z 2).2 : ℝ) - (z 0).2) hs (h_step_9610 0) ?_ ?_ (aux_sym_1515 0) ?_ ?_
    (aux_le_lem_5886 (hne' 1 0 (by decide))) (aux_le_lem_5886 (hne' 2 0 (by decide)))
    ?_ (hw 1 0) (hw 2 0) ?_
  · convert h_step_9610 1 using 1 <;> ring
  · convert h_step_9610 2 using 1 <;> ring
  · convert aux_sym_1515 1 using 3 <;> ring
  · convert aux_sym_1515 2 using 3 <;> ring
  · convert aux_le_lem_5886 (hne' 1 2 (by decide)) using 2
    ring
  · intro h
    have := aux_eq_zero_lem_1176 ((z 1).1 - (z 0).1) ((z 1).2 - (z 0).2) ((z 2).1 - (z 0).1)
      ((z 2).2 - (z 0).2)
    push_cast at this
    exact this h

end aux_sym_5167.AuxNs288.AuxNs4518
