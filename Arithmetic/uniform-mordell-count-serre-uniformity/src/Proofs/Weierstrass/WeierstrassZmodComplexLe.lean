module
public import Proofs.Weierstrass.WeierstrassZmodComplexEq

@[expose] public section


namespace AuxNs3019.AuxNs6114.AuxNs4024

open Real Filter Topology AuxNs3019.AuxNs6114.WeierstrassZmodNs

theorem aux_le_lem_8644 (E A B d l S P : ℝ) (hl : 10 ≤ l) (hd : 0 < d) (hdl : d * l ≤ 1 / 4) (hE : 0 ≤ E)
    (hB0 : 0 ≤ B) (hB : B ≤ A) (hS : S ≤ (2 * π * d) ^ 2 * E) (hP0 : 0 ≤ P)
    (hP : P ≤ B / d ^ 2 + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have hA : 0 ≤ A := hB0.trans hB
  have h_step_44567 : π ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
  have h_step_49111 : (d * l) ^ 2 ≤ 1 / 16 := by nlinarith [mul_pos hd (by linarith : (0 : ℝ) < l)]
  calc S * P ≤ ((2 * π * d) ^ 2 * E) * (B / d ^ 2 + 300 * l ^ 2 * A) :=
        mul_le_mul hS hP hP0 (by positivity)
    _ = 4 * π ^ 2 * E * B + 1200 * π ^ 2 * (d * l) ^ 2 * E * A := by
        field_simp; ring
    _ ≤ 4 * 16 * E * A + 1200 * 16 * (1 / 16) * E * A := by gcongr
    _ ≤ A * (325 * l ^ 2 * E) := by
        have h_step_40367 : (100 : ℝ) ≤ l ^ 2 := by nlinarith
        have h_step_7257 : 0 ≤ E * A := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h_step_40367 h_step_7257]

theorem aux_le_lem_543 (E A B l S P : ℝ) (hE : 0 ≤ E) (hB : B ≤ A) (hS : S ≤ E)
    (hP0 : 0 ≤ P) (hP : P ≤ 16 * l ^ 2 * B + 300 * l ^ 2 * A) : S * P ≤ A * (325 * l ^ 2 * E) := by
  have aux_sym_7560 : 0 ≤ l ^ 2 := sq_nonneg l
  have h1 : P ≤ 316 * l ^ 2 * A := by nlinarith
  have hA : 0 ≤ 316 * l ^ 2 * A := hP0.trans h1
  calc S * P ≤ E * (316 * l ^ 2 * A) := mul_le_mul hS h1 hP0 hE
    _ ≤ A * (325 * l ^ 2 * E) := by nlinarith [mul_nonneg hE hA]

theorem le_of_zmod_lem_52 (h_step_8232 : AuxNs6443) (p : ℕ) (hp : Odd p) (Λ : PeriodPair) (h_step_23599 : AuxStruct253 Λ)
    (l Y : ℝ) (hl : 10 ≤ l) (hτ : ‖Λ.ω₂ / Λ.ω₁‖ ≤ l) (ω σ : ℂ)
    (h_step_38043 : ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂) (hσ : 1 / (2 * l) ≤ |σ.im|)
    (a : Fin 2 → ZMod p) (u : ℂ) (hu : |u.im| < Y + 1 + 1 / l)
    (hnot : ω / 2 + u * ω / p + aux_sym_728 Λ a ∉ Λ.lattice) :
    ‖complexFinsetProdDef_9 σ ⌊(Y + 2) / |σ.im|⌋₊ u ^ 2 * Λ.weierstrassP (ω / 2 + u * ω / p + aux_sym_728 Λ a)‖ ≤
      (p / ‖Λ.ω₁‖) ^ 2 * (325 * l ^ 2 * Real.exp (2 * π * (2 * ⌊(Y + 2) / |σ.im|⌋₊ + 1) *
        (|u.im| + ⌊(Y + 2) / |σ.im|⌋₊ * |σ.im|))) := by
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  set z := ω / 2 + u * ω / p + aux_sym_728 Λ a with hz
  set E := Real.exp (2 * π * (2 * K + 1) * (|u.im| + K * |σ.im|)) with h_step_41183
  have h_step_17229 : 0 < l := by linarith
  have h_step_41279 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  have h1 : Λ.ω₁ ≠ 0 := by simpa using Λ.indep.ne_zero 0
  have h_step_2164 : ω ≠ 0 := by
    rcases h_step_38043 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h1
    · simpa using Λ.indep.ne_zero 1
  have h_step_50565 : ‖Λ.ω₁‖ ≤ ‖ω‖ := by
    rcases h_step_38043 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact le_rfl
    · exact h_step_23599.1
  have hp1 : (1 : ℝ) ≤ p := by
    obtain ⟨r, rfl⟩ := hp; push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hn1 : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr h1
  have h_step_36423 : 0 < ‖ω‖ := norm_pos_iff.mpr h_step_2164
  set A := (p / ‖Λ.ω₁‖) ^ 2 with h_step_53407
  have h_step_37854 : 0 ≤ A := by positivity
  have hA : (p / ‖ω‖) ^ 2 ≤ A := by
    have : (p : ℝ) / ‖ω‖ ≤ p / ‖Λ.ω₁‖ := div_le_div_of_nonneg_left (by positivity) hn1 h_step_50565
    exact pow_le_pow_left₀ (by positivity) this 2
  have h_step_55111 : 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 * A := by
    have hτ2 : ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hτ 2
    have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    rw [h_step_53407, div_pow]
    calc 300 * ‖Λ.ω₂ / Λ.ω₁‖ ^ 2 / ‖Λ.ω₁‖ ^ 2 ≤ 300 * l ^ 2 / ‖Λ.ω₁‖ ^ 2 := by gcongr
      _ = 300 * l ^ 2 * (1 / ‖Λ.ω₁‖ ^ 2) := by ring
      _ ≤ 300 * l ^ 2 * ((p : ℝ) ^ 2 / ‖Λ.ω₁‖ ^ 2) := by gcongr
  have hdist : ∀ w ∈ Λ.lattice, ∃ j k : ℤ, ‖z - w‖ = ‖ω‖ / p * ‖u - (j - 1 / 2 + k * σ)‖ := by
    intro w hw
    obtain ⟨j, k, hjk⟩ := complex_eq_of_zmod_lem_4 p Λ ω σ a hp h_step_38043 w hw
    exact ⟨j, k, by rw [hz, hjk u, norm_mul, norm_div, Complex.norm_natCast]⟩
  have h_step_31230 := (h_step_8232 Λ h_step_23599).1 z
  have hE : ‖complexFinsetProdDef_9 σ K u ^ 2‖ ≤ E := norm_exp_le_of_complex_lem_37 σ u K
  have h_step_4308 : 0 < E := Real.exp_pos _
  have hY : 0 ≤ Y + 2 := by
    have : 1 / l ≤ 1 := by rw [div_le_one h_step_17229]; linarith
    linarith [abs_nonneg u.im]
  have h_step_2231 : 1 / l + 1 / (4 * l) ≤ 1 := by
    rw [div_add_div _ _ h_step_17229.ne' (by positivity), div_le_one (by positivity)]; nlinarith
  rw [norm_mul]
  by_cases h_step_42453 : ∃ j k : ℤ, ‖u - (j - 1 / 2 + k * σ)‖ < 1 / (4 * l)
  · obtain ⟨j₀, k₀, h₀⟩ := h_step_42453
    set d := ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ with hd
    have hk₀ : |k₀| ≤ (K : ℤ) := by
      apply le_of_complex_lem_73 σ Y k₀ h_step_41279
      have aux_sym_6739 : |(k₀ : ℝ)| * |σ.im| ≤ |u.im| + d := by
        rw [← abs_mul, ← complex_eq_lem_420 σ j₀ k₀]
        have h2 := Complex.abs_im_le_norm (u - (j₀ - 1 / 2 + k₀ * σ))
        rw [Complex.sub_im] at h2
        have h3 := abs_sub u.im (u.im - ((j₀ : ℂ) - 1 / 2 + k₀ * σ).im)
        rw [sub_sub_cancel] at h3
        linarith
      linarith
    rcases (norm_nonneg (u - (j₀ - 1 / 2 + k₀ * σ))).eq_or_lt with aux_sym_6653 | aux_sym_6653
    · have hu0 : u = j₀ - 1 / 2 + k₀ * σ := sub_eq_zero.mp (norm_eq_zero.mp aux_sym_6653.symm)
      rw [hu0, eq_zero_of_complex_lem_26 σ K j₀ k₀ hk₀]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero, zero_mul]
      positivity
    · rw [← hd] at aux_sym_6653
      have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * d ≤ ‖z - w‖ := by
        intro w hw
        obtain ⟨j, k, hjk⟩ := hdist w hw
        rw [hjk]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases h_step_10954 : j = j₀ ∧ k = k₀
        · obtain ⟨rfl, rfl⟩ := h_step_10954; exact le_rfl
        · have hsep := complex_norm_le_lem_120 σ l (by linarith) hσ j k j₀ k₀ h_step_10954
          have h_step_35581 : ‖((j : ℂ) - 1 / 2 + k * σ) - (j₀ - 1 / 2 + k₀ * σ)‖ ≤
              ‖u - (j - 1 / 2 + k * σ)‖ + d := by
            calc _ = ‖(u - (j₀ - 1 / 2 + k₀ * σ)) - (u - (j - 1 / 2 + k * σ))‖ := by ring_nf
              _ ≤ ‖u - (j₀ - 1 / 2 + k₀ * σ)‖ + ‖u - (j - 1 / 2 + k * σ)‖ := norm_sub_le _ _
              _ = _ := by rw [hd]; ring
          have : 1 / (2 * l) = 2 * (1 / (4 * l)) := by field_simp; norm_num
          linarith
      have hP := h_step_31230 (‖ω‖ / p * d) (by positivity) hδ
      have h_step_47552 : π * d ≤ 1 := by
        have h_step_44035 : d ≤ 1 / 4 := by
          have : 1 / (4 * l) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
        nlinarith [Real.pi_lt_four, Real.pi_pos]
      have hS := norm_exp_le_of_complex_lem_29 σ u K j₀ k₀ hk₀ h_step_47552
      rw [← hd] at hS
      have hinv : (‖ω‖ / p * d)⁻¹ ^ 2 = (p / ‖ω‖) ^ 2 / d ^ 2 := by
        field_simp
      rw [hinv] at hP
      have hP' : ‖Λ.weierstrassP z‖ ≤ (p / ‖ω‖) ^ 2 / d ^ 2 + 300 * l ^ 2 * A := by linarith
      have hdl : d * l ≤ 1 / 4 := by
        have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * l)).mp (by rw [one_div] at h₀ ⊢; exact h₀)
        linarith
      exact aux_le_lem_8644 E A _ d l _ _ hl aux_sym_6653 hdl h_step_4308.le (by positivity) hA hS (norm_nonneg _) hP'
  · simp only [not_exists, not_lt] at h_step_42453
    have hδ : ∀ w ∈ Λ.lattice, ‖ω‖ / p * (1 / (4 * l)) ≤ ‖z - w‖ := by
      intro w hw
      obtain ⟨j, k, hjk⟩ := hdist w hw
      rw [hjk]
      exact mul_le_mul_of_nonneg_left (h_step_42453 j k) (by positivity)
    have hP := h_step_31230 _ (by positivity) hδ
    have hinv : (‖ω‖ / p * (1 / (4 * l)))⁻¹ ^ 2 = 16 * l ^ 2 * (p / ‖ω‖) ^ 2 := by
      field_simp; ring
    rw [hinv] at hP
    exact aux_le_lem_543 E A _ l _ _ h_step_4308.le hA hE (norm_nonneg _) (by linarith)

theorem exp_le_lem_238 (l Y s c : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_step_5984 : l ≤ Y) (hs0 : 0 ≤ s)
    (hs : s ≤ Y + 1 + 1 / l) (hc : 1 / (2 * l) ≤ c) (hKc : K * c ≤ Y + 2) :
    325 * l ^ 2 * Real.exp (2 * π * (2 * K + 1) * (s + K * c)) ≤ Real.exp (150 * l * Y ^ 2) := by
  have h_step_17229 : 0 < l := by linarith
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hK : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg K)).trans hKc
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have hpos : 0 < 325 * l ^ 2 := by positivity
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp]
  have aux_sym_5417 : Real.log (325 * l ^ 2) ≤ 325 * l ^ 2 := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have aux_sym_5033 : 1 / l ≤ 1 / 10 := by
    rw [div_le_div_iff₀ h_step_17229 (by norm_num)]; linarith
  have h1 : 2 * (K : ℝ) + 1 ≤ 4 * l * (Y + 2) + 1 := by linarith
  have h2 : s + K * c ≤ 2 * Y + 31 / 10 := by linarith
  have h3 : (2 * (K : ℝ) + 1) * (s + K * c) ≤ (4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10) :=
    mul_le_mul h1 h2 (by positivity) (by nlinarith)
  have h4 : 2 * π ≤ 63 / 10 := by linarith [Real.pi_lt_d2]
  have h5 : 2 * π * (2 * K + 1) * (s + K * c) ≤ 63 / 10 * ((4 * l * (Y + 2) + 1) * (2 * Y + 31 / 10)) := by
    rw [mul_assoc]
    exact mul_le_mul h4 h3 (by positivity) (by norm_num)
  have hY : 10 ≤ Y := by linarith
  have e1 : l ^ 2 ≤ l * Y := by nlinarith
  have e2 : 10 * (l * Y) ≤ l * Y ^ 2 := by nlinarith [mul_nonneg h_step_17229.le (by linarith : (0 : ℝ) ≤ Y - 10)]
  have aux_sym_7858 : 10 * l ≤ l * Y := by nlinarith
  have aux_sym_755 : 10 * Y ≤ l * Y := by nlinarith
  have aux_sym_6595 : 100 ≤ l * Y := by nlinarith
  nlinarith

theorem aux_le_lem_3461 (l Y : ℝ) (K : ℕ) (hl : 10 ≤ l) (h_step_5984 : l ≤ Y) (hK : (K : ℝ) ≤ 2 * l * (Y + 2)) :
    (8 * l) ^ (-(12 * l * Y)) ≤ (1 / (8 * l)) ^ (2 * (2 * K + 1)) := by
  have h_step_17229 : 0 < l := by linarith
  rw [show (1 / (8 * l)) ^ (2 * (2 * K + 1)) = (8 * l) ^ (-((2 * (2 * K + 1) : ℕ) : ℝ)) by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, one_div, inv_pow]]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith)
  push_cast
  nlinarith

end AuxNs3019.AuxNs6114.AuxNs4024

namespace AuxNs3019.AuxNs6114

open Real Filter Topology AuxNs4024 AuxNs3019.AuxNs6114.WeierstrassZmodNs

theorem aux_lem_12666 : AuxNs4024 := by
  intro h_step_8232 p Λ l Y ω hp h_step_23599 hl h_step_5984 hτ hω
  obtain ⟨σ, h_step_38043⟩ : ∃ σ : ℂ, ω = Λ.ω₁ ∧ σ = Λ.ω₂ / Λ.ω₁ ∨ ω = Λ.ω₂ ∧ σ = Λ.ω₁ / Λ.ω₂ := by
    rcases hω with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩⟩
  have aux_sym_2961 : 1 ≤ l := by linarith
  have h_step_17229 : 0 < l := by linarith
  have hσ : 1 / (2 * l) ≤ |σ.im| := by
    rcases h_step_38043 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (le_of_norm_lem_24 Λ l h_step_23599 aux_sym_2961 hτ).1
    · exact (le_of_norm_lem_24 Λ l h_step_23599 aux_sym_2961 hτ).2
  have h_step_41279 : 0 < |σ.im| := lt_of_lt_of_le (by positivity) hσ
  set K := ⌊(Y + 2) / |σ.im|⌋₊ with hK
  have h_step_7383 : (K : ℝ) * |σ.im| ≤ Y + 2 := by
    have := Nat.floor_le (div_nonneg (by linarith) h_step_41279.le : 0 ≤ (Y + 2) / |σ.im|)
    rwa [le_div_iff₀ h_step_41279] at this
  have hK2 : (K : ℝ) ≤ 2 * l * (Y + 2) := by
    have h2 : (K : ℝ) * (1 / (2 * l)) ≤ Y + 2 :=
      (mul_le_mul_of_nonneg_left hσ (Nat.cast_nonneg K)).trans h_step_7383
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h2
    linarith
  have h_step_2164 : ω ≠ 0 := by
    rcases h_step_38043 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simpa using Λ.indep.ne_zero 0
    · simpa using Λ.indep.ne_zero 1
  have hp0 : (p : ℂ) ≠ 0 := by
    obtain ⟨r, rfl⟩ := hp; norm_cast
  have hc : ω / p ≠ 0 := div_ne_zero h_step_2164 hp0
  have hzeq : ∀ (a : Fin 2 → ZMod p) (t : ℂ),
      ω / 2 + t * ω / p + aux_sym_728 Λ a = ω / p * t + (ω / 2 + aux_sym_728 Λ a) :=
    fun a t => by ring
  have h_step_20283 : ∀ (a : Fin 2 → ZMod p) (u : ℂ), |u.im| < Y + 1 + 1 / l →
      ω / p * u + (ω / 2 + aux_sym_728 Λ a) ∉ Λ.lattice →
      ‖complexFinsetProdDef_9 σ K u ^ 2 * Λ.weierstrassP (ω / p * u + (ω / 2 + aux_sym_728 Λ a))‖ ≤
        (p / ‖Λ.ω₁‖) ^ 2 * Real.exp (150 * l * Y ^ 2) := by
    intro a u hu hnot
    rw [← hzeq] at hnot ⊢
    refine (le_of_zmod_lem_52 h_step_8232 p hp Λ h_step_23599 l Y hl hτ ω σ h_step_38043 hσ a u hu hnot).trans ?_
    gcongr
    exact exp_le_lem_238 l Y |u.im| |σ.im| K hl h_step_5984 (abs_nonneg _) hu.le hσ h_step_7383
  refine ⟨fun t => complexFinsetProdDef_9 σ K t ^ 2,
    fun a => weierstrassComplexNhdsDef Λ (ω / p) (ω / 2 + aux_sym_728 Λ a) fun t => complexFinsetProdDef_9 σ K t ^ 2,
    fun t => eq_of_complex_lem_830 σ K t, fun t ht => ?_, fun a => ?_⟩
  · exact (aux_le_lem_3461 l Y K hl h_step_5984 hK2).trans (norm_le_of_complex_lem_40 σ t K l aux_sym_2961 hσ ht)
  have hA : AnalyticOnNhd ℂ (weierstrassComplexNhdsDef Λ (ω / p) (ω / 2 + aux_sym_728 Λ a)
      fun t => complexFinsetProdDef_9 σ K t ^ 2) {t | |t.im| ≤ Y + 1} := by
    intro t ht
    replace ht : |t.im| ≤ Y + 1 := ht
    by_cases hz : ω / p * t + (ω / 2 + aux_sym_728 Λ a) ∈ Λ.lattice
    · obtain ⟨j, k, hjk⟩ := complex_eq_of_zmod_lem_4 p Λ ω σ a hp h_step_38043 _ hz
      have h0 := hjk t
      rw [hzeq, sub_self, eq_comm, mul_eq_zero] at h0
      have aux_sym_1270 : t = j - 1 / 2 + k * σ := sub_eq_zero.mp (h0.resolve_left hc)
      have hk : |k| ≤ (K : ℤ) := by
        apply le_of_complex_lem_73 σ Y k h_step_41279
        rw [← abs_mul, ← complex_eq_lem_420 σ j k, ← aux_sym_1270]
        linarith
      exact complex_analytic_of_deriv_lem_12 Λ _ _ hc (complexFinsetProdDef_9 σ K) (complex_deriv_lem_173 σ K) t
        (by rw [aux_sym_1270]; exact eq_zero_of_complex_lem_26 σ K j k hk) hz
    · exact complex_analytic_of_deriv_lem_2 Λ _ _ _ ((complex_deriv_lem_173 σ K).pow 2) t hz
  refine ⟨fun t ht => hA t (by simpa using ht), fun t ht => ⟨?_, fun hnot => ?_⟩⟩
  · apply norm_le_of_weierstrass_complex_lem_6 Λ _ _ hc _ t (hA t (by simpa using ht))
    have aux_sym_5033 : 0 < 1 / l := by positivity
    have hopen : ∀ᶠ u in 𝓝 t, |u.im| < Y + 1 + 1 / l :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const).mem_nhds
        (by show |t.im| < Y + 1 + 1 / l; linarith)
    filter_upwards [nhdsWithin_le_nhds hopen] with u hu hnot using h_step_20283 a u hu hnot
  · rw [hzeq] at hnot ⊢
    simp only [weierstrassComplexNhdsDef, ite_eq_right hnot]

end AuxNs3019.AuxNs6114
