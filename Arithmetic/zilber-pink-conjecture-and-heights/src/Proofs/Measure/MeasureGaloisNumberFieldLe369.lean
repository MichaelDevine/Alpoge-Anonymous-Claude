module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Measure.MeasureGaloisNumberFieldLe398

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs156
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_7705 {d T β Y τ q : ℝ} {n c : ℕ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hd : d ≤ T) (aux_sym_6653 : 0 ≤ d)
    (hc : 1 ≤ c) (hn1 : 1 ≤ n) (hY : 1 ≤ Y ^ n) (hq : Y ^ n * (β * T) ^ (c * (n + 1)) ≤ q) (hτ : β⁻¹ ≤ τ) :
    10 * d * Y ^ n ≤ τ * q := by
  have hB1 : 1 ≤ β * T := by nlinarith
  have aux_sym_4200 : 2 ≤ c * (n + 1) := by
    have := Nat.mul_le_mul hc (show 2 ≤ n + 1 by omega)
    omega
  have aux_sym_5406 : (β * T) ^ 2 ≤ (β * T) ^ (c * (n + 1)) := pow_le_pow_right₀ hB1 aux_sym_4200
  have h1 : 10 * d ≤ T * T := by nlinarith
  have h2 : T * T * β ≤ (β * T) ^ 2 := by
    have : β ≤ β * β := by nlinarith
    have h_step_23329 : 0 ≤ T * T := by positivity
    nlinarith
  have h_step_42554 : 10 * d * β ≤ (β * T) ^ (c * (n + 1)) := by nlinarith
  have h_step_45916 : 0 < β := by linarith
  have h_step_33655 : 0 ≤ Y ^ n := by linarith
  have aux_sym_2439 : 0 ≤ q := le_trans (mul_nonneg h_step_33655 (pow_nonneg (by linarith) _)) hq
  calc 10 * d * Y ^ n = β⁻¹ * (Y ^ n * (10 * d * β)) := by field_simp
    _ ≤ β⁻¹ * (Y ^ n * (β * T) ^ (c * (n + 1))) := by gcongr
    _ ≤ β⁻¹ * q := by gcongr
    _ ≤ τ * q := by gcongr

theorem aux_le_lem_9729 {B Y Γ q sd A : ℝ} {n j c cH : ℕ} (hB : 100 ≤ B) (hY : 1 ≤ Y ^ n) (h_step_1785 : 1 ≤ Γ)
    (h_step_55916 : Γ ≤ B ^ 4) (hj : j ≤ 2 * n + 1) (hc : 30 * cH + 40 ≤ c) (hA : A ≤ Y ^ n * B ^ (30 * cH))
    (hq : Y ^ n * B ^ (c * (n + 1)) ≤ q) (hs : q - Γ ^ (n + 3) * Γ ^ j ≤ sd * Γ ^ j) : A ≤ sd := by
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 ≤ B := by linarith
  have h_step_4479 : 0 < Γ ^ j := pow_pos (by linarith) _
  have h_step_26091 : Γ ^ j ≤ B ^ (8 * n + 4) := by
    calc Γ ^ j ≤ (B ^ 4) ^ j := pow_le_pow_left₀ (by linarith) h_step_55916 _
      _ = B ^ (4 * j) := by rw [← pow_mul]
      _ ≤ B ^ (8 * n + 4) := pow_le_pow_right₀ hB1 (by omega)
  have h_step_22058 : Γ ^ (n + 3) ≤ B ^ (4 * n + 12) := by
    calc Γ ^ (n + 3) ≤ (B ^ 4) ^ (n + 3) := pow_le_pow_left₀ (by linarith) h_step_55916 _
      _ = B ^ (4 * n + 12) := by rw [← pow_mul]; ring_nf
  have aux_sym_4735 : B ^ (30 * cH) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have aux_sym_2947 : B ^ (4 * n + 12) * B ^ (8 * n + 4) ≤ B ^ (30 * cH + 12 * n + 16) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hB1 (by omega)
  have h_step_4308 : 0 ≤ B ^ (30 * cH + 12 * n + 16) := pow_nonneg hB0 _
  have aux_sym_3652 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (c * (n + 1)) := by
    have h1 : B ^ (30 * cH + 12 * n + 16 + 1) ≤ B ^ (c * (n + 1)) := by
      apply pow_le_pow_right₀ hB1
      have : 12 * n ≤ c * n := Nat.mul_le_mul_right _ (by omega)
      have : c * (n + 1) = c * n + c := by ring
      omega
    have h2 : 2 * B ^ (30 * cH + 12 * n + 16) ≤ B ^ (30 * cH + 12 * n + 16 + 1) := by
      rw [pow_succ B (30 * cH + 12 * n + 16), mul_comm (B ^ (30 * cH + 12 * n + 16)) B]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ B by linarith) h_step_4308
    exact h2.trans h1
  have h_step_33655 : 0 ≤ Y ^ n := by linarith
  have aux_sym_5336 : A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc A * Γ ^ j ≤ Y ^ n * B ^ (30 * cH) * B ^ (8 * n + 4) := by
          apply mul_le_mul hA h_step_26091 h_step_4479.le (mul_nonneg h_step_33655 (pow_nonneg hB0 _))
      _ = Y ^ n * (B ^ (30 * cH) * B ^ (8 * n + 4)) := by ring
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by gcongr
  have aux_sym_5555 : Γ ^ (n + 3) * Γ ^ j ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := by
    calc Γ ^ (n + 3) * Γ ^ j ≤ B ^ (4 * n + 12) * B ^ (8 * n + 4) :=
          mul_le_mul h_step_22058 h_step_26091 h_step_4479.le (pow_nonneg hB0 _)
      _ ≤ B ^ (30 * cH + 12 * n + 16) := aux_sym_2947
      _ ≤ Y ^ n * B ^ (30 * cH + 12 * n + 16) := le_mul_of_one_le_left h_step_4308 hY
  have aux_sym_3657 : 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) ≤ q := by
    calc 2 * (Y ^ n * B ^ (30 * cH + 12 * n + 16)) = Y ^ n * (2 * B ^ (30 * cH + 12 * n + 16)) := by ring
      _ ≤ Y ^ n * B ^ (c * (n + 1)) := by gcongr
      _ ≤ q := hq
  have key : A * Γ ^ j ≤ sd * Γ ^ j := by linarith
  exact le_of_mul_le_mul_right key h_step_4479

theorem log_le_lem_99 {d T : ℝ} {sd q : ℕ} (aux_sym_6653 : 0 ≤ d) (hle : sd ≤ q) (hq : d * Real.log q ≤ T) (hT : 1 ≤ T) :
    d * Real.log sd ≤ T ^ 30 := by
  have h_step_54424 : T ≤ T ^ 30 := le_self_pow₀ hT (by norm_num)
  rcases Nat.eq_zero_or_pos sd with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.log_zero, mul_zero]; linarith
  · have aux_sym_5417 : Real.log (sd : ℝ) ≤ Real.log q := Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast hle)
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_5417 aux_sym_6653]

theorem alg_hom_log_le_lem_10 (cH c₂ cF : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
      (∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T) →
    ∀ sc₂ : AuxStruct286, auxDef_13731 w sc sc₂ g c₂ cF →
      (∀ α, 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ sc₂.τ * q α) ∧
      (∀ x : Ps × κ × Fin (2 * sc.n + 1),
        sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr x) ∧
        (Fintype.card w.D : ℝ) * Real.log (finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr x)) ≤ sc₂.T) ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * Fintype.card (finsetDef_376 κ Ps sc.n) ≤ sc.T ^ 5 ∧
      (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
  refine ⟨30 * cH + 40, ?_⟩
  intro c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ Θ _ _ X V Ps s h h_step_7959 sc₂ hI
  obtain ⟨⟨⟨_, _⟩, _, _, h_step_34087, h_step_38957, _, _, _, _⟩, _, _, aux_sym_10160⟩ := h.aux_sym_7415
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_34087
  have hB : (100 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by linarith
  have h_step_40926 : sc.lo ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra aux_sym_8036
      rw [Finset.not_nonempty_iff_eq_empty] at aux_sym_8036
      have h1 := sc.ω.aux_sym_7409
      rw [aux_sym_8036, Finset.sum_empty] at h1
      norm_num at h1
    exact (sc.aux_sym_7862 P hP).1.trans (sc.aux_sym_7862 P hP).2
  have hY : (100 : ℝ) ≤ sc.Y := by
    have h1 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hB1 (by omega)
    linarith
  have h_step_29079 : (1 : ℝ) ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith)
  have h_step_21815 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have hdc : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ (by linarith) (by norm_num)).trans aux_sym_10160
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := hdc.trans h_step_45000
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hcf : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have h_step_45301 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, hcf]
  have hn : (sc.n : ℝ) ≤ sc.T := by
    have he : Real.exp 1 ≤ sc.Y := by linarith [Real.exp_one_lt_d9]
    have hl : (1 : ℝ) ≤ Real.log sc.Y := by
      have := Real.log_le_log (Real.exp_pos 1) he
      rwa [Real.log_exp] at this
    have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have := sc.log_fld_46
    nlinarith
  have hT₂ : sc₂.T = sc.T ^ 30 := hI.1.2.2.2.2
  have hτ₂ : g.β⁻¹ ≤ sc₂.τ := hI.2.2.1.2.1
  refine ⟨fun α => aux_le_lem_7705 h_step_49552 h_step_10953 h_step_53920 aux_sym_6653 (by omega) sc.aux_sym_1418 h_step_29079 (h.side α) hτ₂, ?_, ?_, ?_⟩
  · rintro ⟨p, α, j⟩
    have hP2 : 2 ≤ aux_sym_1974 p.1 := (p.1.1.P).2.two_le
    have h_step_44540 : ((aux_sym_1974 p.1 : ℕ) : ℝ) ≤ sc.T := h.aux_sym_8688 p.1 p.2
    have hX1 : 1 < auxDef_9944 g sc.T := by
      unfold auxDef_9944
      have : g.β * sc.T ≤ (g.β * sc.T) ^ 3 := le_self_pow₀ hB1 (by norm_num)
      linarith
    obtain ⟨h_step_4253, h_step_29239, -⟩ := aux_le_lem_10037 hP2 hX1
    have h_step_1785 : (1 : ℝ) ≤ aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) := le_trans hX1.le h_step_4253
    have h_step_55916 : (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ≤ (g.β * sc.T) ^ 4 := by
      have h_step_39657 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
      have h1 : ((aux_sym_1974 p.1 : ℕ) : ℝ) * auxDef_9944 g sc.T ≤ (g.β * sc.T) * (g.β * sc.T) ^ 3 := by
        unfold auxDef_9944
        exact mul_le_mul_of_nonneg_right (h_step_44540.trans h_step_39657) (pow_nonneg (by linarith) _)
      have h2 : (g.β * sc.T) * (g.β * sc.T) ^ 3 = (g.β * sc.T) ^ 4 := by ring
      linarith
    have hq : finsetDef_61 (Ps := Ps) g sc.T sc.n q (Sum.inr (p, α, j)) =
        auxDef_6767 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q α) (j.1 + 1) := rfl
    rw [hq]
    obtain ⟨hb1, hb2⟩ := aux_le_lem_581 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q α) (j.1 + 1)
    have hS : (auxDef_3200 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n : ℝ) =
        (aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) : ℝ) ^ (sc.n + 3) := by
      simp [auxDef_3200]
    rw [hS] at hb2
    have hj : j.1 + 1 ≤ 2 * sc.n + 1 := j.2
    refine ⟨?_, ?_⟩
    · have h_step_12011 : (g.β * sc₂.T) ^ cH ≤ (g.β * sc.T) ^ (30 * cH) := by
        rw [hT₂, pow_mul]
        apply pow_le_pow_left₀ (mul_nonneg (by linarith) (pow_nonneg (by linarith) _))
        have : g.β ≤ g.β ^ 30 := le_self_pow₀ h_step_10953 (by norm_num)
        calc g.β * sc.T ^ 30 ≤ g.β ^ 30 * sc.T ^ 30 :=
              mul_le_mul_of_nonneg_right this (pow_nonneg (by linarith) _)
          _ = (g.β * sc.T) ^ 30 := (mul_pow g.β sc.T 30).symm
      have hA : sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ (30 * cH) :=
        mul_le_mul_of_nonneg_left h_step_12011 (by linarith)
      push_cast at hb2
      exact aux_le_lem_9729 hB h_step_29079 h_step_1785 h_step_55916 hj hc hA (h.side α) hb2
    · rw [hT₂]
      have hle : auxDef_6767 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) sc.n (q α) (j.1 + 1) ≤ q α := by
        have hpos : 0 < aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) := by exact_mod_cast (lt_of_lt_of_le one_pos h_step_1785)
        have : 1 ≤ aux_sym_3226 (aux_sym_1974 p.1) (auxDef_9944 g sc.T) ^ (j.1 + 1) := Nat.one_le_pow _ _ hpos
        exact (Nat.le_mul_of_pos_right _ this).trans hb1
      exact log_le_lem_99 aux_sym_6653 hle (h_step_7959 α) aux_sym_9572
  · have h_step_44386 : (10 : ℝ) ^ 20 ≤ sc.T := by
      have : (100 : ℝ) ^ 10 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_left₀ (by norm_num) h_step_21815 10
      norm_num at this ⊢
      linarith
    have hdr : (Module.finrank ℚ L : ℝ) ≤ sc.T ^ ((1 : ℝ) / 10) := by
      have hc0 : (0 : ℝ) ≤ w.aux_sym_9065 := by linarith
      have h1 : w.aux_sym_9065 = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := by
        have := Real.pow_rpow_inv_natCast hc0 (n := 10) (by norm_num)
        rw [Nat.cast_ofNat] at this
        rw [one_div]; exact this.symm
      rw [← hcf]
      calc (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := hdc
        _ = (w.aux_sym_9065 ^ 10) ^ ((1 : ℝ) / 10) := h1
        _ ≤ sc.T ^ ((1 : ℝ) / 10) := Real.rpow_le_rpow (pow_nonneg hc0 _) aux_sym_10160 (by norm_num)
    rw [h_step_45301, hcf]
    exact h.finrank_card_le_lem_4 h_step_44386 hdr hn
  · rw [h_step_45301]; exact h_step_53920

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896.MeasureGaloisNs156
