module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldLe328
public import Proofs.Measure.MeasureGaloisNumberFieldLe386
public import Proofs.Measure.MeasurableMeasureIntegralEq50
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_nnreal_le_lem_5 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (aux_sym_5427 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : aux_sym_360 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (aux_sym_4014 : ν → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (aux_sym_3172 : ℝ) (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172)
      (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω),
      AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W →
    ∀ (aux_sym_7144 : aux_sym_788), aux_sym_7144.Is (fun o α => W α o) → ∀ t : κ → ℝ≥0, (∀ α, t α ≤ 1) →
      aux_sym_2804 (aux_sym_7144.top (w.A.res p.1.P)) ≤ aux_sym_5427 ^ 2 ∧ aux_sym_2804 (nnrealDef_53 w p X pos t) ≤ aux_sym_5427 ∧
        100 * sc.e * (3 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) ≤ sc.T ^ (-10 : ℤ) ∧
        Fintype.card κ * (2 * aux_sym_2300 (sc.τ / 4) sc.T) * (2 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) ≤ sc.T ^ (-10 : ℤ) := by
  refine ⟨1000, ?_⟩
  intro c hc cF hcF w sc g aux_sym_5427 σ p κ _ _ K ν _ _ aux_sym_4014 _ a aux_sym_3172 Λ X pos ω _ W hG aux_sym_7144 h_step_41714 t ht
  have h_step_30095 : (100 : ℝ) ≤ aux_sym_5427 := K.fld_1559
  have aux_sym_4786 : (0 : ℝ) < aux_sym_5427 := by linarith
  have h_step_55822 : (1 : ℝ) ≤ aux_sym_5427 := by linarith
  have h_step_54640 : sc.T = aux_sym_5427 ^ 30 := K.T_eq
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41466 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hκ : (Fintype.card κ : ℝ) ≤ aux_sym_5427 := K.card
  have he0 : 0 < sc.e := sc.aux_sym_1729
  have he : sc.e ≤ (sc.T ^ 1000)⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := K.aux_sym_7415.1.1.1
    have h2 : sc.T ^ 1000 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
    exact h1.trans (inv_anti₀ (by positivity) h2)
  have h_step_19903 : (100 : ℝ) ^ 26 ≤ aux_sym_5427 ^ 26 := pow_le_pow_left₀ (by norm_num) h_step_30095 26
  have hx : 400 * aux_sym_5427 ^ 4 ≤ sc.T := by
    rw [h_step_54640]
    have h4 : 0 ≤ aux_sym_5427 ^ 4 := by positivity
    have h_step_19554 : (400 : ℝ) ≤ aux_sym_5427 ^ 26 := le_trans (by norm_num) h_step_19903
    calc 400 * aux_sym_5427 ^ 4 ≤ aux_sym_5427 ^ 26 * aux_sym_5427 ^ 4 := mul_le_mul_of_nonneg_right h_step_19554 h4
      _ = aux_sym_5427 ^ 30 := by ring
  have h23 : aux_sym_5427 ^ 2 ≤ aux_sym_5427 ^ 3 := pow_le_pow_right₀ h_step_55822 (by norm_num)
  have aux_sym_4030 : aux_sym_5427 ^ 3 ≤ aux_sym_5427 ^ 4 := pow_le_pow_right₀ h_step_55822 (by norm_num)
  have h_step_55222 : sc.T ^ (-10 : ℤ) = (sc.T ^ 10)⁻¹ := by
    rw [zpow_neg]; norm_cast
  have h_step_47183 : (sc.T ^ 1000)⁻¹ * sc.T ≤ (sc.T ^ 10)⁻¹ := by
    have h_step_24212 : (sc.T ^ 1000)⁻¹ * sc.T = (sc.T ^ 999)⁻¹ := by
      rw [show sc.T ^ 1000 = sc.T ^ 999 * sc.T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ h_step_41466.ne',
        mul_one]
    rw [h_step_24212]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))
  have hk : Setoid.ker (fun o α => W α o) = aux_sym_7144.aux_sym_353 := h_step_41714
  have htop : aux_sym_7144.top (w.A.res p.1.P) = aux_sym_9505 (w.A.res p.1.P) (fun o α => W α o) := by
    rw [aux_sym_788.top, aux_sym_9505, hk]
  have hH : aux_sym_2804 (aux_sym_9505 (w.A.res p.1.P) (fun o α => W α o)) ^ 2 = H (fun o α => W α o) := aux_eq_lem_12804 h_step_41714.aux_decl_367
  have hcard : Real.log (Fintype.card (κ → aux_sym_8728 w.D ω)) =
      Fintype.card κ * (Fintype.card w.D * Real.log ω) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Nat.cast_pow, Nat.cast_pow, Real.log_pow,
      Real.log_pow]
  have he1 : sc.e ≤ 1 := sc.aux_sym_2272.trans (by rw [div_le_one h_step_41466]; exact aux_sym_9572)
  have hτ1 : sc.τ ≤ 1 := by
    have hq : sc.e / sc.T ≤ 1 := by rw [div_le_one h_step_41466]; linarith
    exact sc.fld_2523.trans (pow_le_one₀ (div_nonneg he0.le h_step_41466.le) hq)
  have h_step_23090 : (Fintype.card w.D : ℝ) * Real.log ω ≤ aux_sym_5427 ∨ Fintype.card κ = 0 := by
    rcases isEmpty_or_nonempty κ with h_step_19575 | ⟨⟨α⟩⟩
    · exact Or.inr Fintype.card_eq_zero
    · left
      have hs := hG.side α
      have hQ := (hG.fld_97.2 (pos α)).2.2
      have h_step_39489 : (1 : ℝ) ≤ ω := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne ω)
      rcases Nat.eq_zero_or_pos (Fintype.card w.D) with hd | hd
      · rw [hd]; simp only [Nat.cast_zero, zero_mul]; exact aux_sym_4786.le
      · have aux_sym_1538 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast hd
        have h_step_17208 : (0 : ℝ) ≤ aux_sym_4014 (pos α) := Nat.cast_nonneg _
        have h_step_48426 : (ω : ℝ) ≤ aux_sym_4014 (pos α) := by
          have aux_sym_7635 := mul_le_mul_of_nonneg_right aux_sym_1538 (show (0 : ℝ) ≤ ω by linarith)
          have aux_sym_4725 := mul_le_mul_of_nonneg_right hτ1 h_step_17208
          linarith
        calc (Fintype.card w.D : ℝ) * Real.log ω ≤ Fintype.card w.D * Real.log (aux_sym_4014 (pos α)) :=
              mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) h_step_48426) (Nat.cast_nonneg _)
          _ ≤ aux_sym_5427 := hQ
  have h_step_36649 : aux_sym_2804 (aux_sym_7144.top (w.A.res p.1.P)) ^ 2 ≤ aux_sym_5427 ^ 2 := by
    rw [htop, hH]
    refine (aux_sym_9833.log_card_le_lem_38 h_step_41714.aux_decl_367).trans ?_
    rw [hcard]
    rcases h_step_23090 with h | h
    · calc (Fintype.card κ : ℝ) * (Fintype.card w.D * Real.log ω) ≤ aux_sym_5427 * aux_sym_5427 :=
            mul_le_mul hκ h (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)) aux_sym_4786.le
        _ = aux_sym_5427 ^ 2 := by ring
    · rw [h, Nat.cast_zero, zero_mul]; positivity
  have aux_sym_1930 := aux_sym_6881 (aux_sym_7144.top (w.A.res p.1.P))
  have hTop : aux_sym_2804 (aux_sym_7144.top (w.A.res p.1.P)) ≤ aux_sym_5427 := by nlinarith
  have hA2 := AuxNs5384.ring_hom_log_le_of_nnreal_lem w p X hG.aux_sym_3607 pos hG.inj t ht
  have hR := AuxNs5384.ring_hom_log_le_of_alg_hom_lem_2 K
  have h_step_25448 : aux_sym_2804 (nnrealDef_53 w p X pos t) ^ 2 ≤ aux_sym_5427 ^ 2 := by
    refine hA2.trans ?_
    calc (Fintype.card κ : ℝ) * Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ aux_sym_5427 * aux_sym_5427 :=
          mul_le_mul hκ hR (Real.log_natCast_nonneg _) aux_sym_4786.le
      _ = aux_sym_5427 ^ 2 := by ring
  have hm0 := aux_sym_6881 (nnrealDef_53 w p X pos t)
  have hA : aux_sym_2804 (nnrealDef_53 w p X pos t) ≤ aux_sym_5427 := by nlinarith
  have hf : aux_sym_2300 (sc.τ / 4) sc.T ≤ 2 * sc.e / sc.T :=
    aux_le_lem_6175 h_step_49552 he0 sc.aux_sym_2272 (by linarith [sc.aux_sym_3445]) (by linarith [sc.fld_2523, sc.aux_sym_3445])
  have hf' : aux_sym_2300 (sc.τ / 4) sc.T ≤ 2 * sc.e := hf.trans (div_le_self (by linarith) aux_sym_9572)
  have aux_sym_706 : 0 ≤ aux_sym_2300 (sc.τ / 4) sc.T := Real.sqrt_nonneg _
  refine ⟨hTop.trans (by nlinarith), hA, ?_, ?_⟩
  · rw [h_step_55222]
    calc 100 * sc.e * (3 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2) ≤ sc.e * (400 * aux_sym_5427 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_step_47183
  · rw [h_step_55222]
    have a1 : (Fintype.card κ : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) ≤ aux_sym_5427 * (4 * sc.e) :=
      mul_le_mul hκ (by linarith) (by linarith) aux_sym_4786.le
    calc (Fintype.card κ : ℝ) * (2 * aux_sym_2300 (sc.τ / 4) sc.T) * (2 * aux_sym_5427 ^ 3 + aux_sym_5427 ^ 2)
        ≤ aux_sym_5427 * (4 * sc.e) * (3 * aux_sym_5427 ^ 3) :=
          mul_le_mul a1 (by linarith) (by positivity) (mul_nonneg aux_sym_4786.le (by linarith))
      _ ≤ sc.e * (400 * aux_sym_5427 ^ 4) := by nlinarith
      _ ≤ (sc.T ^ 1000)⁻¹ * sc.T := mul_le_mul he hx (by positivity) (by positivity)
      _ ≤ _ := h_step_47183

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830
