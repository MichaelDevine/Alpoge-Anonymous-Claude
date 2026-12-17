module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberFieldLe111
public import Proofs.Measure.MeasureGaloisNumberFieldLe49
public import Proofs.Measure.MeasureGaloisNumberFieldLe293

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_exp_eq_zero_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ δ : ℝ,
    (∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r δ (E.aux_sym_8338 F.v) →
      F.γ - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤ E.S.b F.aux_sym_594 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535))) →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : AuxNs4072 L) (X : aux_sym_1797 → aux_sym_8728 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.aux_sym_7328 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_32 i)) →
      E.AuxNs2627 m (E.aux_sym_8338 v) q → E.AuxNs2658 m r δ (E.aux_sym_8338 v) → E.AuxNs421 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.auxDef_5233 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 v) q X) (E.S.aux_sym_344 (E.finsetDef_11 σ r X)) := by
  intro k
  obtain ⟨cS, hS⟩ := MeasureGaloisNs132.exp_le_lem_332 (L := L)
  obtain ⟨aux_sym_3979, hM⟩ := MeasureGaloisNs213.aux_eq_zero_lem_1768 (L := L) k
  refine ⟨max (max cS aux_sym_3979) 1, fun E hE δ hF m m' r q _ σ α τ i v X hm1 hmm' h_step_33433 h_step_18502 h_step_30698 hi h_step_35766 h_step_2280 h_step_22632 h_step_18328 h_step_10758
    h_step_42465 h_step_20527 h_step_51779 h_step_52402 h_step_4337 hX => ?_⟩
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos aux_sym_1266
  have h_step_36235 := E.aux_sym_7415.1.2
  have h_step_10953 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_36235.2.2.1
  have h_step_45916 : (0 : ℝ) ≤ E.g.β := le_trans zero_le_one h_step_10953
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  ·
    have h0 : E.finsetDef_11 σ 0 X = 0 := by simp [AuxNs3964.finsetDef_11]
    rw [h0, Finset.sum_range_zero, mul_zero, zero_sub]
    simp only [AuxNs2966.aux_sym_344, AuxNs2966.b, aux_sym_9762.aux_lem_1131, aux_sym_9762.aux_eq_zero_lem_492]
    have : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg h_step_45916 (inv_nonneg.mpr (pow_nonneg h_step_1054.le k))
    linarith
  obtain ⟨S, hP, h_step_11329, hr, h_step_27023, h_step_27604, h_step_37854, h_step_32257, h_step_7165, hAU, h_step_16336, h_step_17338, hUle, h_step_11678, h_step_6233, htop, h_step_32547⟩ :=
    hS E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) m m' r q hm1 hmm' hr1 h_step_33433 h_step_18502 h_step_30698
      h_step_20527.2.2.2.2 h_step_52402 h_step_4337
  obtain ⟨Lt, h_step_44441⟩ := MeasureGaloisNs86.aux_lem_20899 S h_step_27023 X hX
  let F : E.AuxNs1635 :=
    { m := m, m' := m', r := r, σ := σ, α := α, τ := τ, i := i, v := v, S := S, X := Lt, fld_1701 := hm1,
      aux_sym_2600 := hmm', r_le := h_step_33433, fld_2145 := h_step_18502, fld_2649 := h_step_30698, aux_sym_5094 := hi, fld_670 := h_step_35766, fld_1136 := h_step_2280,
      fld_2615 := h_step_22632, fld_223 := h_step_18328, aux_sym_2839 := h_step_10758, aux_sym_5068 := h_step_42465, aux_sym_5281 := hP, fld_537 := h_step_11329, r_eq := hr,
      aux_sym_10919 := ⟨h_step_20527.1, h_step_20527.2.1, h_step_20527.2.2.1, h_step_20527.2.2.2.1, h_step_37854⟩,
      fld_2063 := ⟨h_step_20527.1, h_step_20527.2.1, h_step_20527.2.2.1, h_step_20527.2.2.2.1, h_step_32257⟩,
      adm := h_step_7165, fld_755 := hAU, side := h_step_16336, fld_1125 := h_step_17338, aux_sym_2393 := hUle, aux_sym_9825 := h_step_11678, fld_2561 := h_step_6233,
      top_le := htop, fld_1643 := h_step_32547 }
  have h_step_34781 := hF F h_step_51779
  have h_step_51372 : AuxNs2909 Lt.aux_sym_1535 := (aux_sym_3104.mp Lt.aux_sym_4795).1
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : ((Fintype.card E.w.D : ℕ) : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card E.w.D)).le
    have hP2 : (2 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by
      have h5 := E.aux_sym_10850
      exact_mod_cast (by omega : 2 ≤ (E.p.1.P : ℕ))
    calc (Fintype.card E.w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card E.w.D := h2
      _ ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := pow_le_pow_left₀ (by norm_num) hP2 _
      _ ≤ E.Z := E.pow_le
  have hcR : 1 ≤ E.aux_sym_2847 := le_trans (le_max_right _ _) hE.1
  have hZT : E.Z ≤ E.sc.T := by
    have h := hE.2.1
    exact le_trans (le_self_pow₀ aux_sym_1266 (by omega)) h
  have h_step_19834 : E.sc.T ≤ E.sc.lo := by
    have h1 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) h_step_10953
    have h2 : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ E.aux_sym_2847 := le_self_pow₀ (by nlinarith) (by omega)
    exact h1.trans (h2.trans h_step_36235.2.2.2.1)
  have h_step_2954 : ((E.Υ : ℕ) : ℝ) = ((E.P : ℕ) : ℝ) ^ E.υ := by simp [AuxNs3964.Υ]
  have h_step_11548 : (1 : ℝ) ≤ E.sc.lo := aux_sym_9572.trans h_step_19834
  have h_step_18877 : (Fintype.card E.w.D : ℝ) ≤ (E.Υ : ℝ) := by
    rw [h_step_2954]
    calc (Fintype.card E.w.D : ℝ) ≤ E.sc.lo := hD.trans (hZT.trans h_step_19834)
      _ ≤ E.sc.lo ^ 2 := by nlinarith
      _ ≤ _ := E.fld_1571
  have h_step_42166 : (1 : ℝ) ≤ (E.Υ : ℝ) := by rw [h_step_2954]; exact h_step_11548.trans ((by nlinarith : E.sc.lo ≤ E.sc.lo ^ 2).trans E.fld_1571)
  have hpr : aux_sym_297 (fun o => E.w.algHomDef_175 1 X o ≠ E.w.algHomDef_175 1 Lt.aux_sym_1535 o) ≤ (E.Υ : ℝ)⁻¹ := by
    have aux_sym_2439 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h_step_26877 : (q : ℝ) ≤ S.Ω := by exact_mod_cast h_step_27023
    have h_step_16064 : (0 : ℝ) < S.Ω := lt_of_lt_of_le aux_sym_2439 h_step_26877
    have h_step_51285 : ((E.P : ℝ) ^ r) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast h_step_52402.2.1
    calc aux_sym_297 (fun o => E.w.algHomDef_175 1 X o ≠ E.w.algHomDef_175 1 Lt.aux_sym_1535 o)
        ≤ aux_sym_297 (fun o => ∃ j, (Lt.aux_sym_1535 o j).val ≠ (X o j).val) := by
          refine AuxNs325.aux_le_lem_3747 fun o ho => ?_
          by_contra hc
          push_neg at hc
          apply ho
          simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850]
          exact Finset.sum_congr rfl fun j _ => by rw [hc j]
      _ ≤ Fintype.card E.w.D * ((S.Ω : ℝ) - q) / S.Ω := h_step_44441
      _ ≤ Fintype.card E.w.D * ((E.P : ℝ) ^ r) / S.Ω := by
          gcongr
      _ ≤ (E.Υ : ℝ) * ((E.P : ℝ) ^ r) / ((E.P : ℝ) ^ r * (E.Υ : ℝ) ^ 2) := by
          have h_step_50477 : (0 : ℝ) < (E.P : ℝ) ^ r := by
            have : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
            positivity
          rw [div_le_div_iff₀ h_step_16064 (by positivity)]
          have := mul_le_mul h_step_18877 (h_step_51285.trans h_step_26877) (by positivity) (by linarith)
          nlinarith [this]
      _ = (E.Υ : ℝ)⁻¹ := by
          have h_step_50477 : (E.P : ℝ) ^ r ≠ 0 := pow_ne_zero _ (by exact_mod_cast (NeZero.ne _))
          have h_step_15745 : (E.Υ : ℝ) ≠ 0 := by linarith
          field_simp
  have aux_sym_4717 := hM E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) m r q S.Ω (E.aux_sym_8338 v) σ X Lt.aux_sym_1535
    h_step_20527 F.fld_2063 hX h_step_51372 (le_trans (by exact_mod_cast h_step_33433) h_step_18502) h_step_35766 h_step_2280 h_step_22632 hpr
  have h_step_45489 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
    have hk : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg h_step_1054.le k)
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_step_1054]
      linarith [E.aux_sym_5516]
    nlinarith
  have hab := (abs_le.mp aux_sym_4717).1
  have h_step_4118 : E.g.β * (2 * (E.Z ^ (k + 1))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_step_45489 h_step_45916
  change E.auxDef_5233 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ (k + 1))⁻¹ ≤
    E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_8338 v) S.Ω Lt.aux_sym_1535) (E.S.aux_sym_344 (E.finsetDef_11 σ r Lt.aux_sym_1535)) at h_step_34781
  linarith

end aux_sym_10207.AuxNs3964

end
