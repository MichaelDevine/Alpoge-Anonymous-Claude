module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureZmodDist35
public import Proofs.Measure.MeasureZmodPrimeLe36
public import Proofs.Measure.MeasureZmodDistLe32
public import Proofs.Metric.DistNnrealFinset18

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs115

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

private theorem aux_le_lem_8075 {G T a S Λ : ℝ} (hG : 100 ≤ G) (aux_sym_4786 : 0 ≤ T) (h_step_41943 : T ≤ G) (ha : 1 ≤ a)
    (hS0 : 0 < S) (hS : S ≤ 13 * G ^ 2 * a) (hΛ : (G * a) ^ 20 ≤ Λ) :
    (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S / a⁻¹)) / (1 / (8 * S * a ^ 2) * Λ) ≤ a⁻¹ := by
  have ha0 : 0 < a := by linarith
  have h_step_41509 : 0 < G := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2 * S / a⁻¹ = 2 * S * a := by rw [div_inv_eq_mul]
  rw [e1, div_le_iff₀ (by positivity)]
  have e2 : a⁻¹ * (1 / (8 * S * a ^ 2) * Λ) = Λ / (8 * S * a ^ 3) := by
    first
      | (field_simp; done)
      | (field_simp; ring)
  rw [e2, le_div_iff₀ (by positivity)]
  have aux_sym_7803 : (10 : ℝ) ^ 4 ≤ G ^ 2 := by nlinarith
  have h_step_13373 : (10 : ℝ) ^ 6 * G ≤ G ^ 4 := by nlinarith
  have aux_sym_4670 : 2000 * (T + 1) ≤ G ^ 4 := by nlinarith
  have hS2 : S * S ≤ (13 * G ^ 2 * a) * (13 * G ^ 2 * a) := mul_le_mul hS hS hS0.le (by positivity)
  have aux_sym_8664 : 1 ≤ a ^ 3 := one_le_pow₀ ha
  have hX : G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a) ≤ 10 ^ 6 * G ^ 4 * a ^ 3 := by
    have r1 : 2000 * S * (2 * S * a) = 4000 * a * (S * S) := by ring
    rw [r1]
    have h3 : 4000 * a * (S * S) ≤ 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) :=
      mul_le_mul_of_nonneg_left hS2 (by positivity)
    have r2 : 4000 * a * ((13 * G ^ 2 * a) * (13 * G ^ 2 * a)) = 676000 * (G ^ 4 * a ^ 3) := by ring
    have h4 : G ^ 4 ≤ G ^ 4 * a ^ 3 := le_mul_of_one_le_right (by positivity) aux_sym_8664
    have aux_sym_1252 : 10 ^ 6 * G ^ 4 * a ^ 3 = 10 ^ 6 * (G ^ 4 * a ^ 3) := by ring
    rw [aux_sym_1252]
    linarith
  have h_step_49188 : 8 * S * a ^ 3 ≤ 8 * (13 * G ^ 2 * a) * a ^ 3 := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ a ^ 3)
    linarith
  calc (G ^ 4 + 2000 * (T + 1) + 2000 * S * (2 * S * a)) * (8 * S * a ^ 3)
      ≤ (10 ^ 6 * G ^ 4 * a ^ 3) * (8 * (13 * G ^ 2 * a) * a ^ 3) :=
        mul_le_mul hX h_step_49188 (by positivity) (by positivity)
    _ = 104 * 10 ^ 6 * (G ^ 6 * a ^ 7) := by ring
    _ ≤ (G ^ 14 * a ^ 13) * (G ^ 6 * a ^ 7) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have h_step_24143 : (104 * 10 ^ 6 : ℝ) ≤ G ^ 14 :=
          le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 14)
        have h13 : G ^ 14 ≤ G ^ 14 * a ^ 13 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ ha)
        linarith
    _ = (G * a) ^ 20 := by ring
    _ ≤ Λ := hΛ

open Classical in
theorem zmod_prime_le_lem_5 (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      sc.ω.AuxNs6603 (sc.T ^ c₁)⁻¹ fun P => ∀ (h_step_7542 : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime],
        ∀ E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) →
          dist (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z)))
            ((w.core P).aux_decl_62 (aux_sym_4518 Finset.univ (Sum.elim
              (fun π => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.up π))
                  (fun ω => E (e.up π) ω + ((u : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo π) ω) ⊞₂
                zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e.lo π)) (E (e.lo π)))
              (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_9505 (w.core P).W' B')) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨c₀, hc₀⟩ := MeasureZmodNs54.zmod_prime_le_lem_4 (c₁ + 2)
  refine ⟨max c₀ (c₁ + 2), ?_⟩
  intro c hc w sc g hR h_step_26254 Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ aux_sym_4628 hCS J u hu B' Z hU
  have hc0 : c₀ ≤ c := le_trans (le_max_left _ _) hc
  have h_step_54076 : c₁ + 2 ≤ c := le_trans (le_max_right _ _) hc
  have hX : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) :=
    AuxNs207.aux_lem_24513 (aux_lem_29417 (Q := Q) (N := N)) _ hU
  obtain ⟨hA, hM⟩ := hc₀ c hc0 w sc g hR h_step_26254 e st m l L q₀ N Q aux_sym_4628 hCS J u hu _ hX
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4786 : 0 < sc.T := by linarith
  set a : ℝ := sc.T ^ (c₁ + 2) with h_step_6211
  have aux_sym_4153 : 1 ≤ a := one_le_pow₀ (by linarith)
  have ha0 : 0 < a := by linarith
  have h_step_6699 : 0 < a⁻¹ := inv_pos.mpr ha0
  have h_step_40076 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_4153
  have h_step_6070 : AuxNs2909 B' := hU.aux_decl_90
  have h_step_46249 : Loc B' := h_step_6070.1
  have h_step_14151 : H B' ≤ sc.T ^ 2 := by
    rw [AuxNs2909.H h_step_6070]
    have hcard : (Fintype.card (aux_sym_10207.aux_sym_5838.Box Q) : ℝ) = ∏ α, (Q α : ℝ) := by
      simp only [aux_sym_10207.aux_sym_5838.Box, Fintype.card_pi, ZMod.card, Nat.cast_prod]
    rw [hcard, Real.log_prod (fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α)))]
    have h1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_fld_21 α
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T := hCS.card_le.trans (by
      calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = sc.T := Real.rpow_one _)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    nlinarith
  have hF := aux_lem_15272 w h_step_46249 (N := sc.T) (e := a⁻¹) (by linarith) h_step_6699 h_step_40076 h_step_14151
  set S : ℝ := sc.G ^ 2 + 10 * sc.T ^ 2 / a⁻¹ + 2 with hS
  have aux_sym_2439 : 0 ≤ 10 * sc.T ^ 2 / a⁻¹ := by positivity
  have hS0 : 0 < S := by rw [hS]; positivity
  have h_step_49188 : sc.G ^ 2 + 2 * a⁻¹ ≤ S := by rw [hS]; linarith
  have h_step_43592 : 10 * sc.T ^ 2 / a⁻¹ + 2 * a⁻¹ ≤ S := by rw [hS]; nlinarith [sq_nonneg sc.G]
  have h_step_32488 : S ≤ 13 * sc.G ^ 2 * a := by
    rw [hS, div_inv_eq_mul]
    have aux_sym_10464 : sc.T ^ 2 ≤ sc.G ^ 2 := pow_le_pow_left₀ aux_sym_4786.le h_step_41943 2
    have aux_sym_7803 : 1 ≤ sc.G ^ 2 := by nlinarith
    have aux_sym_5336 : sc.T ^ 2 * a ≤ sc.G ^ 2 * a := mul_le_mul_of_nonneg_right aux_sym_10464 ha0.le
    have aux_sym_5555 : sc.G ^ 2 ≤ sc.G ^ 2 * a := le_mul_of_one_le_right (by positivity) aux_sym_4153
    have aux_sym_3657 : 1 ≤ sc.G ^ 2 * a := le_trans aux_sym_7803 aux_sym_5555
    nlinarith
  have M := w.dist_le_lem_364 hA hF (δ := a⁻¹) (S := S) (K := 1 / (8 * S * a ^ 2)) h_step_6699 h_step_49188 h_step_43592
    (by positivity) sc.ω
  have hsq : √(8 * S * (1 / (8 * S * a ^ 2))) = a⁻¹ := by
    have r : 8 * S * (1 / (8 * S * a ^ 2)) = a⁻¹ ^ 2 := by
      first
        | (field_simp; done)
        | (field_simp; ring)
    rw [r, Real.sqrt_sq h_step_6699.le]
  have hΛ : (sc.G * a) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_left₀ (mul_pos (by linarith) ha0).le ?_ 20) sc.fld_1990
    have he0 := sc.aux_sym_1729
    have aux_sym_7728 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h1 : sc.T ^ c ≤ sc.e⁻¹ := (le_inv_comm₀ he0 (by positivity)).1 aux_sym_7728
    have h2 : a ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) h_step_54076
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (h2.trans h1) (by linarith)
  have h_step_29987 := aux_le_lem_8075 (G := sc.G) (T := sc.T) (S := S) (Λ := sc.ω.Λ) (a := a) (by linarith) aux_sym_4786.le h_step_41943
    aux_sym_4153 hS0 h_step_32488 hΛ
  have h_step_24143 : 14 * a⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    have h_step_13241 : 0 < sc.T ^ c₁ := by positivity
    have h_step_22780 : a = sc.T ^ c₁ * sc.T ^ 2 := by rw [h_step_6211, pow_add]
    have h_step_42261 : (14 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have k : 14 * sc.T ^ c₁ ≤ a := by rw [h_step_22780]; nlinarith
    calc 14 * a⁻¹ = 14 / a := by ring
      _ ≤ 14 / (14 * sc.T ^ c₁) := div_le_div_of_nonneg_left (by norm_num) (by positivity) k
      _ = (sc.T ^ c₁)⁻¹ := div_mul_cancel_left₀ (by norm_num) _
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM M) (by linarith) ?_
  rintro P - ⟨h1, h2⟩ h_step_7542 h_step_34820 E hE
  rw [aux_eq_lem_6944 P h_step_46249, hsq] at h2
  have hY : (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z) =
      (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
        aux_sym_9505 w.A.toAuxStruct53 B' := by
    show (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
      (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B' = _
    rw [one_smul]
  rw [hY, (w.core P).aux_eq_lem_1073, (w.core P).aux_eq_lem_12468 h_step_46249]
  refine (dist_triangle _ _ _).trans (le_trans (add_le_add h2 ((dist_lem_19 _ _ _ _).trans
    (add_le_add (h1 h_step_7542 E hE) (dist_self _).le))) ?_)
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs115
