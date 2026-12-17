module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodDistNeZero
public import Proofs.Measure.MeasurableMeasureAlgHom
public import Proofs.Measure.MeasurableMeasureZmod47
public import Proofs.Measure.MeasureZmodNnreal24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs4137

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem log_nnreal_ne_zero_lem_8 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Unit Empty σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_6129 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
               (fun o => zmodDef_292 (B' o) (Z o))) (aux_sym_9505 w.A.toAuxStruct53 B') ≤ (sc.T ^ c₁)⁻¹ + 50 * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨aux_sym_3954, hW⟩ := zmod_log_ne_zero_lem hS (c₁ + 2)
  obtain ⟨aux_sym_6769, hC⟩ := zmod_prime_le_lem_3 hS (c₁ + 1)
  refine ⟨max aux_sym_3954 aux_sym_6769, fun c hc w sc g hR hG σ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_step_26770 J k ν hν hk h_step_33949 h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_10233 => ?_⟩
  have hP := hW c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_step_26770 J ν hν hk h_step_33949 h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_10233
  have hcard : (Fintype.card σ : ℝ) ≤ 2 := by
    have h2 : Fintype.card σ = 2 := by
      rw [← Fintype.card_congr e]
      simp
    rw [h2]
    norm_num
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.aux_sym_8688
  have aux_sym_4786 : 0 < sc.T := by linarith
  have hδ : 0 ≤ ((sc.T ^ (c₁ + 2))⁻¹ + 40 / (σ' : ℝ)) * √(∑ α, Real.log (Q α)) := by positivity
  have h1 := hC c (le_of_max_le_right hc) w sc g hR hG m l L q₀ N Q hCS.prime hCS.aux_sym_8688 hCS.aux_sym_6851
    hCS.aux_sym_8665 hCS.depth hCS.aux_sym_3267 hCS.fld_374 hCS.log_fld_21 hCS.fld_981 hcard B' Z h_step_10233 _ _ hδ hP
  refine h1.trans ?_
  have hθ : √(∑ α, Real.log (Q α)) ≤ sc.T := by
    have hs1 : ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hCS.log_fld_21 α
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
    have aux_sym_4074 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by nlinarith
    calc √(∑ α, Real.log (Q α)) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt aux_sym_4074
      _ = sc.T := Real.sqrt_sq aux_sym_4786.le
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  have e2 : (sc.T ^ (c₁ + 2))⁻¹ = a * sc.T⁻¹ * sc.T⁻¹ := by
    rw [show c₁ + 2 = c₁ + 1 + 1 by ring, pow_succ, pow_succ, mul_inv, mul_inv]
  rw [e1, e2]
  have hTi : sc.T⁻¹ * 2 ≤ 1 := by rw [inv_mul_le_iff₀ aux_sym_4786]; linarith
  have hx : a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ := by
    calc a * sc.T⁻¹ * sc.T⁻¹ * √(∑ α, Real.log (Q α)) ≤ a * sc.T⁻¹ * sc.T⁻¹ * sc.T :=
          mul_le_mul_of_nonneg_left hθ (by positivity)
      _ = a * sc.T⁻¹ := by field_simp
  have h_step_41279 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have hy : 40 / (σ' : ℝ) * √(∑ α, Real.log (Q α)) ≤ 50 * √(∑ α, Real.log (Q α)) / σ' := by
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ h_step_41279.le
    nlinarith [Real.sqrt_nonneg (∑ α, Real.log (Q α))]
  have h_step_30231 := mul_le_mul_of_nonneg_left hTi ha0.le
  nlinarith

end aux_sym_10207.AuxNs124.AuxNs4137

namespace aux_sym_10207.AuxNs124

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838

theorem log_nnreal_ne_zero_lem_10 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ) (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ v, (|ν v| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, AuxNs207.auxDef_4804 ν (s, 1) → (|s| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_6129 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y
               (fun o => zmodDef_292 (B' o) (Z o))) (aux_sym_9505 w.A.toAuxStruct53 B') ≤
        (sc.T ^ c₁)⁻¹ + 100 * Fintype.card σ * √(∑ α, Real.log (Q α)) / σ' := by
  obtain ⟨cS, hSp⟩ := AuxNs4137.log_nnreal_ne_zero_lem hS (c₁ + 1)
  obtain ⟨aux_sym_6792, hPl⟩ := AuxNs4137.log_nnreal_ne_zero_lem_8 hS (c₁ + 1)
  refine ⟨max cS aux_sym_6792, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hst hhi h_step_26770 J k ν hν hk h_step_33949 h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_10233 => ?_⟩
  refine (hSp c (le_of_max_le_left hc) w sc g hR hG e st m l L q₀ N Q H hCS lo hi hst hhi h_step_26770 J ν hν hk h_step_33949 h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 B' Z h_step_10233).trans ?_
  refine (add_le_add (add_le_add (Finset.sum_le_sum fun π _ =>
    hPl c (le_of_max_le_right hc) w sc g hR hG AuxNs4137.auxDef_8470 (fun i => st (AuxNs4137.auxDef_1851 e π i)) m l
      L q₀ (fun i => N (AuxNs4137.auxDef_1851 e π i)) (fun i => Q (AuxNs4137.auxDef_1851 e π i)) H
      (AuxNs4137.of_nnreal_lem_155 e hCS π) lo hi (fun _ j μ h => hst _ j μ h) hhi h_step_26770
      (fun i => J (AuxNs4137.auxDef_1851 e π i)) ν hν hk h_step_33949 h_step_11153 σ' hσ h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs h_step_53213 _ _
      (AuxNs4137.aux_lem_33160 e h_step_10233 π)) le_rfl) le_rfl).trans ?_
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hCS.prime.two_le) hCS.aux_sym_8688
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_41279 : (0 : ℝ) < σ' := by
    have : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ
    linarith
  have aux_sym_5417 : ∀ α, 0 ≤ Real.log (Q α) := fun α =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q α)))
  set θ := √(∑ α, Real.log (Q α)) with h_step_34178
  have hθπ : ∀ π, √(∑ i, Real.log (Q (AuxNs4137.auxDef_1851 e π i))) ≤ θ := fun π => by
    apply Real.sqrt_le_sqrt
    have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun α => Real.log (Q α))
      (Finset.subset_univ (Finset.univ.map ⟨_, AuxNs4137.aux_injective_lem_196 e π⟩)) fun α _ _ => aux_sym_5417 α
    rw [Finset.sum_map] at h
    simpa using h
  have hsum : ∑ π, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * √(∑ i, Real.log (Q (AuxNs4137.auxDef_1851 e π i))) / (σ' : ℝ)) ≤
      Fintype.card Pl * ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / σ') := by
    calc _ ≤ ∑ h_step_23829 : Pl, ((sc.T ^ (c₁ + 1))⁻¹ + 50 * θ / (σ' : ℝ)) := Finset.sum_le_sum fun π _ => by
            gcongr
            exact hθπ π
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_trans (add_le_add (add_le_add hsum le_rfl) le_rfl) ?_
  have h_step_2206 : (Fintype.card Pl : ℝ) * 2 + Fintype.card h_step_43816 = Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast h
  have h_step_52940 : (Fintype.card σ : ℝ) ≤ sc.T := by
    refine hCS.card_le.trans ?_
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_35522 : (0 : ℝ) ≤ Fintype.card h_step_43816 := Nat.cast_nonneg _
  set a := (sc.T ^ c₁)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have e1 : (sc.T ^ (c₁ + 1))⁻¹ = a * sc.T⁻¹ := by rw [pow_succ, mul_inv]
  rw [e1]
  have h_step_44540 : ((Fintype.card Pl : ℝ) + 1) * sc.T⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one aux_sym_4786]
    linarith
  set u := θ / (σ' : ℝ) with hu
  have hu0 : 0 ≤ u := by positivity
  have d1 : 50 * θ / (σ' : ℝ) = 50 * u := by rw [hu, mul_div_assoc]
  have d2 : 60 * (Fintype.card σ : ℝ) * θ / σ' = 60 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  have d3 : 100 * (Fintype.card σ : ℝ) * θ / σ' = 100 * Fintype.card σ * u := by rw [hu, mul_div_assoc]
  rw [d1, d2, d3]
  have aux_sym_5336 := mul_le_mul_of_nonneg_left h_step_44540 ha0.le
  have aux_sym_5555 : (Fintype.card Pl : ℝ) * 2 * u ≤ Fintype.card σ * u :=
    mul_le_mul_of_nonneg_right (by linarith) hu0
  nlinarith

end aux_sym_10207.AuxNs124
