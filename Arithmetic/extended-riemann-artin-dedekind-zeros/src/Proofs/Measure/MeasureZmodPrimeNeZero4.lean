module

public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodPrime115
public import Proofs.Measure.MeasureZmodPrime56
public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureIntegrableIntegralEq53
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.Measure.MeasureZmodLogLe5
public import Proofs.Metric.DistSqrtNnrealLe
public import Proofs.Measure.MeasurableMeasureIntegrableLe53
public import Proofs.Matrix.MatrixLogNnreal
public import Proofs.ZMod.ZmodLogFinsetNe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs124.MeasureZmodNs128
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530 aux_sym_9833.ZmodPrimeNs6
set_option maxHeartbeats 800000 in
open Classical in
theorem zmod_dist_ne_zero_lem_4 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo →
      4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ v : ℤ, (v = 0 ∨ v = 1) → (∀ u, ν u ≠ v) → s ≠ v →
    ∀ (D : aux_sym_10033.AuxStruct29 w.A.M (k + 1)) (δ : ℝ), 0 ≤ δ →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ δ) →
      dist (D.z (Fin.last k)) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B'))) ≤ δ →
      sc.ω.AuxNs6603 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 2) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun u => ((MeasureZmodNs78.aux_decl_114 ν v u : ℤ) : ZMod (P : ℕ))) ∧
        (∀ u, ((MeasureZmodNs78.aux_decl_114 ν v u : ℤ) : ZMod (P : ℕ)) ≠ ((s : ℤ) : ZMod (P : ℕ))) ∧
        ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F,
          (∀ u, z (auxDef_5004 P (MeasureZmodNs78.aux_decl_114 ν v) u) = w.A.auxDef_6224 P (D.z u)) →
          k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st + lo * nnrealSumDef_16 e sc.n st - 2 * Fintype.card Pl -
              ((((k + 1) * δ + k * σ' * (sc.T ^ c₁)⁻¹ +
                    lo * (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹)) *
                  √(nnrealSumDef_5 sc.n st + Fintype.card σ)) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                    (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
                    √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹))) ≤
            aux_sym_6129 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P (MeasureZmodNs78.aux_decl_114 ν v))) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
              (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))) := by
  obtain ⟨aux_sym_9065, hL⟩ := MeasureZmodNs88.zmod_prime_le_lem_6 hS (c₁ + 1)
  obtain ⟨aux_sym_2847, hR⟩ := MeasureZmodNs62.zmod_prime_eq_zero_lem hS (c₁ + 1)
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs4.log_nnreal_le_lem_35 hS c₁
  obtain ⟨h_step_24890, hU⟩ := MeasureIntegrableNs4.nnreal_eq_zero_lem_11
  refine ⟨aux_sym_9065 + aux_sym_2847 + cN + h_step_24890 + 20, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp hhi hlh
    aux_sym_8064 h_step_34109 aux_sym_3898 Θ hΘ J k ν h_step_30667 aux_sym_9068 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_16452 h_step_42742 B' Z h_step_10233 s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750 D δ hδ hD h_step_19176
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41943 := sc.aux_sym_10381
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have aux_sym_3785 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have hε'0 : (0 : ℝ) ≤ (sc.T ^ (c₁ + 1))⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have hTi : sc.T⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ aux_sym_4786 (by norm_num)]
    linarith
  have hε2 : 2 * (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    rw [pow_succ, mul_inv]
    have := mul_le_mul_of_nonneg_left hTi hε0
    linarith
  have h_step_215 : (sc.T ^ (c₁ + 1))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by linarith
  have h_step_7337 : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := h_step_215.trans aux_sym_3785
  have hR' := h_step_5876
  unfold AuxNs1240 aux_sym_4585 at hR'
  obtain ⟨⟨-, -⟩, -, -, h_step_49283, -, -, -, -, h_step_33477⟩ := hR'
  have h_step_45916 := g.fld_2271
  have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_10953 : 1 < g.β := by linarith
  have h_step_49552 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h_step_42454 : (k : ℝ) ≤ sc.T := h_step_33949.trans h_step_49552
  have h_step_12348 : (Fintype.card σ : ℝ) ≤ sc.T := h_step_10179.card_le.trans h_step_49552
  have aux_sym_6142 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_step_41279 : (0 : ℝ) ≤ σ' := σ'.2
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_11548 : (1 : ℝ) ≤ lo := le_trans h_step_14561 h_step_41347
  have h_step_54627 : (0 : ℝ) ≤ lo := by linarith
  have h_step_5248 : (0 : ℝ) ≤ hi := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_step_47152
  have h_step_54353 : 0 ≤ X := mul_nonneg (mul_nonneg h_step_41279 (by linarith)) aux_sym_4786.le
  have h_step_1663 : sc.T ^ 2 ≤ X := by
    have : sc.T * sc.T ≤ X := by
      rw [h_step_47152]
      exact mul_le_mul_of_nonneg_right (by nlinarith only [h_step_14561, h_step_41943, aux_sym_4786]) aux_sym_4786.le
    linarith only [this]
  have h_step_3801 : (σ' : ℝ) * sc.T ≤ X := by
    have : (σ' : ℝ) * 1 ≤ σ' * sc.G := mul_le_mul_of_nonneg_left (by linarith) h_step_41279
    rw [h_step_47152]
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) aux_sym_4786.le
  have hX1 : (1 : ℝ) ≤ X := by nlinarith only [h_step_1663, aux_sym_9572]
  have h_step_31342 : (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X ^ 3 := by
    have h1 : sc.T ^ 4 ≤ X ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h_step_1663 2
      rwa [← pow_mul] at this
    calc (σ' : ℝ) * sc.T * sc.T ^ 4 ≤ X * X ^ 2 := mul_le_mul h_step_3801 h1 (by positivity) h_step_54353
      _ = X ^ 3 := by ring
  have h_step_6656 := h_step_10179.aux_sym_6723
  have h_step_46413 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hΛ := sc.ω.fld_258
  have aux_sym_10702 := ZmodLogNs5.log_lem_3 sc.ω ν h_step_30667 h_step_6656 h_step_11153 s h_step_53213 h_step_6090 v aux_sym_6589 h_step_15461 aux_sym_4750
  have h_step_42604 : ∀ α, Real.log (Q α) ≤ min Θ sc.T := fun α =>
    le_min (hΘ α) ((h_step_10179.log_fld_21 α).trans (by linarith))
  have hM1 := hL c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J ν h_step_33949 h_step_11153 s h_step_53213 B' Z h_step_10233
  have hM2 := hR c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 aux_sym_8064 h_step_34109 aux_sym_3898 (min Θ sc.T) h_step_42604 B' Z h_step_10233 v aux_sym_6589
  obtain ⟨heq1, -⟩ := hU c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 B' Z h_step_10233 v aux_sym_6589 1
  simp only [one_smul] at heq1
  clear hL hR hU
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM1 hM2) aux_sym_10702) ?_ ?_
  · linarith
  rintro P h_step_32314 ⟨⟨m1, aux_sym_1112⟩, hinj, aux_sym_8036⟩
  refine ⟨hinj, aux_sym_8036, fun z hz => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have h_step_28053 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P h_step_32314).2
  have h_step_344 : sc.lo ≤ ((P : ℕ) : ℝ) := (sc.aux_sym_7862 P h_step_32314).1
  have h_step_41736 : ∀ A : ℝ, 0 ≤ A → 2 * A ≤ X ^ 3 → A ≤ ((P : ℕ) : ℝ) := by
    intro A hA h
    have h1 : (2 * A) ^ 2 ≤ (X ^ 3) ^ 2 := pow_le_pow_left₀ (by linarith) h 2
    have h2 : (X ^ 3) ^ 2 ≤ X ^ c := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hX1 (by omega)
    have h3 : sc.Y ^ 2 ≤ (2 * ((P : ℕ) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h4 := sc.aux_le_lem_5138
    nlinarith only [h1, h2, h3, h4, h_step_42742, hA, hP0]
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  have hUX : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs2909.comp h_step_10233 aux_lem_29417
  have h_step_31128 := sc.aux_sym_3445
  have hτ1 : sc.τ ≤ 1 := by
    have he := sc.aux_sym_1729
    have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le aux_sym_4786.le
    have h_step_48525 : 1 / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith
    have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one aux_sym_4786]; linarith [sc.aux_sym_2272]
    exact sc.fld_2523.trans (pow_le_one₀ h0 h1)
  have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * Q α := fun α => by
    have h_step_42554 := (J α).hat
    have h2 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 h_step_28053 _
    have h_step_33655 : 0 ≤ sc.Y ^ sc.n := le_trans (pow_nonneg hP0 _) h2
    push_cast
    linarith
  have hm : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h1 := hle α
    have aux_sym_2439 : (0 : ℝ) ≤ Q α := Nat.cast_nonneg _
    have h2 : sc.τ * Q α ≤ Q α := mul_le_of_le_one_left aux_sym_2439 hτ1
    exact_mod_cast h1.trans h2
  obtain ⟨E, h_step_50981, h_step_42209⟩ := zmod_le_lem_6 (X := fun α o => zmodDef_292 (B' o) (Z o) α) hUX hm
  have h_step_29080 : AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => zmodDef_292 (B' o) (Z o) α) := by
    refine ⟨h_step_50981, fun α => (h_step_42209 α).trans ?_⟩
    have aux_sym_2439 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    rw [div_le_iff₀ aux_sym_2439]
    exact hle α
  obtain ⟨hx, -, hy⟩ := m1 h_step_7542 E h_step_29080
  obtain ⟨ev, aux_sym_398, h_step_14986⟩ := aux_sym_1112 h_step_7542 E h_step_29080
  rw [heq1] at h_step_14986
  have hst : ∀ α, AuxNs5949 sc.n (st α) := fun α => by
    obtain ⟨h1, h2, h3, h4⟩ := h_step_10179.aux_sym_3831 α
    exact ⟨h1, h2, h3, fun j hj => h4 j (le_trans h_step_10179.depth hj)⟩
  have h_step_28023 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < hi + 1 := by
    intro α j μ aux_sym_8036
    obtain ⟨i, -, hi'⟩ := h_step_10179.supp α j μ aux_sym_8036
    simp only [aux_sym_6503.aux_sym_2084, Set.mem_Ioc] at hi'
    have aux_sym_4200 : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.fld_2681.le)
    have h1 : g.β * 1 ≤ g.β * Real.exp (i * g.η) := mul_le_mul_of_nonneg_left aux_sym_4200 h_step_45916.le
    exact ⟨by linarith [hi'.1], by linarith [(hsupp α j μ aux_sym_8036).2]⟩
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.aux_sym_1418
  have h_step_40752 : 1 ≤ Real.log sc.Y := by
    have h3 : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h_step_9506 : (3 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ (P : ℕ) by omega)
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ sc.Y by linarith)
    rwa [Real.log_exp] at this
  have h_step_29166 : (sc.n : ℝ) ≤ sc.T := by nlinarith only [sc.log_fld_46, h_step_40752, aux_sym_1930]
  have h_step_44299 : hi ≤ σ' * sc.T / 4 := by
    have := mul_le_mul_of_nonneg_right h_step_42454 h_step_41279
    linarith only [this, h_step_16452]
  have hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ) := by
    refine h_step_41736 _ (mul_nonneg (by positivity) h_step_5248) ?_
    have a1 : 16 * (sc.n : ℝ) ^ 2 ≤ 16 * sc.T ^ 2 := by nlinarith only [h_step_29166, aux_sym_1930]
    have a2 : 16 * (sc.n : ℝ) ^ 2 * (k + 2) ≤ 16 * sc.T ^ 2 * (3 * sc.T) :=
      mul_le_mul a1 (by linarith) (by linarith) (by positivity)
    have a3 := mul_le_mul a2 h_step_44299 h_step_5248 (mul_nonneg (by positivity) (by linarith))
    have aux_sym_7858 : 16 * sc.T ^ 2 * (3 * sc.T) * (σ' * sc.T / 4) = 12 * (σ' * sc.T ^ 4) := by ring
    have aux_sym_755 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T * (σ' * sc.T ^ 4) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 4 := by positivity
    nlinarith only [a3, aux_sym_7858, aux_sym_755, h5, h_step_31342, hT]
  have h_step_2964 : hi + 1 ≤ ((P : ℕ) : ℝ) := by
    have h1 : (32 : ℝ) ≤ 16 * (sc.n : ℝ) ^ 2 * (k + 2) := by
      nlinarith only [hn1, aux_sym_6142, mul_nonneg (sq_nonneg (sc.n : ℝ)) aux_sym_6142]
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_5248
    linarith
  have hsq : nnrealSumDef_5 sc.n st ≤ Fintype.card σ * m :=
    MeasureIntegrableNs4.card_le_of_nnreal_lem_3 h_step_10179.aux_sym_3831 h_step_10179.le_one (by linarith : (0 : ℝ) < lo) hsupp hhi
  have h_step_25893 : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast h_step_10179.depth) h_step_29166
  have h_step_39874 : nnrealSumDef_5 sc.n st ≤ sc.T ^ 2 := by
    have := mul_le_mul h_step_12348 h_step_25893 (Nat.cast_nonneg _) aux_sym_4786.le
    nlinarith only [this, hsq]
  have h_step_6634 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => h_step_10179.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T ^ 2 := by nlinarith only [h_step_12348, aux_sym_4786, hT]
  have haN : √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ 3 * sc.T := by
    calc √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) ≤ √((3 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_step_39874, h_step_6634, h_step_12348, aux_sym_9572])
      _ = 3 * sc.T := Real.sqrt_sq (by linarith)
  have h_step_26397 : √(2 * ∑ α, Real.log (Q α)) ≤ 2 * sc.T := by
    calc √(2 * ∑ α, Real.log (Q α)) ≤ √((2 * sc.T) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith only [h_step_6634, aux_sym_9572])
      _ = 2 * sc.T := Real.sqrt_sq (by linarith)
  have hnx : ∀ u, aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) ≤
      √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := by
    intro u
    rw [aux_sym_279.aux_eq_lem_7953]
    rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_44511
    · have hQs : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
      have h1 : (fun o => (aux_sym_352 B' Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
        funext o
        exact Subsingleton.elim _ _
      have h0 : (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z) = 0 := by
        show (AuxNs207.aux_sym_254 (fun V : Box Q × Box N => zmodDef_292 V.1 V.2) aux_lem_29417
            (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u))).Y (aux_sym_352 B' Z) ⊞₂
            (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => (aux_sym_352 B' Z o).1) = 0
        rw [h1, aux_eq_zero_lem_579, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]
        show AuxStruct302.auxDef_6884 _ _ = 0
        simp [AuxStruct302.auxDef_6884, aux_sym_4518, Finset.univ_eq_empty]
      rw [h0]
      simp [aux_sym_2804]
    · have h := (hN c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J (ν u) (h_step_11153 u) B' Z h_step_10233).2.1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_step_16070 : aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))) ≤
      √(nnrealSumDef_5 sc.n st + Fintype.card σ) := by
    rw [aux_sym_279.aux_eq_lem_7953]
    rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_44511
    · have h0 : (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)) = 0 := by
        show AuxStruct302.auxDef_6884 _ _ = 0
        simp [AuxStruct302.auxDef_6884, aux_sym_4518, Finset.univ_eq_empty]
      rw [h0]
      simp [aux_sym_2804]
    · have h := (hN c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J s h_step_53213 B' Z h_step_10233).1
      have hc1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by linarith))
  have h_step_22964 : aux_sym_2804 (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')))) ≤
      √(2 * ∑ α, Real.log (Q α)) := by
    rw [aux_sym_279.aux_eq_lem_7953]
    obtain ⟨-, -, h0, h1⟩ := hN c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J s h_step_53213 B' Z h_step_10233
    rcases aux_sym_6589 with rfl | rfl
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h0)
    · exact (le_abs_self _).trans (Real.abs_le_sqrt h1)
  clear hN
  have h_step_47700 : 0 ≤ √(10 * Real.log aux_sym_8064 / aux_sym_8064) := Real.sqrt_nonneg _
  have h_step_17836 : √(10 * Real.log aux_sym_8064 / aux_sym_8064) ≤ 4 := by
    have h_step_35628 : (0 : ℝ) < aux_sym_8064 := by linarith
    have h1 : Real.log aux_sym_8064 ≤ aux_sym_8064 := (Real.log_le_sub_one_of_pos h_step_35628).trans (by linarith)
    have h2 : 10 * Real.log aux_sym_8064 / aux_sym_8064 ≤ 4 ^ 2 := by
      rw [div_le_iff₀ h_step_35628]; nlinarith
    calc √(10 * Real.log aux_sym_8064 / aux_sym_8064) ≤ √(4 ^ 2) := Real.sqrt_le_sqrt h2
      _ = 4 := Real.sqrt_sq (by norm_num)
  have h_step_31842 : √(Fintype.card σ : ℝ) ≤ sc.T := by
    calc √(Fintype.card σ : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_step_12348, aux_sym_9572])
      _ = sc.T := Real.sqrt_sq aux_sym_4786.le
  have h_step_32294 : 0 ≤ √(Fintype.card σ : ℝ) * Θ := by
    rcases isEmpty_or_nonempty σ with h_step_44511 | h_step_44511
    · simp [Fintype.card_eq_zero]
    · obtain ⟨α⟩ := h_step_44511
      have hq : (1 : ℝ) ≤ Q α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (Q α))
      exact mul_nonneg (Real.sqrt_nonneg _) ((Real.log_nonneg hq).trans (hΘ α))
  have h_step_37006 : 0 ≤ √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ (c₁ + 1))⁻¹ :=
    dist_nonneg.trans h_step_14986
  have h_step_24770 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹ := by
    have h1 : √(Fintype.card σ : ℝ) * min Θ sc.T ≤ √(Fintype.card σ : ℝ) * Θ :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right h1 h_step_47700
    linarith
  have h_step_861 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ (c₁ + 1))⁻¹ ≤
      5 * sc.T ^ 2 := by
    have a1 : √(Fintype.card σ : ℝ) * √(10 * Real.log aux_sym_8064 / aux_sym_8064) ≤ sc.T * 4 :=
      mul_le_mul h_step_31842 h_step_17836 h_step_47700 aux_sym_4786.le
    have a2 : (√(Fintype.card σ : ℝ) * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) * min Θ sc.T ≤
        (√(Fintype.card σ : ℝ) * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) * sc.T :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg (Real.sqrt_nonneg _) h_step_47700)
    have a3 := mul_le_mul_of_nonneg_right a1 aux_sym_4786.le
    have e1 : √(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) =
        (√(Fintype.card σ : ℝ) * √(10 * Real.log aux_sym_8064 / aux_sym_8064)) * min Θ sc.T := by ring
    nlinarith only [a2, a3, e1, h_step_7337, aux_sym_9572]
  have h_step_34892 : 8 * √(sc.n : ℝ) * (σ' * ∑ u, (aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y
      (aux_sym_352 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) + lo * (aux_sym_2804 (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53
      (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')))) + (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) +
      (sc.T ^ (c₁ + 1))⁻¹))) ≤ (P : ℕ) := by
    have h_step_5812 : ∑ u, (aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y
        (aux_sym_352 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 4 * sc.T ^ 2 := by
      have h1 : ∑ u, (aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y
          (aux_sym_352 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤ ∑ _u : Fin k, (3 * sc.T + 1) :=
        Finset.sum_le_sum fun u _ => add_le_add ((hnx u).trans haN) h_step_7337
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_right h_step_42454 (show (0 : ℝ) ≤ 3 * sc.T + 1 by linarith)
      have e1 : sc.T * (3 * sc.T + 1) = 3 * sc.T ^ 2 + sc.T := by ring
      have h3 : sc.T ≤ sc.T ^ 2 := by nlinarith only [aux_sym_9572]
      linarith
    have aux_sym_10464 : 2 * sc.T ≤ sc.T ^ 2 := by nlinarith only [hT]
    have h_step_13788 : aux_sym_2804 (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')))) +
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ (c₁ + 1))⁻¹) ≤ 6 * sc.T ^ 2 := by
      linarith only [h_step_22964, h_step_26397, h_step_861, aux_sym_10464]
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_step_29166, aux_sym_9572])
        _ = sc.T := Real.sqrt_sq aux_sym_4786.le
    exact ZmodLogNs5.aux_lem_12693 hT h_step_41279 h_step_54627 (hlh.trans h_step_44299) hsn h_step_5812 h_step_13788 h_step_31342 (Real.sqrt_nonneg _) h_step_41736
  have hzx : ∀ u : Fin k, dist (z (auxDef_5004 P (MeasureZmodNs78.aux_decl_114 ν v) u.castSucc))
      (σ' • w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) ≤ δ := by
    intro u
    rw [hz u.castSucc, ← aux_sym_279.eq_of_nnreal_lem_449]
    exact (w.dist_le_lem_162 P _ _).trans (hD u)
  have hz₀ : dist (z (auxDef_5004 P (MeasureZmodNs78.aux_decl_114 ν v) (Fin.last k)))
      (lo.toNNReal • w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')))) ≤ δ := by
    rw [hz (Fin.last k), ← aux_sym_279.eq_of_nnreal_lem_449]
    exact (w.dist_le_lem_162 P _ _).trans h_step_19176
  have key := MeasureZmodNs78.aux_sym_912 w e st sc.n hst h_step_10179.aux_sym_3472 h_step_10179.le_one hsupp h_step_11548 hlh hhi h_step_28023 P h_step_7542 h_step_2964
    E h_step_50981 aux_sym_9068 ν v hinj s (fun u h => aux_sym_8036 u h.symm) σ' hσ1 h_step_41347
    (fun u => w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)))
    (w.A.auxDef_6224 P (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B'))))
    (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))))
    (δ := δ) hx ⟨ev, aux_sym_398, h_step_14986⟩ hy z hzx hz₀ hp h_step_34892
  refine le_trans (sub_le_sub_left (add_le_add ?_ ?_) _) key
  · have aux_sym_9176 : 0 ≤ ((k : ℝ) + 1) * δ + k * σ' * (sc.T ^ (c₁ + 1))⁻¹ + lo *
        (√(Fintype.card σ : ℝ) * min Θ sc.T * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ (c₁ + 1))⁻¹) :=
      add_nonneg (add_nonneg (mul_nonneg (by positivity) hδ) (mul_nonneg (mul_nonneg aux_sym_6142 h_step_41279) hε'0))
        (mul_nonneg h_step_54627 h_step_37006)
    refine (mul_le_mul_of_nonneg_left h_step_16070 aux_sym_9176).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have h1 := mul_le_mul_of_nonneg_left h_step_215 (mul_nonneg aux_sym_6142 h_step_41279)
    have h2 := mul_le_mul_of_nonneg_left h_step_24770 h_step_54627
    linarith
  · have hS : σ' * ∑ u, (aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y
        (aux_sym_352 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
        k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹)) := by
      have h1 : ∑ u, (aux_sym_2804 (w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y
          (aux_sym_352 B' Z))) + (sc.T ^ (c₁ + 1))⁻¹) ≤
          k * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹) := by
        calc _ ≤ ∑ _u : Fin k, (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
              (sc.T ^ c₁)⁻¹) := Finset.sum_le_sum fun u _ => add_le_add (hnx u) h_step_215
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 h_step_41279
      have e1 : (σ' : ℝ) * (k * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) = k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
          (sc.T ^ c₁)⁻¹)) := by ring
      linarith
    have hL2 := mul_le_mul_of_nonneg_left (add_le_add h_step_22964 h_step_24770) h_step_54627
    have hS0 : 0 ≤ k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹)) + lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹) := by
      have h1 : 0 ≤ √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) := mul_nonneg h_step_32294 h_step_47700
      have h2 : 0 ≤ √(2 * ∑ α, Real.log (Q α)) := Real.sqrt_nonneg _
      have h3 : 0 ≤ √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) := Real.sqrt_nonneg _
      exact add_nonneg (mul_nonneg aux_sym_6142 (mul_nonneg h_step_41279 (by linarith))) (mul_nonneg h_step_54627 (by linarith))
    have e2 : lo * (√(2 * ∑ α, Real.log (Q α)) + (√(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) +
        (sc.T ^ c₁)⁻¹)) = lo * (√(2 * ∑ α, Real.log (Q α)) +
        √(Fintype.card σ : ℝ) * Θ * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + (sc.T ^ c₁)⁻¹) := by ring
    refine (mul_le_mul_of_nonneg_left ?_ hε'0).trans (mul_le_mul_of_nonneg_right h_step_215 hS0)
    linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs128
