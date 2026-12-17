module

public import Proofs.Measure.MeasurableMeasureIntegrable147
public import Proofs.Metric.ZmodPrimeDistLe12
public import Proofs.Measure.MeasureZmodPrime143
public import Proofs.Measure.MeasureIntegrableIntegralEq53
public import Proofs.Measure.MeasureZmodPrimeLe57
public import Proofs.Matrix.MatrixLogNnreal
public import Proofs.Finset.LogFinsetCardNonempty
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureZmodNs112

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530 aux_sym_9833.ZmodPrimeNs6

set_option maxHeartbeats 800000 in
open Classical in
theorem zmod_dist_ne_zero_lem_3 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' →
      ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ (D : aux_sym_10033.AuxStruct29 w.A.M k) (δ : ℝ), 0 ≤ δ →
      (∀ u, dist (D.z u) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ δ) →
      sc.ω.AuxNs6603 ((sc.T ^ c₁)⁻¹ + ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ) fun P =>
        Function.Injective (fun v => (ν v : ZMod P)) ∧ (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
        ∀ z : OnePoint (aux_sym_7243 P) → (w.A.res P).M.F, (∀ v, z (auxDef_5004 P ν v) = w.A.auxDef_6224 P (D.z v)) →
          k * σ' * nnrealSumDef_5 sc.n st - nnrealSumDef_3 e sc.n st - 2 * Fintype.card Pl -
              (k * (δ + σ' * (sc.T ^ c₁)⁻¹) * √(nnrealSumDef_5 sc.n st + Fintype.card σ) +
                (sc.T ^ c₁)⁻¹ * (k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
                  (sc.T ^ c₁)⁻¹)))) ≤
            aux_sym_6129 (aux_sym_10283 (P : ℕ) (Finset.univ.image (auxDef_5004 P ν)) z ((s : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
              (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))) := by
  obtain ⟨aux_sym_9065, hL⟩ := MeasureZmodNs88.zmod_prime_le_lem_6 hS c₁
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs4.log_nnreal_le_lem_35 hS c₁
  refine ⟨aux_sym_9065 + cN + 20, ?_⟩
  intro c hc w sc g h_step_5876 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp hhi hlh
    J k ν h_step_30667 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_16452 h_step_42742 B' Z h_step_10233 s h_step_53213 h_step_6090 D δ hδ hD
  have hT := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_41943 := sc.aux_sym_10381
  have hε0 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := inv_nonneg.2 (pow_nonneg aux_sym_4786.le _)
  have aux_sym_3785 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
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
  have h_step_3176 : 0 ≤ Real.log (2 * H) / sc.ω.Λ := div_nonneg h_step_46413 hΛ.le
  have hdiff : ∀ a b : ℤ, (|a| : ℝ) ≤ H → (|b| : ℝ) ≤ H → a ≠ b →
      sc.ω.AuxNs6603 (Real.log (2 * H) / sc.ω.Λ) fun P => ¬ ((P : ℕ) : ℤ) ∣ (a - b) := by
    intro a b ha hb hab
    have aux_sym_8036 : a - b ≠ 0 := sub_ne_zero.mpr hab
    refine AuxNs26.AuxNs6603.mono sc.ω (aux_sym_9833.MatrixLogNs2.aux_lem_7048 sc.ω aux_sym_8036) ?_ (fun P _ h => h)
    have h1 : (0 : ℝ) < |((a - b : ℤ) : ℝ)| := abs_pos.mpr (by exact_mod_cast aux_sym_8036)
    have h2 : |((a - b : ℤ) : ℝ)| ≤ 2 * H := by
      push_cast
      calc |(a : ℝ) - b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_sub _ _
        _ ≤ 2 * H := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) hΛ.le
  have hM2 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2)
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun i P => ¬ ((P : ℕ) : ℤ) ∣ (ν i.1 - ν i.2))
    fun i hi => hdiff _ _ (h_step_11153 _) (h_step_11153 _) fun h => (Finset.mem_filter.1 hi).2 (h_step_30667 h)
  have hM3 := AuxNs26.mem_of_finset_lem_74 sc.ω (Finset.univ : Finset (Fin k))
    (fun _ => Real.log (2 * H) / sc.ω.Λ) (fun u P => ¬ ((P : ℕ) : ℤ) ∣ (s - ν u))
    fun u _ => hdiff _ _ h_step_53213 (h_step_11153 u) (h_step_6090 u)
  have hM1 := hL c (by omega) w sc g h_step_5876 hG e st m l L q₀ N Q H h_step_10179 J ν h_step_33949 h_step_11153 s h_step_53213 B' Z h_step_10233
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hM1 hM2) hM3) ?_ ?_
  · rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    have hcard : ((Finset.univ.filter fun i : Fin k × Fin k => i.1 ≠ i.2).card : ℝ) ≤ (k : ℝ) * k := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin k × Fin k)) (fun i => i.1 ≠ i.2)
      rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
      exact_mod_cast this
    have e1 : ((k : ℝ) + 1) ^ 2 * Real.log (2 * H) / sc.ω.Λ =
        ((k : ℝ) + 1) ^ 2 * (Real.log (2 * H) / sc.ω.Λ) := by ring
    rw [e1]
    nlinarith only [mul_le_mul_of_nonneg_right hcard h_step_3176, mul_nonneg (by linarith : (0 : ℝ) ≤ k + 1) h_step_3176]
  rintro P h_step_32314 ⟨⟨aux_sym_9320, hs1⟩, aux_sym_4074⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have h_step_7542 : 7 ≤ (P : ℕ) := sc.ω.aux_sym_9979 P h_step_32314
  have hP0 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) := Nat.cast_nonneg _
  have hinj : Function.Injective fun u => ((ν u : ℤ) : ZMod (P : ℕ)) := by
    intro u v huv
    by_contra aux_sym_8036
    exact hs1 (v, u) (Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => aux_sym_8036 h.symm⟩)
      ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 huv)
  refine ⟨hinj, fun v h => aux_sym_4074 v (Finset.mem_univ v) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h), ?_⟩
  intro z hz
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
  obtain ⟨hx, -, hy⟩ := aux_sym_9320 h_step_7542 E h_step_29080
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
  have hsize : 8 * √(sc.n : ℝ) * (k * (σ' * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) +
      2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹))) ≤ (P : ℕ) := by
    have aux_sym_6804 : 0 ≤ √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) + (sc.T ^ c₁)⁻¹ :=
      add_nonneg (Real.sqrt_nonneg _) hε0
    refine h_step_41736 _ (mul_nonneg (by positivity) (mul_nonneg aux_sym_6142 (mul_nonneg h_step_41279 aux_sym_6804))) ?_
    have hsn : √(sc.n : ℝ) ≤ sc.T := by
      calc √(sc.n : ℝ) ≤ √(sc.T ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [h_step_29166, aux_sym_9572])
        _ = sc.T := Real.sqrt_sq aux_sym_4786.le
    have aux_sym_8407 : (σ' : ℝ) * (√(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ) +
        (sc.T ^ c₁)⁻¹) ≤ σ' * (4 * sc.T) := mul_le_mul_of_nonneg_left (by linarith) h_step_41279
    have aux_sym_6691 := mul_le_mul h_step_42454 aux_sym_8407 (mul_nonneg h_step_41279 aux_sym_6804) aux_sym_4786.le
    have aux_sym_5404 := mul_le_mul (show 8 * √(sc.n : ℝ) ≤ 8 * sc.T by linarith) aux_sym_6691
      (mul_nonneg aux_sym_6142 (mul_nonneg h_step_41279 aux_sym_6804)) (by linarith)
    have aux_sym_7858 : 8 * sc.T * (sc.T * (σ' * (4 * sc.T))) = 32 * (σ' * sc.T ^ 3) := by ring
    have aux_sym_755 : (σ' : ℝ) * sc.T * sc.T ^ 4 = sc.T ^ 2 * (σ' * sc.T ^ 3) := by ring
    have h5 : 0 ≤ (σ' : ℝ) * sc.T ^ 3 := mul_nonneg h_step_41279 (pow_nonneg aux_sym_4786.le 3)
    have aux_sym_10106 : 100 * (σ' * sc.T ^ 3) ≤ sc.T ^ 2 * (σ' * sc.T ^ 3) := mul_le_mul_of_nonneg_right (by nlinarith only [hT]) h5
    nlinarith only [aux_sym_5404, aux_sym_7858, aux_sym_755, h5, aux_sym_10106, h_step_31342]
  have hzr : ∀ u, dist (w.A.auxDef_6224 P (D.z u))
      (σ' • w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) ≤ δ := by
    intro u
    rw [← aux_sym_279.eq_of_nnreal_lem_449]
    exact (w.dist_le_lem_162 P _ _).trans (hD u)
  have key := aux_sym_10207.AuxNs3369.card_le_of_finset_lem_66 w e st sc.n hst h_step_10179.aux_sym_3472 h_step_10179.le_one hsupp h_step_11548 hlh hhi h_step_28023 P h_step_7542 h_step_2964
    E h_step_50981 ν hinj σ' h_step_41347
    (fun u => w.A.auxDef_6224 P ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)))
    (t := (sc.T ^ c₁)⁻¹) (δ₁ := δ)
    (aux_sym_2934 := √(2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * Fintype.card σ)) hε0 hx hnx s
    (w.A.auxDef_6224 P ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)))) hy
    (fun u => w.A.auxDef_6224 P (D.z u)) hzr hp hsize z hz
  refine le_trans ?_ key
  have hc0 : (0 : ℝ) ≤ k * (δ + σ' * (sc.T ^ c₁)⁻¹) :=
    mul_nonneg aux_sym_6142 (add_nonneg hδ (mul_nonneg h_step_41279 hε0))
  have t1 := mul_le_mul_of_nonneg_left h_step_16070 hc0
  linarith

end aux_sym_10207.AuxNs124.MeasureZmodNs112
