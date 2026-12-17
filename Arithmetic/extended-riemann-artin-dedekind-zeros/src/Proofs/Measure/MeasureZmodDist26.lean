module

public import Proofs.Measure.MeasureExpLogLe13
public import Proofs.Measure.MeasureMatrixDet25
public import Proofs.Measure.MeasureZmodExp8
public import Proofs.General.ExpNnreal
public import Proofs.Measure.MeasureZmodDist57
public import Proofs.Metric.DistLogSqrtLe2
public import Proofs.Measure.MeasureExpLogEq4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasurableMeasureExp12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5434

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

def nnrealDef_210 (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem zmod_dist_le_lem_36 (hS : expNnrealDef_4) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_43816] [Nonempty σ]
    {e : aux_sym_6449 Pl h_step_43816 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : AuxNs327 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    aux_sym_6649 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : AuxStruct23 w sc h η (auxDef_10359 A f) q D R o ε),
    ∀ X₀ : aux_sym_1797 → Box q, AuxNs2909 X₀ →
      ∃ D' : aux_sym_10033.AuxStruct29 w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.aux_sym_10349 ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, aux_sym_9833.aux_sym_83 ℓ D'.aux_sym_228 u p ≤
          nnrealDef_210 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.auxDef_15 (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.aux_sym_228.aux_sym_347 ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (nnrealDef_210 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨aux_sym_822, hcx⟩ := dist_nnreal_le_lem_16 hS
  obtain ⟨ce, hce⟩ := AuxNs124.exact hS
  obtain ⟨cn, aux_sym_7077⟩ := DistLogNs.log_sqrt_le_lem_10 hS
  obtain ⟨cs, hcs⟩ := log_nnreal_le_lem_48 (aux_sym_822 + ce + cn + 1)
  refine ⟨5 * (aux_sym_822 + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_43816 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz h_step_51072 h_step_22233 h_step_43533 s X₀ h_step_36059
  set c' := aux_sym_822 + ce + cn + 1 with hc'
  have aux_sym_8951 : (10 : ℝ) ^ 5000 ≤ sc.T := hH.aux_sym_4140.1
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) aux_sym_8951
  have aux_sym_4786 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos aux_sym_9572
  have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
  have h_step_23650 : 1 ≤ h := le_trans h_step_13241 hE.aux_sym_10381
  have hh : 0 < h := lt_of_lt_of_le one_pos h_step_23650
  have aux_sym_799 : (1 : ℝ) ≤ (t : ℝ) := le_trans h_step_13241 htc
  have h_step_46994 : (1 : ℝ≥0) ≤ t := by exact_mod_cast aux_sym_799
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_29234 : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) aux_sym_8951
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have h_step_49552 : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) aux_sym_8951 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have aux_sym_7114 : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans aux_sym_8951 sc.aux_sym_10381)
  clear aux_sym_8951
  have h_step_38443 : 12 ≤ Θ := by
    have h_step_42554 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.aux_sym_10458
    linarith
  have h_step_12313 : (1 : ℝ) ≤ Hn := by
    have h3 := hH.aux_sym_4204
    have aux_sym_6589 := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast aux_sym_6589.1) aux_sym_6589.2
  have h_step_33281 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) h_step_8625
  have h_step_41583 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, h_step_5876, hG, hCS, hQb, aux_sym_5952⟩ :=
    hcs hH (aux_sym_6649.mono (by omega) hE) hSup h_step_41583 hlo hU' hUT h_step_12313
  haveI := hQ
  let aux_sym_4195 : ∀ α, w.AuxNs3805 sc (Q α) (aux_sym_9581 h η (auxDef_10359 A f) α) := fun α => (aux_sym_5952 α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have aux_sym_9068 : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) h_step_49552)
  have h_step_49189 : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
    exact_mod_cast Nat.le_floor (hH.aux_sym_5500.trans h1)
  have h_step_45077 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, aux_sym_9581 h η (auxDef_10359 A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ aux_sym_8036
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ aux_sym_8036
    rw [Finset.mem_Ico] at hi
    have hb := ExpNnrealNs3.le_of_exp_lem_13 (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have h_step_35628 : (0 : ℝ) ≤ J := by linarith [hH.aux_sym_1946]
  have aux_sym_3898 : AuxNs124.auxDef_2464 e q 1 J := fun π => by
    have h1 := hH.aux_sym_10411 π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_12313 h_step_35628) (Nat.cast_nonneg _)
    linarith
  have h_step_15159 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) h_step_43533
  have h_step_23845 : 0 ≤ Θ := by linarith
  have h_step_50308 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have h_step_26068 : (m : ℝ) ≤ 12 * Θ := by linarith
  have h_step_22321 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.log_fld_55]
  have h_step_46376 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) h_step_49552
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) h_step_12313
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow aux_sym_4786] at h1
    have := hE.aux_sym_10458
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have h_step_14779 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have h_step_17208 := hCS.fld_981 α₀
    have h_step_40752 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(aux_sym_9833.AuxStruct286.aux_le_lem_7825 sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) h_step_40752) h_step_17208
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have h_step_17229 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left h_step_17229 (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [h_step_50308 α₀]
  have h_step_53001 : ∀ u : Fin k', ExpNnrealNs3.auxDef_10031 Hn u ≠ 0 ∧ ExpNnrealNs3.auxDef_10031 Hn u ≠ 1 :=
    fun u => by
      have := ExpNnrealNs3.aux_le_lem_199 h_step_12313 u
      omega
  have h_step_3523 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.aux_sym_6560
    rw [hH.aux_sym_2466] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have aux_sym_4939 : 1 ≤ sc.G := le_trans aux_sym_9572 sc.aux_sym_10381
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
    have h_step_41708 : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le aux_sym_9572) (le_self_pow₀ h_step_36435 (by omega))) hE.fld_2759
    have h_step_25335 : (t : ℝ) ≤ sc.G := le_trans hH.aux_sym_3801 h_step_41708
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.aux_sym_10381
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ aux_sym_4939 (by omega)
      _ ≤ sc.ω.Λ := hE.fld_2092
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with h_step_33415
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [h_step_33415]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_step_2433 : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have h_step_25335 : (t : ℝ) ≤ sc.G := by
      have h_step_36435 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 aux_sym_9572
      exact le_trans hH.aux_sym_3801 (le_trans (le_trans (le_mul_of_one_le_right hh.le aux_sym_9572)
        (le_self_pow₀ h_step_36435 (by omega))) hE.fld_2759)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right h_step_25335 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans aux_sym_7114 (le_self_pow₀ aux_sym_4939 (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left aux_sym_7114 (by positivity)
    rw [h_step_33415]
    push_cast
    linarith
  obtain ⟨aux_sym_2727, h_step_5815, h_step_3064, hDz⟩ := hcx c' (by omega) w sc g h_step_5876 hG e (aux_sym_9581 h η (auxDef_10359 A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS aux_sym_4195 (ExpNnrealNs3.auxDef_10031 Hn) (ExpNnrealNs3.aux_injective_lem_183 Hn)
    (fun u => ExpNnrealNs3.aux_le_lem_4248 h_step_12313 u) t h_step_46994 Rx hR1 h_step_2433 X₀ h_step_36059
  obtain ⟨h_step_26621, h_step_23817⟩ := hce c' (by omega) w sc g h_step_5876 hG e (aux_sym_9581 h η (auxDef_10359 A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.aux_sym_1946]) aux_sym_3898 (12 * Θ) h_step_26068
    h_step_50308 h_step_22321 h_step_46376 h_step_14779 aux_sym_4195 (ExpNnrealNs3.auxDef_10031 Hn) (ExpNnrealNs3.aux_injective_lem_183 Hn) aux_sym_9068 h_step_49189
    (fun u => ExpNnrealNs3.aux_le_lem_4248 h_step_12313 u) h_step_53001 t h_step_46994 hH.aux_sym_3801 h_step_3523 hΛ X₀ h_step_36059 aux_sym_2727 h_step_5815
    (fun u => by rw [h_step_3064 u]; exact ⟨hR1, h_step_2433⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.log_fld_52]
    exact Real.sqrt_sq hH.fld_717
  have h_step_1806 : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ nnrealDef_210 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (ExpNnrealNs3.aux_sym_6813 h_step_38443 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.fld_717 aux_sym_4786)
  refine ⟨aux_sym_2727, fun v => ?_, fun ℓ p => h_step_1806 _ (h_step_26621 ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (ExpNnrealNs3.auxDef_10031 Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (ExpNnrealNs3.aux_lt_lem_404 Hn u)
    have aux_sym_8036 : ν v ≠ ExpNnrealNs3.auxDef_10031 Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have h_step_28162 : ((ν v : ℤ) : ℚ) - (ExpNnrealNs3.auxDef_10031 Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast aux_sym_8036
    simp only [aux_sym_10033.AuxStruct29.aux_sym_378, h_step_5815 u]
    simp [aux_sym_3825]
    first
      | exact aux_sym_8036
      | (intro h0; apply h_step_28162; linarith)
      | (intro h0; apply aux_sym_8036; linarith)
      | (intro h0; apply aux_sym_8036; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (ExpNnrealNs3.auxDef_10031 Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have h_step_12543 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have h_step_51530 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have aux_sym_8036 : ∀ u : Fin k', ν v ≠ ExpNnrealNs3.auxDef_10031 Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (ExpNnrealNs3.aux_lt_lem_404 Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := h_step_1806 _ (h_step_23817 (ν v) h_step_51530 aux_sym_8036)
    have d1 : dist ((e.auxDef_15 (ν v) s.y).Y X₀) ((e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (AuxNs207.aux_sym_7087.nnreal_aux 1 _ (AuxNs207.aux_sym_7087.aux_sym_254 _ s.aux_sym_3679)) X₀ h_step_36059
    have d2 := aux_sym_7077 c' (by omega) w sc g h_step_5876 hG e (aux_sym_9581 h η (auxDef_10359 A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS aux_sym_4195
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.aux_sym_1946 hH.aux_sym_10411 hH.log_fld_52 hH.fld_717 X₀ h_step_36059
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have h_step_15645 : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ h_step_15645, one_mul]
    have aux_sym_9805 := dist_triangle4 (t • (e.auxDef_15 (ν v) s.y).Y X₀)
      (t • (e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X₀)
      (t • (AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • aux_sym_2727.aux_sym_228.aux_sym_347 ((ν v : ℚ), (1 : ℚ)))
    have e1 := aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem t ((e.auxDef_15 (ν v) s.y).Y X₀)
      ((e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X₀)
    have e2 := aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem t ((e.auxDef_15 (ν v) (AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302)).Y X₀)
      ((AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀)
    have aux_sym_7858 : dist (t • (AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • aux_sym_2727.aux_sym_228.aux_sym_347 ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (aux_sym_2727.aux_sym_228.aux_sym_347 ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (AuxNs124.auxDef_11928 e (fun α => (aux_sym_4195 α).toAuxStruct96.toAuxStruct302) (ν v) q).Y X₀) := by
      rw [hC, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
      simp
    rw [e1, e2, aux_sym_7858] at aux_sym_9805
    have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
    have aux_sym_8407 := mul_le_mul_of_nonneg_left d1 aux_sym_9449
    have aux_sym_6691 := mul_le_mul_of_nonneg_left d2 aux_sym_9449
    have aux_sym_5404 := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 h_step_12543)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (nnrealDef_210 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (nnrealDef_210 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end aux_sym_10207.aux_sym_5838.AuxNs5434
