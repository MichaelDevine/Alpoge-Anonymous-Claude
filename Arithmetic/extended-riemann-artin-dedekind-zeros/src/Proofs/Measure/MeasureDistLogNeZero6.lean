module

public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureZmodNnreal15

public import Proofs.Measure.MeasureDetZmod
public import Proofs.Measure.MeasureIntegrableIntegralLe65
public import Proofs.Measure.MeasureMatrixZmod12
public import Proofs.General.LogLe56
public import Proofs.Metric.DistLogNnrealLe20
public import Proofs.Measure.MeasureNnreal12
public import Proofs.Measure.MeasureDetZmodLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs4

set_option maxHeartbeats 800000 in
theorem log_nnreal_ne_zero_lem_13 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = aux_sym_3825 (ν u)) → (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
      D.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty →
      D.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂
        hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) →
      k * σ' * nnrealSumDef_5 sc.n st + hi * nnrealSumDef_20 e sc.n st - (c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) / 2 + k * σ' * (sc.T ^ c₁)⁻¹) ≤
        aux_sym_6129 (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o))) := by
  obtain ⟨aux_sym_6792, hP⟩ := MeasureMatrixNs2.zmod_dist_ne_zero_lem hS (c₁ + 8)
  obtain ⟨cS, h_step_24194⟩ := MeasureDetNs2.swap hS (c₁ + 8)
  obtain ⟨cN, hN⟩ := MeasureIntegrableNs39.log_nnreal_ne_zero_lem_9 hS
  obtain ⟨aux_sym_10311, hA⟩ := AuxNs6573.nnreal_le_lem_17 hS (c₁ + 8)
  refine ⟨aux_sym_6792 + cS + cN + aux_sym_10311 + 3 * c₁ + 1000, ?_⟩
  intro c hc w sc g h_step_51115 hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hsupp hhi hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ h_step_22233
    h_step_49063 J k ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_45356 h_step_2433 B' Z hU s h_step_53213 h_step_6090 D h_step_5815 h_step_3064 hDz h_step_15703 h_step_29931
  have h_step_49552 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set t : ℝ := (sc.T ^ (c₁ + 8))⁻¹ with h_step_40009
  have aux_sym_9449 : 0 < t := by rw [h_step_40009]; exact inv_pos.mpr (pow_pos aux_sym_4786 _)
  have h_step_44833 : (100 : ℝ) ≤ sc.T ^ (c₁ + 8) := h_step_49552.trans (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_15981 : t ≤ 1 / 100 := by
    rw [h_step_40009, one_div]; exact inv_anti₀ (by norm_num) h_step_44833
  have htc : (sc.T ^ c₁)⁻¹ = sc.T ^ 8 * t := by
    rw [h_step_40009, pow_add]; field_simp
  have h_step_17555 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_step_42454 : (k : ℝ) ≤ sc.T := h_step_33949.trans h_step_17555
  have h_step_26573 : (3 : ℝ) ≤ k := by exact_mod_cast aux_sym_9068
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have h_step_11548 : 1 ≤ lo := h_step_14561.trans h_step_41347
  have h_step_4282 : (1 : ℝ) ≤ hi := h_step_11548.trans hlh
  have h_step_41279 : (0 : ℝ) ≤ σ' := by linarith
  have h_step_45126 : (σ' : ℝ) + hi ≤ k * σ' := by
    have := mul_le_mul_of_nonneg_right h_step_26573 h_step_41279
    linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans h_step_17555
  obtain ⟨P0, hP0⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := sc.ω.aux_sym_7409
    rw [h, Finset.sum_empty] at this
    norm_num at this
  have h_step_10118 : (7 : ℝ) ≤ sc.Y :=
    (by exact_mod_cast sc.ω.aux_sym_9979 P0 hP0 : (7 : ℝ) ≤ ((P0 : ℕ) : ℝ)).trans (sc.aux_sym_7862 P0 hP0).2
  have h_step_8188 : 1 ≤ Real.log sc.Y := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans h_step_10118
  have aux_sym_1930 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have h_step_29166 : (sc.n : ℝ) ≤ sc.T := by
    have := mul_le_mul_of_nonneg_left h_step_8188 aux_sym_1930
    linarith [sc.log_fld_46]
  have h_step_25893 : (m : ℝ) ≤ sc.T := (by exact_mod_cast hC.depth : (m : ℝ) ≤ sc.n).trans h_step_29166
  have h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T := fun α => (hC.log_fld_21 α).trans (by linarith)
  obtain ⟨D', hg', hR', h_step_30417, h_step_49325, h_step_42453, h_step_32316, aux_sym_4717⟩ :=
    h_step_24194 c (by omega) w sc g h_step_51115 hG e st m l L q₀ N Q H hC J ν h_step_33949 h_step_11153 σ' hσ1 hi (h_step_41347.trans hlh) h_step_16452 R hR1 h_step_45356
      h_step_2433 B' Z hU D h_step_3064 hDz h_step_29931
  have h_step_38920 := hN c (by omega) w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_step_11548 sc.T h_step_25893 h_step_49029 J
  have h_step_5841 := hN c (by omega) w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh h_step_11548 Θ h_step_22233 h_step_49063 J
  set Y := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).Y (fun o => zmodDef_292 (B' o) (Z o)) with h_step_47949
  have h_step_17156 : 4 * (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ (4 * sc.T) ^ 2 := by
    have a : (Fintype.card σ : ℝ) * (m + sc.T + 1) ≤ sc.T * (3 * sc.T) :=
      mul_le_mul hcard (by linarith) (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by linarith)
    have b : (4 * sc.T) ^ 2 = 16 * (sc.T * sc.T) := by ring
    have c' : 0 ≤ sc.T * sc.T := mul_nonneg aux_sym_4786.le aux_sym_4786.le
    linarith
  have h_step_55190 : aux_sym_2804 Y ≤ 4 * sc.T :=
    DistLogNs5.aux_le_lem_10585 (aux_sym_6881 _) (by linarith) ((h_step_38920 s h_step_53213 B' Z hU).1.trans h_step_17156)
  have h_step_15408 : ∀ u : Fin k, aux_sym_2804 ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ 4 * sc.T := fun u =>
    DistLogNs5.aux_le_lem_10585 (aux_sym_6881 _) (by linarith) ((h_step_38920 (ν u) (h_step_11153 u) B' Z hU).2.1.trans h_step_17156)
  have h_step_27243 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ 4 * sc.T :=
    DistLogNs5.aux_le_lem_10585 (aux_sym_6881 _) (by linarith) ((h_step_38920 s h_step_53213 B' Z hU).2.2.trans h_step_17156)
  set η : ℝ := ((σ' : ℝ) + hi) * t + 4 with h_step_55017
  set aux_sym_924 : ℝ := η + 4 * ((σ' : ℝ) + hi) * sc.T with h_step_39439
  have h_step_31340 : (0 : ℝ) ≤ (σ' : ℝ) + hi := by linarith
  have h_step_25833 : 0 ≤ η := by rw [h_step_55017]; have := mul_nonneg h_step_31340 aux_sym_9449.le; linarith
  have aux_sym_799 : t ≤ 1 := h_step_15981.trans (by norm_num)
  have h_step_45508 : η ≤ 5 * ((σ' : ℝ) + hi) := by
    have := mul_le_mul_of_nonneg_left aux_sym_799 h_step_31340
    rw [h_step_55017]; linarith
  have h_step_28932 : aux_sym_924 ≤ 10 * ((σ' : ℝ) + hi) * sc.T := by
    have := mul_le_mul_of_nonneg_left aux_sym_9572 h_step_31340
    rw [h_step_39439]; linarith
  have h_step_25721 : ∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ η := fun u =>
    (h_step_42453 u).trans (by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) aux_sym_9449.le
      rw [h_step_55017]; linarith)
  have h_step_35605 : dist (D'.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ η := h_step_32316.trans (by
    have := mul_nonneg h_step_41279 aux_sym_9449.le
    rw [h_step_55017]; linarith)
  have h_step_2853 : ∀ u, aux_sym_2804 (D'.z u) ≤ aux_sym_924 := by
    intro u
    induction u using Fin.lastCases with
    | last =>
      have h1 := DistLogNs5.dist_le_lem_360 (D'.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B'))
      have h2 : aux_sym_2804 (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ hi * (4 * sc.T) := by
        rw [← aux_sym_10020.aux_sym_7451, aux_sym_10020.aux_eq_lem_14871, Real.coe_toNNReal _ (by linarith)]
        exact mul_le_mul_of_nonneg_left h_step_27243 (by linarith)
      have h3 := mul_nonneg h_step_41279 aux_sym_4786.le
      rw [h_step_39439]; linarith
    | cast u =>
      have h1 := DistLogNs5.dist_le_lem_360 (D'.z u.castSucc) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))
      have h2 : aux_sym_2804 (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ σ' * (4 * sc.T) := by
        rw [aux_sym_10020.aux_eq_lem_14871]; exact mul_le_mul_of_nonneg_left (h_step_15408 u) (by positivity)
      have h3 := mul_nonneg (by linarith : (0 : ℝ) ≤ hi) aux_sym_4786.le
      have h4 := h_step_25721 u
      rw [h_step_39439]; linarith
  have h_step_13171 : ∀ u : Fin k, D'.g u.castSucc = aux_sym_3825 (ν u) := fun u => by rw [hg']; exact h_step_5815 u
  have h_step_20344 : D'.g (Fin.last k) = aux_sym_10033.aux_sym_439 OnePoint.infty := by rw [hg']; exact h_step_15703
  have h_step_49001 := hP c (by omega) w sc g h_step_51115 hG e st m l L q₀ N Q H hC lo hi hsupp hhi hlh J ν hν aux_sym_9068 h_step_33949 h_step_11153 σ'
    hσ1 h_step_41347 h_step_16452 hΛ B' Z hU s h_step_53213 h_step_6090 D' h_step_13171 h_step_20344 η aux_sym_924 h_step_25833 h_step_45508 h_step_28932 h_step_2853 h_step_25721 h_step_35605
  have h_step_36681 : AuxNs2909 (fun o => zmodDef_292 (B' o) (Z o)) := AuxNs207.aux_lem_24513 aux_lem_29417 (aux_sym_352 B' Z) hU
  have hy : w.aux_sym_49 Y (sc.G ^ 4) (sc.G ^ 20) t :=
    hA c (by omega) w sc g h_step_51115 hG e st m l L q₀ N Q H hC J s h_step_53213 _ h_step_36681
  have hy0 : Y.aux_sym_181 = 0 := (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s).mean _ h_step_36681
  have h_step_6656 : 1 ≤ H := hC.aux_sym_6723
  have h_step_39531 : ∀ x : ℝ, |x| ≤ H → Real.log (1 + |x|) ≤ sc.T ^ 2 := by
    intro x hx
    have h1 : Real.log (1 + |x|) ≤ Real.log (2 * H) := Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt (by linarith))] at h1
    have h2 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have h3 := hC.log_fld_53
    have h4 := mul_le_mul_of_nonneg_right h_step_49552 aux_sym_4786.le
    have h5 : sc.T ^ 2 = sc.T * sc.T := sq _
    linarith
  have aux_sym_5417 : ∀ v, Real.log (1 + |(ν v : ℝ)|) ≤ sc.T ^ 2 := fun v =>
    h_step_39531 _ (h_step_11153 v)
  have h_step_52458 : Real.log (1 + |(s : ℝ)|) ≤ sc.T ^ 2 := h_step_39531 _ h_step_53213
  set S : ℝ := 2 * (D'.aux_sym_5734 : ℝ) + sc.G ^ 4 + 2 with h_step_38171
  have h_step_10213 : (D'.aux_sym_5734 : ℝ) = (k + 1) * R := by
    unfold aux_sym_10033.AuxStruct29.aux_sym_5734
    simp only [hR', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    push_cast; ring
  have h_step_37257 : (2 : ℝ) ≤ R := by
    have : (0 : ℝ) ≤ (σ' : ℝ) * sc.G ^ 5 := mul_nonneg h_step_41279 (pow_nonneg (by linarith) 5)
    linarith
  have h_step_12387 : (1 : ℝ) ≤ D'.aux_sym_5734 := by
    rw [h_step_10213]
    have := mul_le_mul (by linarith : (1 : ℝ) ≤ k + 1) (by linarith : (1 : ℝ) ≤ R) zero_le_one (by linarith)
    linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  set X : ℝ := (σ' : ℝ) * sc.G * sc.T with h_step_47152
  have h_step_2061 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h_step_44030 : (D'.aux_sym_5734 : ℝ) ≤ 2 * X ^ 8 := by
    rw [h_step_10213]; exact DistLogNs5.aux_le_lem_4326 aux_sym_9572 h_step_41943 h_step_14561 h_step_42454 (by linarith) h_step_2433
  have h_step_22823 : 0 ≤ ∑ v, w.d.D (D'.z v) := Finset.sum_nonneg fun v _ => AuxNs273.aux_sym_3481 w.d (h_step_30417 v)
  have h_step_49945 : ∑ v, w.d.D (D'.z v) ≤ 4 * X ^ 23 := by
    have h1 : ∑ v, w.d.D (D'.z v) ≤ ∑ _v : Fin (k + 1), ((σ' : ℝ) + hi) * sc.G ^ 20 :=
      Finset.sum_le_sum fun v _ => h_step_49325 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    exact DistLogNs5.aux_le_lem_6026 aux_sym_9572 h_step_41943 h_step_14561 h_step_42454 h_step_2061 h_step_45126 (by linarith) h1
  have h_step_34892 := LogNs4.log_le_lem_77 (aux_sym_5734 := (D'.aux_sym_5734 : ℝ)) (aux_sym_7877 := ∑ v, w.d.D (D'.z v)) (t := t) (S := S)
    h_step_49552 h_step_41943 h_step_14561 h_step_12387 h_step_44030 h_step_22823 h_step_49945 hΛ (by omega) h_step_40009 h_step_38171
  have h_step_25880 : aux_decl_977 w D' sc.T + (logSumDef_20 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) =
      2 * (D'.aux_sym_5734 : ℝ) * (∑ v, w.d.D (D'.z v) + 2000 * (D'.aux_sym_5734 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.aux_sym_5734))) +
        (∑ v, w.d.D (D'.z v) + (D'.aux_sym_5734 : ℝ) ^ 2 * sc.T ^ 2 +
          2000 * (D'.aux_sym_5734 : ℝ) ^ 2 * (sc.T ^ 2 + Real.log (2 * D'.aux_sym_5734)) + sc.G ^ 20 + 2000 * S * (2 * S / t)) := by
    unfold aux_decl_977 logSumDef_20; ring
  obtain ⟨K, hK0, h_step_43112, h_step_46499⟩ := LogNs4.aux_le_lem_6137 (ε := 2 * t)
    (A := aux_decl_977 w D' sc.T + (logSumDef_20 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) (S := S) (τ := t)
    (by linarith) sc.ω.fld_258 aux_sym_9449.le (by rw [h_step_25880]; exact h_step_34892)
  have hε : 2 * t + aux_decl_977 w D' sc.T / (K * sc.ω.Λ) +
      (logSumDef_20 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) < 1 := by
    have e : 2 * t + aux_decl_977 w D' sc.T / (K * sc.ω.Λ) +
        (logSumDef_20 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t)) / (K * sc.ω.Λ) =
        2 * t + (aux_decl_977 w D' sc.T + (logSumDef_20 w D' sc.T + sc.G ^ 20 + 2000 * S * (2 * S / t))) / (K * sc.ω.Λ) := by
      rw [add_div]; ring
    rw [e]; exact h_step_43112
  have h_step_7688 := MatrixAlgHomNs3.le_of_zmod_log_lem_2 w sc.ω D' ν h_step_13171 h_step_20344 h_step_30417 aux_sym_9572 aux_sym_5417 s h_step_6090 h_step_52458 hy hy0 aux_sym_9449
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_step_38171]; linarith)
    (by have : (0 : ℝ) ≤ D'.aux_sym_5734 := Nat.cast_nonneg _; rw [h_step_38171]; linarith) hK0 h_step_49001 hε
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by simp
  have aux_sym_7270 : dist (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) (D'.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤
      ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
    refine (aux_sym_10033.dist_sum_le_lem_20 D D' hg'.symm _ hp).trans ?_
    calc ∑ v, dist (D.z v) (D'.z v) ≤ ∑ _v : Fin (k + 1), (3 * (((σ' : ℝ) + hi) * t) + 10) :=
          Finset.sum_le_sum fun v _ => aux_sym_4717 v
      _ = ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hip := aux_le_lem_3977 Y (D.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) (D'.aux_sym_228.aux_sym_347 ((s : ℚ), 1))
  rw [aux_sym_876 Y, aux_sym_876 Y] at hip
  have h_step_45571 := (abs_le.mp hip).1
  have h_step_1937 : aux_sym_2804 (D'.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) ≤ ((k : ℝ) + 1) * aux_sym_924 := by
    refine (aux_sym_10207.MeasureDetNs.sum_le_lem_278 D' hp).trans ?_
    calc ∑ v, aux_sym_2804 (D'.z v) ≤ ∑ _v : Fin (k + 1), aux_sym_924 := Finset.sum_le_sum fun v _ => h_step_2853 v
      _ = ((k : ℝ) + 1) * aux_sym_924 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have h_step_49918 : √(4 * (D'.aux_sym_5734 : ℝ) * K) ≤ t :=
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
      have := pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 4; rw [h_step_38171]; linarith) hK0.le :
      4 * (D'.aux_sym_5734 : ℝ) * K ≤ 8 * S * K)).trans h_step_46499
  set aux_sym_4386 := aux_sym_2804 Y with h_step_36455
  set h_step_46425 := aux_sym_2804 (D'.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) with h_step_13810
  set aux_sym_5432 := 2 * (t + 4 * t) + √(8 * S * K) with h_step_46760
  have h_step_341 : 0 ≤ aux_sym_4386 := aux_sym_6881 _
  have h_step_33108 : 0 ≤ h_step_46425 := aux_sym_6881 _
  have h_step_31328 : 0 ≤ aux_sym_5432 := by rw [h_step_46760]; have := Real.sqrt_nonneg (8 * S * K); linarith
  have h_step_4308 : aux_sym_5432 ≤ 11 * t := by rw [h_step_46760]; linarith
  have aux_sym_6640 : (k : ℝ) + 1 ≤ 2 * k := by linarith
  have aux_sym_6142 : (0 : ℝ) ≤ k := by linarith
  have h_step_41279 : (0 : ℝ) ≤ σ' := by linarith
  set W : ℝ := (k : ℝ) ^ 2 * σ' * sc.T * t with h_step_33335
  have h_step_30850 : 0 ≤ W := by
    rw [h_step_33335]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) h_step_41279) aux_sym_4786.le) aux_sym_9449.le
  have hs1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 ≤ 40 * W := by
    have a1 : ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) ≤ (2 * k) * (5 * ((k * σ') * t)) := by gcongr
    calc ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 ≤ (2 * k) * (5 * ((k * σ') * t)) * (4 * sc.T) :=
          mul_le_mul a1 h_step_55190 h_step_341 (mul_nonneg (by linarith) (mul_nonneg (by norm_num)
            (mul_nonneg (mul_nonneg aux_sym_6142 h_step_41279) aux_sym_9449.le)))
      _ = 40 * W := by rw [h_step_33335]; ring
  have h_step_25719 : aux_sym_924 ≤ 10 * (k * σ') * sc.T := h_step_28932.trans (by gcongr)
  have h_step_34195 : η ≤ 5 * (k * σ') := h_step_45508.trans (by gcongr)
  have aux_sym_4074 : t * (((k : ℝ) + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * t)) ≤ 32 * W := by
    have a1 : aux_sym_924 + η + ((σ' : ℝ) + hi) * t ≤ 16 * (k * σ') * sc.T := by
      have : ((σ' : ℝ) + hi) * t ≤ (k * σ') * 1 := mul_le_mul h_step_45126 (by linarith) aux_sym_9449.le (by positivity)
      have h_step_54889 : (0 : ℝ) ≤ k * σ' := by positivity
      have := mul_le_mul_of_nonneg_left aux_sym_9572 h_step_54889
      linarith
    have a2 : ((k : ℝ) + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * t) ≤ (2 * k) * (16 * (k * σ') * sc.T) :=
      mul_le_mul aux_sym_6640 a1 (by
        have h1 := mul_nonneg h_step_31340 aux_sym_9449.le; have h2 := mul_nonneg h_step_31340 aux_sym_4786.le
        rw [h_step_39439]; linarith) (by linarith)
    calc t * (((k : ℝ) + 1) * (aux_sym_924 + η + ((σ' : ℝ) + hi) * t)) ≤ t * ((2 * k) * (16 * (k * σ') * sc.T)) :=
          mul_le_mul_of_nonneg_left a2 aux_sym_9449.le
      _ = 32 * W := by rw [h_step_33335]; ring
  have aux_sym_3753 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : (1 : ℝ) ≤ k)) h_step_14561
  have h_step_49251 : t * aux_sym_4386 ≤ 4 * W := by
    calc t * aux_sym_4386 ≤ t * (4 * sc.T) := mul_le_mul_of_nonneg_left h_step_55190 aux_sym_9449.le
      _ ≤ 4 * W := by
          have := mul_le_mul_of_nonneg_right aux_sym_3753 (mul_nonneg aux_sym_4786.le aux_sym_9449.le)
          rw [h_step_33335]; linarith
  have h_step_6837 : (h_step_46425 + aux_sym_4386) * aux_sym_5432 ≤ 264 * W := by
    have a1 : h_step_46425 + aux_sym_4386 ≤ 24 * ((k : ℝ) ^ 2 * σ' * sc.T) := by
      have aux_sym_8407 : h_step_46425 ≤ (2 * k) * (10 * (k * σ') * sc.T) := h_step_1937.trans (mul_le_mul aux_sym_6640 h_step_25719 (by
        have h2 := mul_nonneg h_step_31340 aux_sym_4786.le; rw [h_step_39439]; linarith) (by linarith))
      have aux_sym_6691 : aux_sym_4386 ≤ 4 * ((k : ℝ) ^ 2 * σ' * sc.T) := h_step_55190.trans (by
        have := mul_le_mul_of_nonneg_right aux_sym_3753 aux_sym_4786.le
        linarith)
      linarith
    calc (h_step_46425 + aux_sym_4386) * aux_sym_5432 ≤ (24 * ((k : ℝ) ^ 2 * σ' * sc.T)) * (11 * t) := mul_le_mul a1 h_step_4308 h_step_31328 (by
          have := mul_nonneg (mul_nonneg (sq_nonneg (k : ℝ)) h_step_41279) aux_sym_4786.le; linarith)
      _ = 264 * W := by rw [h_step_33335]; ring
  have h_step_39230 : aux_sym_5432 ^ 2 / 2 ≤ 61 * W := by
    have a1 : aux_sym_5432 ^ 2 ≤ (11 * t) ^ 2 := pow_le_pow_left₀ h_step_31328 h_step_4308 2
    have a2 : (11 * t) ^ 2 ≤ 121 * t := by
      have := mul_le_mul_of_nonneg_left aux_sym_799 aux_sym_9449.le
      have e : (11 * t) ^ 2 = 121 * (t * t) := by ring
      linarith
    have a3 : t ≤ W := by
      rw [h_step_33335]
      have h1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * σ' * sc.T := one_le_mul_of_one_le_of_one_le aux_sym_3753 aux_sym_9572
      have := mul_le_mul_of_nonneg_right h1 aux_sym_9449.le
      linarith
    linarith
  have h_step_52984 : √(4 * (D'.aux_sym_5734 : ℝ) * K) * aux_sym_4386 ≤ 4 * W := by
    calc √(4 * (D'.aux_sym_5734 : ℝ) * K) * aux_sym_4386 ≤ t * aux_sym_4386 := mul_le_mul_of_nonneg_right h_step_49918 h_step_341
      _ ≤ 4 * W := h_step_49251
  have h_step_54597 : 401 * W ≤ k * σ' * (sc.T ^ c₁)⁻¹ := by
    rw [htc, h_step_33335]
    have a1 : 401 * sc.T ^ 2 ≤ sc.T ^ 8 := by
      have : sc.T ^ 8 = sc.T ^ 2 * sc.T ^ 6 := by ring
      rw [this]
      have aux_sym_10106 : (401 : ℝ) ≤ sc.T ^ 6 := by
        have := pow_le_pow_left₀ (by norm_num) h_step_49552 6
        norm_num at this; linarith
      have := mul_le_mul_of_nonneg_left aux_sym_10106 (sq_nonneg sc.T)
      linarith
    have a2 : (k : ℝ) ^ 2 * σ' * sc.T * t ≤ k * σ' * sc.T ^ 2 * t := by
      have h1 : (k : ℝ) ^ 2 ≤ k * sc.T := by rw [sq]; exact mul_le_mul_of_nonneg_left h_step_42454 aux_sym_6142
      have h_step_44830 : (0 : ℝ) ≤ σ' * sc.T * t := mul_nonneg (mul_nonneg h_step_41279 aux_sym_4786.le) aux_sym_9449.le
      have := mul_le_mul_of_nonneg_right h1 h_step_44830
      have e1 : (k : ℝ) ^ 2 * σ' * sc.T * t = (k : ℝ) ^ 2 * (σ' * sc.T * t) := by ring
      have e2 : (k : ℝ) * σ' * sc.T ^ 2 * t = (k * sc.T) * (σ' * sc.T * t) := by ring
      linarith
    have a3 : 401 * (k * σ' * sc.T ^ 2 * t) ≤ k * σ' * (sc.T ^ 8 * t) := by
      have h_step_48797 : (0 : ℝ) ≤ k * σ' * t := mul_nonneg (mul_nonneg aux_sym_6142 h_step_41279) aux_sym_9449.le
      have := mul_le_mul_of_nonneg_right a1 h_step_48797
      have e1 : 401 * ((k : ℝ) * σ' * sc.T ^ 2 * t) = 401 * sc.T ^ 2 * (k * σ' * t) := by ring
      have e2 : (k : ℝ) * σ' * (sc.T ^ 8 * t) = sc.T ^ 8 * (k * σ' * t) := by ring
      linarith
    linarith
  have h_step_10752 : 14 * ((k : ℝ) + 1) * aux_sym_4386 + 2 * Fintype.card Pl ≤
      c * Θ ^ 2 * (Fintype.card σ * (hi * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + k)) / 2 := by
    have h_step_12348 : 2 * Fintype.card Pl + Fintype.card h_step_43816 = Fintype.card σ := by
      have := Fintype.card_congr e
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at this
      omega
    have h_step_36657 : 0 < Fintype.card σ → 1 ≤ Θ := fun hpos => by
      obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.mp hpos
      have h_step_17494 : sc.T ≤ (Q α : ℝ) := by
        have h1 := hC.fld_374 α
        have h2 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (N α))
        have h3 : sc.T ≤ sc.T ^ c := le_self_pow₀ aux_sym_9572 (by omega)
        have h4 := mul_le_mul h2 h3 aux_sym_4786.le (by positivity)
        linarith
      have h1 : 1 ≤ Real.log (Q α) := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans (h_step_49552.trans h_step_17494)
      exact h1.trans (h_step_49063 α)
    exact DistLogNs5.log_le_lem_581 aux_sym_9068 (by omega) (by omega) (by linarith) h_step_341 h_step_22233 (Nat.cast_nonneg _) h_step_36657
      (h_step_5841 s h_step_53213 B' Z hU).1
  have e1 : ((k : ℝ) + 1) * (η + ((σ' : ℝ) + hi) * t) * aux_sym_4386 =
      4 * (((k : ℝ) + 1) * aux_sym_4386) + ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 := by rw [h_step_55017]; ring
  have e2 : aux_sym_4386 * (((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t) + 10)) =
      10 * (((k : ℝ) + 1) * aux_sym_4386) + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 := by ring
  have aux_sym_7858 : ((k : ℝ) + 1) * (2 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 + ((k : ℝ) + 1) * (3 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 =
      ((k : ℝ) + 1) * (5 * (((σ' : ℝ) + hi) * t)) * aux_sym_4386 := by ring
  have aux_sym_755 : 14 * ((k : ℝ) + 1) * aux_sym_4386 = 14 * (((k : ℝ) + 1) * aux_sym_4386) := by ring
  have hdn := mul_le_mul_of_nonneg_left aux_sym_7270 h_step_341
  linarith [h_step_7688, h_step_45571, hdn, e1, e2, aux_sym_7858, aux_sym_755, hs1, aux_sym_4074, h_step_6837, h_step_39230, h_step_52984, h_step_54597, h_step_10752]

end aux_sym_10207.AuxNs124.AuxNs1530
