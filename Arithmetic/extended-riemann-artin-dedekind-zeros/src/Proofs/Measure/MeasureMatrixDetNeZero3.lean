module
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Metric.ZmodDistSqrtLe
public import Proofs.Measure.MeasureDetDistNeZero2
public import Proofs.Measure.MeasureZmodNnreal14
public import Proofs.Measure.MeasureDistLogNeZero7
public import Proofs.Measure.MeasureLogNnrealEqZero
public import Proofs.Measure.MeasureDistNnrealLe4
public import Proofs.Measure.MeasureIntegrableIntegralLe56
public import Proofs.Measure.MeasureMatrixDetEq17
public import Proofs.Measure.MeasureZmodDist9
public import Proofs.General.AuxLemmas1424
public import Proofs.Measure.MeasurePolyMatrixEq14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.AuxNs3147

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

set_option maxHeartbeats 800000 in
theorem aux_sym_3699 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (aux_sym_8064 : ℝ), 2 ≤ aux_sym_8064 → auxDef_2464 e N 1 aux_sym_8064 → ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
      sc.n * Real.log sc.Y ≤ Θ → Real.log H ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k → (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0 ∧ ν u ≠ 1) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : aux_sym_1797 → Box N), AuxNs2909 Z →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M k, (∀ u, D.g u = aux_sym_3825 (ν u)) → (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ (ℓ : Nat.Primes) (q : ℕ), ∑ v : ZMod ℓ, aux_sym_83 ℓ D.aux_sym_228 v q ≤
        Θ ^ c * Fintype.card σ * (k * hi * σ' * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
          k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨aux_sym_6769, hC⟩ := dist_nnreal_le_lem_18 hS 1
  obtain ⟨aux_sym_6792, hP⟩ := dist_log_ne_zero_lem_7 hS 1
  obtain ⟨aux_sym_2016, hI⟩ := dist_log_ne_zero_lem_3 hS 1
  obtain ⟨cF, hF⟩ := dist_log_ne_zero_lem_4 hS
  refine ⟨aux_sym_6769 + aux_sym_6792 + aux_sym_2016 + cF + (cF + 2) + 300 * (100 * (aux_sym_6792 + aux_sym_2016 + 1)) + 10, fun c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ _ e st
    m l L q₀ N Q _ _ H h_step_10179 lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ h_step_55190 hH h_step_45884 J k ν hν aux_sym_9068 h_step_33949 h_step_11153 h_step_53001 σ' hσ1 h_step_41347 h_step_13805
    hΛ Z aux_sym_5944 D h_step_5815 h_step_3064 hDz ℓ q => ?_⟩
  classical
  obtain ⟨h_step_49552, h_step_17974, h_step_33655, h_step_8675, hn, h_step_16735⟩ := MeasureZmodNs127.aux_lem_14300 (by omega) hR hσ1 h_step_45884 h_step_55190 hΛ
  have h_step_11944 : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc' =>
    le_trans (pow_le_pow_right₀ h_step_17974 hc') hG
  have h_step_4456 : ∀ c' : ℕ, c' ≤ c → AuxNs5511 c' sc g e st m l L q₀ N Q H := fun c' hc' =>
    MeasureZmodNs127.of_nnreal_lem_198 hc' h_step_49552 h_step_17974 h_step_33655 h_step_10179
  have h_step_51115 : ∀ c' : ℕ, c' ≤ c → AuxNs1240 c' sc g := fun c' hc' => AuxNs1240.mono hc' hR
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_step_49552
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hM1 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  have h_step_14561 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have aux_sym_6640 : (1 : ℝ) ≤ k := by exact_mod_cast (le_trans (by norm_num) aux_sym_9068)
  have h_step_45949 : (σ' : ℝ) ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := by
    calc (σ' : ℝ) = (σ' : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (σ' : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le h_step_14561 (by norm_num)
  have h_step_54627 : (0 : ℝ) < lo := lt_of_lt_of_le zero_lt_one (le_trans h_step_14561 h_step_41347)
  have h_step_5248 : 0 ≤ hi := le_trans h_step_54627.le hlh
  have h_step_23845 : (0 : ℝ) ≤ Θ := by linarith
  have h_step_6656 : (1 : ℝ) ≤ H := h_step_10179.aux_sym_6723
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ((100 * (aux_sym_6792 + aux_sym_2016 + 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = Θ ^ (cF + 2) := ⟨_, rfl⟩
  have h_step_7054 : Θ ^ 2 ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_48871 : Θ ^ cF ≤ Φ := by rw [hΦ]; exact pow_le_pow_right₀ (by linarith) (by omega)
  have h_step_21463 : (0 : ℝ) ≤ Θ ^ cF := pow_nonneg h_step_23845 _
  have hKP : 16 * (aux_sym_6792 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg aux_sym_2016 : (0 : ℝ) ≤ aux_sym_2016)]
  have hKI : 16 * (aux_sym_2016 : ℝ) + 3 ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg aux_sym_6792 : (0 : ℝ) ≤ aux_sym_6792)]
  have h_step_34315 : (100 : ℝ) ≤ K := by rw [hK]; push_cast; linarith [(Nat.cast_nonneg aux_sym_6792 : (0 : ℝ) ≤ aux_sym_6792),
    (Nat.cast_nonneg aux_sym_2016 : (0 : ℝ) ≤ aux_sym_2016)]
  have h_step_33362 : AuxNs6315.Std k σ' lo hi (Fintype.card σ) Θ sc.T (√(10 * Real.log aux_sym_8064 / aux_sym_8064))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) Φ K :=
    ⟨aux_sym_6640, h_step_14561, h_step_45949, hM1, h_step_8675, h_step_49552, h_step_7054, h_step_54627, hlh, h_step_13805, Real.sqrt_nonneg _, h_step_34315⟩
  obtain ⟨err, h_step_51165⟩ : ∃ err : ℝ, err = K * Φ * Fintype.card σ *
      AuxNs6315.aux_sym_1028 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log aux_sym_8064 / aux_sym_8064)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := ⟨_, rfl⟩
  have h_step_37485 := AuxNs6315.aux_le_lem_485 h_step_33362
  have h_step_45179 : 0 ≤ err := by
    rw [h_step_51165]; exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) h_step_37485
  obtain ⟨hS0, hSn⟩ := card_le_of_nnreal_lem_16 sc.n st h_step_54627 hsupp h_step_53483 h_step_10179.le_one
  have h_step_21847 : nnrealSumDef_5 sc.n st ≤ Fintype.card σ * Θ :=
    le_trans hSn (mul_le_mul_of_nonneg_left hn (by linarith))
  have h_step_33942 : -(Fintype.card σ * Θ * hi) ≤ nnrealSumDef_3 e sc.n st := by
    have h1 := card_le_of_nnreal_lem_6 e sc.n st h_step_54627 h_step_5248 hsupp h_step_10179.le_one
    have h2 : (Fintype.card σ : ℝ) * sc.n * hi ≤ Fintype.card σ * Θ * hi :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by linarith)) h_step_5248
    linarith
  obtain ⟨h_step_17005, h_step_55389, h_step_27702⟩ := sum_le_of_nnreal_lem_16 e sc.n st
  have he₀ : (0 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := by positivity
  have h_step_50301 : (2 : ℝ) ≤ 2 + (σ' : ℝ) / sc.T ^ 2 := le_add_of_nonneg_right (by positivity)
  have h_step_28445 : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y Z) ^ 2 ≤ nnrealSumDef_5 sc.n st + sc.T⁻¹ := by
    intro u hu
    have h := (hC aux_sym_6769 le_rfl w sc g (h_step_51115 aux_sym_6769 (by omega)) (h_step_11944 aux_sym_6769 (by omega)) e st m l L q₀ N Q H
      (h_step_4456 aux_sym_6769 (by omega)) J u hu).2.1 Z aux_sym_5944
    rw [pow_one] at h
    linarith [(abs_le.1 h).2]
  obtain ⟨B₀, hB₀⟩ := aux_exists_lem_117 aux_sym_5944
  have htop : B₀.top w.A.toAuxStruct53 = aux_sym_9505 w.A.toAuxStruct53 Z := hB₀.top
  have h_step_3798 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have h1 := h_step_10179.fld_374 α
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ aux_sym_9572
    have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
    exact Real.log_le_log aux_sym_6804 (le_trans (le_mul_of_one_le_right aux_sym_6804.le h2) h1)
  have hlc : Real.log (Fintype.card (aux_sym_5838.Box N)) ≤ Fintype.card σ * Θ :=
    MeasureZmodNs127.log_card_le_lem_48 N fun α => (h_step_3798 α).trans (hQ α)
  have h_step_10844 : Real.log (Fintype.card (aux_sym_5838.Box N)) ≤ sc.T ^ 2 := by
    have h1 := MeasureZmodNs127.log_card_le_lem_48 (Θ := sc.T / 100) N fun α => (h_step_3798 α).trans (h_step_10179.log_fld_21 α)
    have h2 : (Fintype.card σ : ℝ) ≤ sc.T :=
      le_trans h_step_10179.card_le (by
        calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
          _ = sc.T := Real.rpow_one _)
    have h3 := mul_le_mul_of_nonneg_right h2 (by linarith : (0 : ℝ) ≤ sc.T / 100)
    linarith [sq_nonneg sc.T]
  have h_step_2281 : aux_sym_2804 (B₀.top w.A.toAuxStruct53) ^ 2 ≤ Real.log (Fintype.card (aux_sym_5838.Box N)) := by
    have h := log_card_le_lem_87 w B₀ Z hB₀ aux_sym_5944 id
    rw [htop]; exact h
  have h_step_29145 : aux_sym_2804 (B₀.aux_sym_191 w.A.toAuxStruct53) ^ 2 ≤ Fintype.card σ * Θ := by
    rw [aux_eq_lem_2182]; exact h_step_2281.trans hlc
  have h_step_50916 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ^ 2 ≤ Fintype.card σ * Θ :=
    (log_card_le_lem_87 w B₀ Z hB₀ aux_sym_5944 (fun b x => b (aux_sym_8068 e x))).trans hlc
  have h_step_28102 : ∀ v : ℤ, aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ^ 2 ≤ Fintype.card σ * Θ := fun v =>
    (log_card_le_lem_87 w B₀ Z hB₀ aux_sym_5944 (fun b π => e.aux_sym_4519 v b (e.up π))).trans hlc
  obtain ⟨R₁, hR₁⟩ := dist_le_lem_341 w (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z))
  obtain ⟨R₂, hR₂⟩ := dist_le_lem_341 w (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((0 : ℕ) : ℤ) Z))
  obtain ⟨R₃, h_step_44588⟩ := dist_le_lem_341 w (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((1 : ℕ) : ℤ) Z))
  obtain ⟨R, h_step_40938⟩ : ∃ R : ℕ, R = R₁ + R₂ + R₃ := ⟨_, rfl⟩
  have h_step_33282 : dist (aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)))
      (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ≤ 2 := by
    rw [dist_comm]; exact hR₁ R (by omega)
  have hxd : ∀ v : Fin 2, dist (aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)) ≤ 2 := by
    intro v
    rw [dist_comm]
    fin_cases v
    · exact hR₂ R (by omega)
    · exact h_step_44588 R (by omega)
  have h_step_3785 : (aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint ℚ)).det ≠ 0 := by
    simp [aux_sym_10033.aux_sym_439, Matrix.det_fin_two]
  have h_step_53706 : ∀ u, D.g u 0 0 * aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint ℚ) 0 1 ≠
      D.g u 0 1 * aux_sym_10033.aux_sym_439 (OnePoint.infty : OnePoint ℚ) 0 0 := by
    intro u; rw [h_step_5815 u]; simp [aux_sym_10033.aux_sym_439, aux_sym_3825]
  obtain ⟨h_step_6667, hgi, hzi, h_step_21673, h_step_19914, h_step_6136, h_step_27389⟩ := aux_sym_383 D (aux_sym_10033.aux_sym_439 OnePoint.infty) h_step_3785 h_step_53706
    (aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z))) R (aux_sym_10033.aux_lem_6400 R _)
  have aux_sym_9549 : ∀ v : Fin 2, ∃ D' : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u : Fin k, D'.g u.castSucc = D.g u) ∧
      (∀ u : Fin k, D'.z u.castSucc = D.z u) ∧ (∀ u : Fin k, D'.R u.castSucc = D.R u) ∧
      D'.g (Fin.last k) = aux_sym_3825 ((v : ℕ) : ℤ) ∧
      D'.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)) ∧
      D'.R (Fin.last k) = R := by
    intro v
    refine aux_sym_383 D (aux_sym_3825 ((v : ℕ) : ℤ)) (by simp [aux_sym_3825, Matrix.det_fin_two]) ?_ _ R (aux_sym_10033.aux_lem_6400 R _)
    intro u
    rw [h_step_5815 u]
    have h0 := (h_step_53001 u).1
    have h1 := (h_step_53001 u).2
    fin_cases v <;> simp [aux_sym_3825] <;> first | exact_mod_cast h0 | exact_mod_cast h1 |
      (intro h; exact h0 (by exact_mod_cast h.symm)) | (intro h; exact h1 (by exact_mod_cast h.symm))
  choose aux_sym_4569 h_step_13826 aux_sym_6080 h_step_37551 hgl h_step_8231 h_step_24145 using aux_sym_9549
  have h_step_16741 : ((0 : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
  have hz : ∀ u, (k : ℝ) ^ 2 * aux_sym_2804 (D.z u) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st) + err := by
    intro u
    have aux_sym_7077 := h_step_28445 (ν u) (h_step_11153 u)
    have hnz : aux_sym_2804 (D.z u) ≤ (σ' : ℝ) * aux_sym_2804 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) +
        (2 + (σ' : ℝ) / sc.T ^ 2) := by
      have h1 := MeasureZmodNs127.dist_le_lem_198 w (D.z u) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z)
      rw [aux_eq_lem_14871] at h1
      linarith [hDz u]
    rw [h_step_51165]
    exact AuxNs6315.aux_le_lem_9263 h_step_33362 hS0 h_step_21847 (aux_sym_6881 _) aux_sym_7077 (aux_sym_6881 _) hnz
  have aux_sym_10764 := hF cF le_rfl w sc g (h_step_51115 cF (by omega)) (h_step_11944 cF (by omega)) e st m l L q₀ N Q H (h_step_4456 cF (by omega))
    lo hi hsupp h_step_53483 hlh Θ hm hQ h_step_55190 h_step_45884 J ν hν aux_sym_9068 h_step_33949 h_step_11153 (fun u => (h_step_53001 u).1) σ' hσ1 h_step_41347 h_step_13805
    (h_step_16735 cF (by omega)) Z aux_sym_5944 D h_step_5815 h_step_3064 hDz (0, 1) h_step_16741
  have hh : aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 ≤ (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st) -
      2 * k * ((σ' : ℝ) * nnrealSumDef_3 e sc.n st) + err := by
    rw [h_step_51165]; exact AuxNs6315.aux_le_lem_3336 h_step_33362 h_step_21463 h_step_48871 aux_sym_10764
  have hδ : 2 * aux_sym_2804 (D.aux_sym_228.aux_sym_347 (0, 1)) ≤ err := by
    rw [h_step_51165]; exact AuxNs6315.aux_le_lem_6937 h_step_33362 hS0 h_step_21847 h_step_33942 h_step_21463 h_step_48871 (aux_sym_6881 _) aux_sym_10764
  have hinf : (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st) + 2 * k * hi * ((σ' : ℝ) * nnrealSumDef_20 e sc.n st) - err ≤
      aux_sym_2804 (h_step_6667.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
    have h_step_46744 := hI aux_sym_2016 le_rfl w sc g (h_step_51115 aux_sym_2016 (by omega)) (h_step_11944 aux_sym_2016 (by omega)) e st m l L q₀ N Q H
      (h_step_4456 aux_sym_2016 (by omega)) lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ J ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_13805
      (h_step_16735 aux_sym_2016 (by omega)) Z aux_sym_5944 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ 0 (by simp; linarith) (fun u h => (h_step_53001 u).1 h.symm)
      h_step_6667 (fun u => (hgi u).trans (h_step_5815 u)) (fun u => by rw [hzi u]; exact hDz u) h_step_19914
      (by rw [h_step_6136]; exact h_step_33282.trans h_step_50301)
    rw [pow_one, Int.cast_zero] at h_step_46744
    have aux_sym_6672 := MeasureZmodNs127.aux_le_lem_3577 w (h_step_6667.aux_sym_228.aux_sym_347 (0, 1))
      ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) 0 N).Y Z) (a := k * σ') (by positivity)
    have h_step_45958 := AuxNs6315.aux_le_lem_5173 h_step_33362 aux_sym_2016 (Nat.cast_nonneg _) hKI (h_step_28445 0 (by simp; linarith)) aux_sym_6672 h_step_46744
    rw [h_step_51165]; linarith
  have h_step_2030 : ∀ v s : ℤ, (v = 0 ∨ v = 1) → (s = 0 ∨ s = 1) → s ≠ v → ∀ h_step_11191 : aux_sym_10033.AuxStruct29 w.A.M (k + 1),
      (∀ u : Fin k, h_step_11191.g u.castSucc = D.g u) → (∀ u : Fin k, h_step_11191.z u.castSucc = D.z u) →
      h_step_11191.g (Fin.last k) = aux_sym_3825 v →
      dist (h_step_11191.z (Fin.last k)) (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z)) ≤ 2 →
      (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st) - 2 * k * ((σ' : ℝ) * nnrealSumDef_3 e sc.n st) +
        2 * k * lo * ((σ' : ℝ) * nnrealSumDef_16 e sc.n st) - err ≤ aux_sym_2804 (h_step_11191.aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
    intro v s h_step_33474 h_step_23173 aux_sym_4750 h_step_11191 aux_sym_8786 aux_sym_1439 h_step_20344 h_step_6087
    have h_step_6090 : ∀ u, s ≠ ν u := fun u h => by
      rcases h_step_23173 with h0 | h0
      · exact (h_step_53001 u).1 (h.symm.trans h0)
      · exact (h_step_53001 u).2 (h.symm.trans h0)
    have h_step_15461 : ∀ u, ν u ≠ v := fun u h => by
      rcases h_step_33474 with h0 | h0
      · exact (h_step_53001 u).1 (h.trans h0)
      · exact (h_step_53001 u).2 (h.trans h0)
    have h_step_53213 : (|s| : ℝ) ≤ H := by
      rcases h_step_23173 with h0 | h0 <;> subst h0 <;> simp <;> linarith
    have h_step_20695 := hP aux_sym_6792 le_rfl w sc g (h_step_51115 aux_sym_6792 (by omega)) (h_step_11944 aux_sym_6792 (by omega)) e st m l L q₀ N Q H
      (h_step_4456 aux_sym_6792 (by omega)) lo hi hsupp h_step_53483 hlh aux_sym_8064 h_step_34109 aux_sym_3898 Θ hm hQ J ν hν aux_sym_9068 h_step_33949 h_step_11153 σ' hσ1 h_step_41347 h_step_13805
      (h_step_16735 aux_sym_6792 (by omega)) Z aux_sym_5944 (2 + (σ' : ℝ) / sc.T ^ 2) he₀ s h_step_53213 h_step_6090 v h_step_33474 h_step_15461 aux_sym_4750 h_step_11191
      (fun u => (aux_sym_8786 u).trans (h_step_5815 u)) (fun u => by rw [aux_sym_1439 u]; exact hDz u) h_step_20344 (h_step_6087.trans h_step_50301)
    rw [pow_one] at h_step_20695
    have aux_sym_6672 := MeasureZmodNs127.aux_le_lem_3577 w (h_step_11191.aux_sym_228.aux_sym_347 ((s : ℚ), 1))
      ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) s N).Y Z) (a := k * σ') (by positivity)
    have h_step_45958 := AuxNs6315.aux_le_lem_5173 h_step_33362 aux_sym_6792 (Nat.cast_nonneg _) hKP (h_step_28445 s h_step_53213) aux_sym_6672
      (aux_sym_5421 := -nnrealSumDef_3 e sc.n st + lo * nnrealSumDef_16 e sc.n st) (by linarith)
    have hps : ((s : ℚ), (1 : ℚ)) ≠ 0 := fun h0 => one_ne_zero (congrArg Prod.snd h0)
    have hfeq : aux_sym_2804 (h_step_11191.aux_sym_228.aux_sym_347 ((s : ℚ), 1)) = aux_sym_2804 (h_step_11191.aux_sym_228.aux_sym_347 (0, 1)) := by
      rw [h_step_11191.aux_sym_228.aux_eq_lem_11738 hps, h_step_11191.aux_sym_228.aux_eq_lem_11738 h_step_16741]
    rw [← hfeq, h_step_51165]; linarith
  have aux_sym_6589 : ∀ v : Fin 2, (k : ℝ) ^ 2 * ((σ' : ℝ) ^ 2 * nnrealSumDef_5 sc.n st) - 2 * k * ((σ' : ℝ) * nnrealSumDef_3 e sc.n st) +
      2 * k * lo * ((σ' : ℝ) * nnrealSumDef_16 e sc.n st) - err ≤ aux_sym_2804 ((aux_sym_4569 v).aux_sym_228.aux_sym_347 (0, 1)) ^ 2 := by
    intro v
    fin_cases v
    · exact h_step_2030 _ 1 (Or.inl rfl) (Or.inr rfl) (by decide) (aux_sym_4569 0) (h_step_13826 0) (aux_sym_6080 0) (hgl 0)
        (by rw [h_step_8231 0]; exact hxd 0)
    · exact h_step_2030 _ 0 (Or.inr rfl) (Or.inl rfl) (by decide) (aux_sym_4569 1) (h_step_13826 1) (aux_sym_6080 1) (hgl 1)
        (by rw [h_step_8231 1]; exact hxd 1)
  have h_step_3921 : ∀ u : Fin k, -((σ' : ℝ) * ((∑ α, integralNnrealFinsetDef_3 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * aux_sym_2804 (B₀.aux_sym_191 w.A.toAuxStruct53) ≤ aux_sym_6129 (D.z u) (B₀.aux_sym_191 w.A.toAuxStruct53) := by
    intro u
    have hc3 := (hC aux_sym_6769 le_rfl w sc g (h_step_51115 aux_sym_6769 (by omega)) (h_step_11944 aux_sym_6769 (by omega)) e st m l L q₀ N Q H
      (h_step_4456 aux_sym_6769 (by omega)) J (ν u) (h_step_11153 u)).2.2.1 Z aux_sym_5944 B₀ hB₀ (h_step_2281.trans h_step_10844)
    rw [pow_one] at hc3
    have h1 := aux_le_lem_3977 (B₀.aux_sym_191 w.A.toAuxStruct53) (D.z u)
      (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z)
    have h2 := (abs_le.1 h1).1
    have e1 : aux_sym_6129 (B₀.aux_sym_191 w.A.toAuxStruct53) (D.z u) = aux_sym_6129 (D.z u) (B₀.aux_sym_191 w.A.toAuxStruct53) := aux_sym_876 _ _
    have e2 : aux_sym_6129 (B₀.aux_sym_191 w.A.toAuxStruct53) (σ' • (auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) =
        (σ' : ℝ) * aux_sym_6129 ((auxDef_11928 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y Z) (B₀.aux_sym_191 w.A.toAuxStruct53) := by
      rw [eq_of_nnreal_lem_359, aux_sym_876]
    have h3 := mul_le_mul_of_nonneg_left (hDz u) (aux_sym_6881 (B₀.aux_sym_191 w.A.toAuxStruct53))
    have h4 := mul_le_mul_of_nonneg_left hc3 (by positivity : (0 : ℝ) ≤ σ')
    linarith
  have hsum : (k : ℝ) * (-((σ' : ℝ) * ((∑ α, integralNnrealFinsetDef_3 sc.n (st α)) + sc.T⁻¹)) -
      (2 + (σ' : ℝ) / sc.T ^ 2) * aux_sym_2804 (B₀.aux_sym_191 w.A.toAuxStruct53)) ≤ ∑ u, aux_sym_6129 (D.z u) (B₀.aux_sym_191 w.A.toAuxStruct53) := by
    calc (k : ℝ) * (-((σ' : ℝ) * ((∑ α, integralNnrealFinsetDef_3 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * aux_sym_2804 (B₀.aux_sym_191 w.A.toAuxStruct53)) =
        ∑ _u : Fin k, (-((σ' : ℝ) * ((∑ α, integralNnrealFinsetDef_3 sc.n (st α)) + sc.T⁻¹)) -
          (2 + (σ' : ℝ) / sc.T ^ 2) * aux_sym_2804 (B₀.aux_sym_191 w.A.toAuxStruct53)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ u, aux_sym_6129 (D.z u) (B₀.aux_sym_191 w.A.toAuxStruct53) := Finset.sum_le_sum fun u _ => h_step_3921 u
  have hb := AuxNs6315.aux_le_lem_4501 h_step_33362 h_step_27702 (by linarith) (aux_sym_6881 _) h_step_29145 hsum
  have hny : aux_sym_2804 (aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z))) ≤
      hi * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) + 2 := by
    have h1 := MeasureZmodNs127.dist_le_lem_198 w (aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)))
      (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z))
    rw [aux_eq_lem_14871, Real.coe_toNNReal _ h_step_5248] at h1
    linarith
  have h_step_16070 := AuxNs6315.aux_le_lem_1143 h_step_33362 (aux_sym_6881 _) hny (aux_sym_6881 _) h_step_50916
  have hxn : ∀ v : Fin 2, aux_sym_2804 (aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z))) ^ 2 ≤
      err := by
    intro v
    have h1 := MeasureZmodNs127.dist_le_lem_198 w (aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)))
      (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z))
    rw [aux_eq_lem_14871, Real.coe_toNNReal _ h_step_54627.le] at h1
    have h2 := mul_le_mul_of_nonneg_right hlh (aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)))
    rw [h_step_51165]
    exact AuxNs6315.aux_le_lem_1143 h_step_33362 (aux_sym_6881 _) (by linarith [hxd v]) (aux_sym_6881 _) (h_step_28102 _)
  have h_step_10400 : ∀ v : Fin 2, w.A.auxDef_6224 ℓ (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ⊞₂
      w.A.auxDef_6224 ℓ (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)) = w.A.auxDef_6224 ℓ (B₀.top w.A.toAuxStruct53) := by
    intro v; rw [htop]; exact aux_sym_2252 e ℓ ((v : ℕ) : ℤ) Z aux_sym_5944
  have h_step_28292 : ((hi.toNNReal / lo.toNNReal : ℝ≥0) : ℝ) ≤ 19 / 10 := by
    rw [NNReal.coe_div, Real.coe_toNNReal _ h_step_5248, Real.coe_toNNReal _ h_step_54627.le, div_le_iff₀ h_step_54627]; linarith
  have aux_sym_11024 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248
  have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627.le
  have key := zmod_sum_le_of_dist_lem ℓ (by omega) D h_step_6667 aux_sym_4569 hgi hzi h_step_21673 h_step_13826 aux_sym_6080 h_step_37551 (Real.toNNReal_pos.mpr h_step_54627)
    (Real.toNNReal_le_toNNReal hlh) (by simpa using h_step_28292) (fun v : Fin 2 => aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z))
    (aux_eq_zero_lem_707 w ℓ B₀) h_step_10400 (le_max_right q (2 * R))
    (fun v : Fin 2 => aux_sym_10033.aux_decl_664 R (lo.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e ((v : ℕ) : ℤ) Z)))
    (aux_sym_10033.aux_lem_6400 R _) (fun v => aux_sym_10033.aux_lem_6400 R _) h_step_19914 h_step_6136 h_step_27389 hgl h_step_8231 h_step_24145 h_step_33282 hxd h_step_45179 hz hh
    (by rw [aux_sym_11024]; exact hinf) (by intro v; rw [h_step_21306]; exact aux_sym_6589 v) (by rw [aux_sym_11024, h_step_51165]; linarith)
    (by rw [h_step_51165]; exact h_step_16070) hxn (by linarith)
  have hcc : cF + 2 + 300 * (100 * (aux_sym_6792 + aux_sym_2016 + 1)) ≤ c := by linarith
  have habs := MeasureZmodNs127.aux_le_lem_1451 (K := 300 * (100 * (aux_sym_6792 + aux_sym_2016 + 1))) (a := cF + 2) (c := c) hcc h_step_8675
  push_cast at habs hK
  have h_step_42392 : AuxNs6315.aux_sym_1028 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log aux_sym_8064 / aux_sym_8064)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) =
      k * hi * σ' * √(10 * Real.log aux_sym_8064 / aux_sym_8064) + hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
        k ^ 2 * (σ' : ℝ) ^ 2 / sc.T := rfl
  have hMb : 0 ≤ (Fintype.card σ : ℝ) * AuxNs6315.aux_sym_1028 k σ' hi (Fintype.card σ) sc.T (√(10 * Real.log aux_sym_8064 / aux_sym_8064))
      ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := mul_nonneg (by linarith) h_step_37485
  have hfin : 300 * err ≤ Θ ^ c * Fintype.card σ * AuxNs6315.aux_sym_1028 k σ' hi (Fintype.card σ) sc.T
      (√(10 * Real.log aux_sym_8064 / aux_sym_8064)) ((σ' : ℝ) ^ ((3 : ℝ) / 2)) := by
    rw [h_step_51165, hK, hΦ]
    have := mul_le_mul_of_nonneg_right habs hMb
    linarith
  rw [← h_step_42392]
  calc ∑ v : ZMod ℓ, aux_sym_83 ℓ D.aux_sym_228 v q ≤ ∑ v : ZMod ℓ, aux_sym_83 ℓ D.aux_sym_228 v (max q (2 * R)) :=
        Finset.sum_le_sum fun v _ => aux_mono_lem_40 ℓ D.aux_sym_228 v (le_max_left _ _)
    _ ≤ 300 * err := key
    _ ≤ _ := hfin

end aux_sym_10207.AuxNs124.AuxNs3147
