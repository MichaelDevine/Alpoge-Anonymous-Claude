module

public import Proofs.Measure.MeasureNnreal12
public import Proofs.Metric.ZmodDistLog2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureDetNs2

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

theorem swap (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) →
      (∀ u, (|ν u| : ℝ) ≤ H) → ∀ (σ' : ℝ≥0), 1 ≤ σ' → ∀ hi : ℝ, (σ' : ℝ) ≤ hi → 4 * hi ≤ k * σ' →
    ∀ R : ℕ, ((σ' : ℝ) + hi) * sc.G + 2 ≤ R → (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
    ∀ D : aux_sym_10033.AuxStruct29 w.A.M (k + 1), (∀ u, D.R u = R) →
      (∀ u : Fin k, D.z u.castSucc = aux_sym_10033.aux_decl_664 R (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z))) →
      D.z (Fin.last k) = aux_sym_10033.aux_decl_664 R (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) →
    ∃ D' : aux_sym_10033.AuxStruct29 w.A.M (k + 1), D'.g = D.g ∧ (∀ u, D'.R u = R) ∧ (∀ u, w.A.AuxNs1526 (D'.z u)) ∧
      (∀ u, w.d.D (D'.z u) ≤ ((σ' : ℝ) + hi) * sc.G ^ 20) ∧
      (∀ u : Fin k, dist (D'.z u.castSucc) (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4) ∧
      dist (D'.z (Fin.last k)) (hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ hi.toNNReal • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ≤ hi * (sc.T ^ c₁)⁻¹ + 4 ∧
      ∀ u, dist (D.z u) (D'.z u) ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
  classical
  obtain ⟨h_step_49064, h_step_37913⟩ := AuxNs6573.nnreal_le_lem_2 hS c₁
  refine ⟨max h_step_49064 (max c₁ 30), ?_⟩
  intro c hc w sc g h_step_5876 h_step_32086 Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ aux_sym_4628 hCS J k ν hk hν σ' hσ' hi h_step_12572 hhi R
    hR1 h_step_45356 h_step_2433 B' Z h_step_10233 D h_step_3064 hDz h_step_4751
  have hc1 : h_step_49064 ≤ c := le_trans (le_max_left _ _) hc
  have h_step_54940 : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_step_5857 : 30 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_5876.2.2.2.1
  have h_step_12396 : sc.T ^ c ≤ sc.G := by
    refine le_trans ?_ h_step_32086
    exact pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have h_step_10706 : sc.T ^ c₁ ≤ sc.G ^ 4 :=
    le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_54940) (le_trans h_step_12396 (le_self_pow₀ aux_sym_4939 (by norm_num)))
  have h_step_54424 : sc.T ^ 30 ≤ sc.G := le_trans (pow_le_pow_right₀ aux_sym_9572 h_step_5857) h_step_12396
  have h_step_37721 : (sc.G ^ 4)⁻¹ ≤ (sc.T ^ c₁)⁻¹ := inv_anti₀ (by positivity) h_step_10706
  have h_step_6475 : (0 : ℝ) ≤ (sc.T ^ c₁)⁻¹ := by positivity
  have h_step_6791 : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_9572)
  have h_step_55271 : (sc.G ^ 4)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_4939)
  have h_step_17555 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T := by
    have h := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 : ℝ) / 100 ≤ 1)
    rwa [Real.rpow_one] at h
  have h_step_26163 : (0 : ℝ) ≤ σ' := NNReal.coe_nonneg σ'
  have h_step_24565 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ'
  have aux_sym_8999 : 0 ≤ hi := le_trans h_step_26163 h_step_12572
  have h_step_9794 : (σ' : ℝ) ≤ sc.G ^ 2 := by
    have h5 : (0 : ℝ) < sc.G ^ 5 := by positivity
    have h7 : sc.G ^ 2 * sc.G ^ 5 = sc.G ^ 7 := by ring
    have : (σ' : ℝ) * sc.G ^ 5 ≤ sc.G ^ 2 * sc.G ^ 5 := by linarith
    exact le_of_mul_le_mul_right this h5
  have h_step_515 : (k : ℝ) ≤ sc.G := le_trans hk (le_trans h_step_17555 h_step_41943)
  have h_step_16452 : (k : ℝ) * σ' ≤ sc.G ^ 3 := by
    calc (k : ℝ) * σ' ≤ sc.G * sc.G ^ 2 := mul_le_mul h_step_515 h_step_9794 h_step_26163 (by linarith)
      _ = sc.G ^ 3 := by ring
  have h_step_17209 : hi ≤ sc.G ^ 3 := by linarith
  have hti : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ aux_sym_8999
  obtain ⟨h_step_11954, h_step_18853, h_step_55531⟩ := aux_sym_3104.mp h_step_10233
  have hfo : ∀ {M : σ → ℕ} (V : aux_sym_1797 → Box M), auxDef_10189 (zmodDef_73 e V) V := fun V ω ω' h => by
    show (fun x => V ω (aux_sym_8068 e x)) = (fun x => V ω' (aux_sym_8068 e x))
    rw [h]
  have hind : Indep (zmodDef_73 e Z) (zmodDef_73 e B') := h_step_55531.symm.mono (hfo Z) (hfo B')
  have h_step_44038 : Fintype.card (Pl ⊕ h_step_43816) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h ⊢
    omega
  have h_step_5177 : ∀ {M : σ → ℕ} [∀ α, NeZero (M α)], (∀ α, Real.log (M α) ≤ sc.T / 100) →
      ∀ V : aux_sym_1797 → Box M, Loc V → H (zmodDef_73 e V) ≤ sc.T ^ 2 := by
    intro M _ hM V hV
    have hL : Loc (zmodDef_73 e V) := hV.aux_decl_1006 (hfo V)
    refine le_trans (aux_sym_9833.log_card_le_lem_38 hL) ?_
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    rw [Nat.cast_prod, Real.log_prod (fun x _ => Nat.cast_ne_zero.mpr (NeZero.ne _))]
    have aux_sym_5417 : ∀ x : Pl ⊕ h_step_43816, Real.log (M (aux_sym_8068 e x)) ≤ sc.T / 100 := fun x => hM _
    refine le_trans (Finset.sum_le_sum fun x _ => aux_sym_5417 x) ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_step_43986 : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ sc.T := by
      have h := hCS.card_le
      have h' : (Fintype.card (Pl ⊕ h_step_43816) : ℝ) ≤ Fintype.card σ := by exact_mod_cast h_step_44038
      linarith
    have aux_sym_4786 : (0 : ℝ) ≤ sc.T / 100 := by positivity
    calc (Fintype.card (Pl ⊕ h_step_43816) : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
          mul_le_mul_of_nonneg_right h_step_43986 aux_sym_4786
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_step_33088 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
    intro α
    have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_step_3798 : (N α : ℝ) ≤ Q α := by
      have h1 := hCS.fld_374 α
      have h2 : (N α : ℝ) ≤ N α * sc.T ^ c := le_mul_of_one_le_right aux_sym_6804.le (one_le_pow₀ aux_sym_9572)
      linarith
    exact le_trans (Real.log_le_log aux_sym_6804 h_step_3798) (hCS.log_fld_21 α)
  obtain ⟨hsum, h_step_35960⟩ := AuxNs6573.eq_of_nnreal_lem_211 w (zmodDef_73 e Z) (zmodDef_73 e B') hind.1 hind.2.1 hind hT h_step_54424
    (h_step_5177 h_step_33088 Z h_step_18853.1) (h_step_5177 hCS.log_fld_21 B' h_step_11954.1) hi.toNNReal (by rw [hti]; exact h_step_17209)
  have h_step_27389 : ((hi.toNNReal : ℝ≥0) : ℝ) * (sc.G / 2 + (sc.G ^ 4)⁻¹) + 4 ≤ R := by
    rw [hti]
    have h1 : hi * (sc.G ^ 4)⁻¹ ≤ hi := mul_le_of_le_one_right aux_sym_8999 h_step_55271
    have h2 : 100 * hi ≤ hi * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) aux_sym_8999
      linarith
    have h3 : 100 ≤ (σ' : ℝ) * sc.G := by
      have := mul_le_mul h_step_24565 (show (100 : ℝ) ≤ sc.G by linarith) (by norm_num) h_step_26163
      linarith
    have h4 : hi * (sc.G / 2 + (sc.G ^ 4)⁻¹) = hi * sc.G / 2 + hi * (sc.G ^ 4)⁻¹ := by ring
    have h5 : ((σ' : ℝ) + hi) * sc.G = σ' * sc.G + hi * sc.G := by ring
    linarith
  have h_step_30316 : 1 ≤ hi.toNNReal := by
    rw [← NNReal.coe_le_coe, hti, NNReal.coe_one]
    linarith
  obtain ⟨aux_sym_2279, h_step_17947, h_step_40216, h_step_54277, h_step_40173, h_step_2928⟩ := AuxNs6573.aux_lem_24895 h_step_35960 h_step_30316 h_step_27389
  rw [hti] at h_step_54277 h_step_40173 h_step_2928
  rw [← hsum] at h_step_40173 h_step_2928
  have h_step_20973 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) + 4 ≤ R := by
    have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h1 : (σ' : ℝ) * sc.G ^ 5 = σ' * sc.G ^ 4 * sc.G := by ring
    have h2 : 100 * ((σ' : ℝ) * sc.G ^ 4) ≤ σ' * sc.G ^ 4 * sc.G := by
      have := mul_le_mul_of_nonneg_left (show (100 : ℝ) ≤ sc.G by linarith) (by positivity : (0 : ℝ) ≤ σ' * sc.G ^ 4)
      linarith
    have h3 : (σ' : ℝ) ≤ σ' * sc.G ^ 4 := le_mul_of_one_le_right h_step_26163 aux_sym_4670
    have h4 : (σ' : ℝ) * (sc.T ^ c₁)⁻¹ ≤ σ' := mul_le_of_le_one_right h_step_26163 h_step_6791
    have h5 : (σ' : ℝ) * (sc.G ^ 4 + (sc.T ^ c₁)⁻¹) = σ' * sc.G ^ 4 + σ' * (sc.T ^ c₁)⁻¹ := by ring
    linarith
  have hfin : ∀ u : Fin k, ∃ z : w.A.M.F, aux_sym_10033.AuxNs2652 z R ∧ w.A.AuxNs1526 z ∧ w.d.D z ≤ ((σ' : ℝ) + hi) * sc.G ^ 20 ∧
      dist z (σ' • (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν u) N).Y (aux_sym_352 B' Z)) ≤ σ' * (sc.T ^ c₁)⁻¹ + 4 ∧
      dist (D.z u.castSucc) z ≤ 3 * (((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) + 10 := by
    intro u
    have h_step_50180 := h_step_37913 c hc1 w sc g h_step_5876 h_step_32086 e st m l L q₀ N Q aux_sym_4628 hCS J (ν u) (hν u) (aux_sym_352 B' Z) h_step_10233
    obtain ⟨z, hzI, h_step_10735, h_step_11302, h_step_43703, h_step_49849⟩ := AuxNs6573.aux_lem_24895 h_step_50180 hσ' h_step_20973
    refine ⟨z, hzI, h_step_10735, ?_, h_step_43703, ?_⟩
    · exact le_trans h_step_11302 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [hDz u, dist_comm]
      have h := mul_le_mul_of_nonneg_right (show (σ' : ℝ) ≤ σ' + hi by linarith) h_step_6475
      linarith
  choose aux_sym_8275 hzf using hfin
  set z' : Fin (k + 1) → w.A.M.F := fun v => Fin.lastCases (motive := fun _ => w.A.M.F) aux_sym_2279 aux_sym_8275 v with hz'
  have h_step_8231 : z' (Fin.last k) = aux_sym_2279 := by simp [hz']
  have aux_sym_1439 : ∀ u : Fin k, z' u.castSucc = aux_sym_8275 u := fun u => by simp [hz']
  have hint : ∀ v, aux_sym_10033.AuxNs2652 (z' v) (D.R v) := by
    intro v
    rw [h_step_3064 v]
    refine Fin.lastCases ?_ (fun u => ?_) v
    · rw [h_step_8231]; exact h_step_17947
    · rw [aux_sym_1439]; exact (hzf u).1
  refine ⟨⟨D.g, D.det, D.aux_sym_6434, z', D.R, hint⟩, rfl, h_step_3064, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.A.AuxNs1526 (z' (Fin.last k))
      rw [h_step_8231]; exact h_step_40216
    · show w.A.AuxNs1526 (z' u.castSucc)
      rw [aux_sym_1439]; exact (hzf u).2.1
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show w.d.D (z' (Fin.last k)) ≤ _
      rw [h_step_8231]
      exact le_trans h_step_54277 (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · show w.d.D (z' u.castSucc) ≤ _
      rw [aux_sym_1439]; exact (hzf u).2.2.1
  · intro u
    show dist (z' u.castSucc) _ ≤ _
    rw [aux_sym_1439]; exact (hzf u).2.2.2.1
  · show dist (z' (Fin.last k)) _ ≤ _
    rw [h_step_8231]
    have h := mul_le_mul_of_nonneg_left h_step_37721 aux_sym_8999
    linarith
  · intro v
    refine Fin.lastCases ?_ (fun u => ?_) v
    · show dist (D.z (Fin.last k)) (z' (Fin.last k)) ≤ _
      rw [h_step_8231, h_step_4751, dist_comm]
      have h1 := mul_le_mul_of_nonneg_left h_step_37721 aux_sym_8999
      have h2 := mul_le_mul_of_nonneg_right (show hi ≤ (σ' : ℝ) + hi by linarith) h_step_6475
      linarith
    · show dist (D.z u.castSucc) (z' u.castSucc) ≤ _
      rw [aux_sym_1439]; exact (hzf u).2.2.2.2

end aux_sym_10207.AuxNs124.MeasureDetNs2
