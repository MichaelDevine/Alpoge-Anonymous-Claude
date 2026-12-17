module

public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasurableMeasureIntegrableLe73
public import Proofs.Measure.MeasureNnrealFinset5
public import Proofs.Measure.MeasureZmodNnrealLe6
public import Proofs.Measure.MeasureLogNnrealEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureIntegrableNs4

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

theorem log_card_eq_lem_11 {σ : Type} [Fintype σ] [DecidableEq σ] (Q N : σ → ℕ) [∀ α, NeZero (Q α)]
    [∀ α, NeZero (N α)] :
    Real.log (Fintype.card (Box Q × Box N)) = ∑ α, Real.log (Q α) + ∑ α, Real.log (N α) := by
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  simp only [ZMod.card]
  have hQ : ((∏ α, Q α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (Q α))
  have hN : ((∏ α, N α : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun α _ => NeZero.ne (N α))
  rw [Nat.cast_mul, Real.log_mul hQ hN, Nat.cast_prod, Nat.cast_prod,
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α)),
    Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]

theorem log_le_of_nnreal_lem_6 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ]
    [DecidableEq σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : AuxNs5511 c sc g e st m l L q₀ N Q Hc) (α : σ) :
    Real.log (N α) ≤ Real.log (Q α) := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_6804 : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
  exact Real.log_le_log aux_sym_6804 (le_trans (le_mul_of_one_le_right aux_sym_6804.le (one_le_pow₀ aux_sym_9572)) (hC.fld_374 α))

theorem log_sum_le_of_nnreal_lem_2 {c : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816]
    [Fintype σ] [DecidableEq σ] {e : aux_sym_6449 Pl h_step_43816 σ} {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ}
    [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {Hc : ℝ} (hC : AuxNs5511 c sc g e st m l L q₀ N Q Hc)
    (w : aux_sym_9833.AuxNs1686) {Γ : Type} {B' : aux_sym_1797 → Box Q} {Z : aux_sym_1797 → Box N} (h_step_10233 : AuxNs2909 (aux_sym_352 B' Z)) {V : aux_sym_1797 → Γ}
    (hV : auxDef_10189 V (aux_sym_352 B' Z)) : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 V) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  rw [aux_eq_lem_12804 (h_step_10233.1.aux_decl_1006 hV)]
  refine ((aux_le_lem_9674 h_step_10233.1 hV).trans_eq h_step_10233.H).trans ?_
  rw [log_card_eq_lem_11]
  have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_le_of_nnreal_lem_6 hC α
  linarith

theorem log_nnreal_le_lem_35 (hS : expNnrealDef_4) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤ nnrealSumDef_5 sc.n st + (sc.T ^ c₁)⁻¹ ∧
      aux_sym_2804 ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z)) ^ 2 ≤
        2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ ∧
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e 0 Z) (zmodDef_281 e 0 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) ∧
      aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e 1 Z) (zmodDef_281 e 1 B'))) ^ 2 ≤ 2 * ∑ α, Real.log (Q α) := by
  obtain ⟨cF, hF⟩ := aux_sym_10207.AuxNs3752.zmod_nnreal_le_lem_8 (c₁ + 10)
  refine ⟨cF, ?_⟩
  intro c hc w sc g hR _ Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC J u _ B' Z h_step_10233
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have hp : sc.T ^ c₁ * sc.T ≤ sc.T ^ (c₁ + 10) := by
    rw [pow_add]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ aux_sym_9572 (by norm_num)) (by positivity)
  have hδ : (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ (sc.T ^ c₁)⁻¹ := by
    calc (Fintype.card σ : ℝ) * (sc.T ^ (c₁ + 10))⁻¹ ≤ sc.T * (sc.T ^ c₁ * sc.T)⁻¹ :=
          mul_le_mul hcard (inv_anti₀ (by positivity) hp) (by positivity) aux_sym_4786.le
      _ = (sc.T ^ c₁)⁻¹ := by rw [mul_inv, mul_comm, mul_assoc, inv_mul_cancel₀ aux_sym_4786.ne', mul_one]
  set aux_sym_4195 : ∀ α, AuxStruct302 w (ZMod (Q α)) := fun α => (J α).toAuxStruct96.toAuxStruct302 with h_step_49881
  set X : aux_sym_1797 → Box Q := fun o => zmodDef_292 (B' o) (Z o) with h_step_37235
  have hX : AuxNs2909 X := AuxNs207.aux_lem_24513 aux_lem_29417 (aux_sym_352 B' Z) h_step_10233
  set Y : aux_sym_1797 → Box Q := fun o => e.aux_sym_4519 u (X o) with h_step_53363
  have hY : AuxNs2909 Y := AuxNs207.aux_lem_24513 (e.aux_lem_9120 u) X hX
  have hU : ∀ α, AuxNs2909 fun o => Y o α := fun α => (aux_iff_lem_1763.mp hY).1 α
  have h_step_24901 : (zmodDef_145 e aux_sym_4195 u).Y X = aux_sym_10207.AuxNs3752.aux_sym_5526 (Finset.univ : Finset σ).toList (fun α => (aux_sym_4195 α).Y (fun o => Y o α)) := rfl
  have hsq : aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X) ^ 2 = ∑ α, aux_sym_2804 ((aux_sym_4195 α).Y (fun o => Y o α)) ^ 2 := by
    rw [h_step_24901, aux_sym_10207.AuxNs3752.list_sum_eq_lem_11 hY _ (fun α => (aux_sym_4195 α).mean _ (hU α)) (fun α => (aux_sym_4195 α).fix _ (hU α)) _
      (Finset.nodup_toList _), Finset.sum_map_toList]
  have h1 : aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X) ^ 2 ≤ nnrealSumDef_5 sc.n st + (sc.T ^ c₁)⁻¹ := by
    rw [hsq]
    calc ∑ α, aux_sym_2804 ((aux_sym_4195 α).Y (fun o => Y o α)) ^ 2
        ≤ ∑ α, (integralNnrealFinsetDef sc.n (st α) (st α) + (sc.T ^ (c₁ + 10))⁻¹) :=
          Finset.sum_le_sum fun α _ => hF c hc w sc g hR (J α) _ (hU α)
      _ = nnrealSumDef_5 sc.n st + Fintype.card σ * (sc.T ^ (c₁ + 10))⁻¹ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      _ ≤ nnrealSumDef_5 sc.n st + (sc.T ^ c₁)⁻¹ := by linarith
  have hP : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 = ∑ α, Real.log (Q α) :=
    aux_sym_10207.AuxNs124.AuxNs5731.log_sum_eq_lem_41 w B' Z h_step_10233
  have h_step_13645 : (zmodDef_263 e aux_sym_4195 u N).Y (aux_sym_352 B' Z) =
      (zmodDef_145 e aux_sym_4195 u).Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B' := rfl
  have h2 : aux_sym_2804 ((zmodDef_263 e aux_sym_4195 u N).Y (aux_sym_352 B' Z)) ^ 2 ≤
      2 * nnrealSumDef_5 sc.n st + 2 * ∑ α, Real.log (Q α) + 2 * (sc.T ^ c₁)⁻¹ := by
    rw [h_step_13645, one_smul]
    have ha := aux_sym_10020.aux_sym_6881 ((zmodDef_145 e aux_sym_4195 u).Y X)
    have hb := aux_sym_10020.aux_sym_6881 (aux_sym_9505 w.A.toAuxStruct53 B')
    have hle : aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ≤
        aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X) + aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') := by
      have h := dist_lem_19 ((zmodDef_145 e aux_sym_4195 u).Y X) (aux_sym_9505 w.A.toAuxStruct53 B') 0 0
      rw [aux_sym_4274] at h
      exact h
    have hs : aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X ⊞₂ aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 ≤
        (aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X) + aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B')) ^ 2 :=
      pow_le_pow_left₀ (aux_sym_10020.aux_sym_6881 _) hle 2
    nlinarith [sq_nonneg (aux_sym_2804 ((zmodDef_145 e aux_sym_4195 u).Y X) - aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B'))]
  have h_step_55675 : ∀ v : ℤ, auxDef_10189 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')) (aux_sym_352 B' Z) := fun v o o' h => by
    have hB : B' o = B' o' := congrArg Prod.fst h
    have aux_sym_5944 : Z o = Z o' := congrArg Prod.snd h
    show (zmodDef_281 e v Z o, zmodDef_281 e v B' o) = (zmodDef_281 e v Z o', zmodDef_281 e v B' o')
    unfold zmodDef_281
    rw [hB, aux_sym_5944]
  exact ⟨h1, h2, log_sum_le_of_nnreal_lem_2 hC w h_step_10233 (h_step_55675 0), log_sum_le_of_nnreal_lem_2 hC w h_step_10233 (h_step_55675 1)⟩

theorem card_le_of_nnreal_lem_3 {σ : Type} [Fintype σ] {n m : ℕ} {st : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ α, AuxNs5949 m (st α))
    (hle : ∀ α j μ, st α j μ ≤ 1) {lo hi : ℝ} (hlo : 0 < lo) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) : nnrealSumDef_5 n st ≤ Fintype.card σ * m := by
  have aux_sym_6793 : ∀ α j, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ ≤ 1 := by
    intro α j
    set hi' := max lo hi with h_step_9441
    have h_step_26770 : lo ≤ hi' := le_max_left _ _
    have hg : Integrable ((Set.Icc lo hi').indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi') =>
        (ne_of_gt (hlo.trans_le hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi').indicator (fun μ : ℝ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (st α j μ).2 (st α j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : st α j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (hlo.le.trans hx.1)) μ
            · have hs := hsupp α j μ h
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi' from ⟨hs.1, hs.2.trans (le_max_right _ _)⟩)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have aux_sym_4153 : (st α j μ : ℝ) ≤ 1 := by exact_mod_cast hle α j μ
              have ha0 : (0 : ℝ) ≤ st α j μ := (st α j μ).2
              dsimp only
              rw [div_eq_mul_inv]
              calc (st α j μ : ℝ) * st α j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi' / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            Set.inter_eq_right.2 (show Set.Icc lo hi' ⊆ Set.Ioi 0 from fun x hx => hlo.trans_le hx.1),
            integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h_step_26770,
            integral_inv_of_pos hlo (hlo.trans_le h_step_26770)]
      _ ≤ hi' / lo - 1 := Real.log_le_sub_one_of_pos (div_pos (hlo.trans_le h_step_26770) hlo)
      _ ≤ 1 := by
          have h_step_9170 : hi' ≤ 19 / 10 * lo := max_le (by linarith) hhi
          have : hi' / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
          linarith
  have aux_sym_5242 : ∀ α j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ = 0 := by
    intro α j hj
    simp [(hst α).2.2.2 j hj]
  have hα : ∀ α, integralNnrealFinsetDef n (st α) (st α) ≤ m := by
    intro α
    unfold integralNnrealFinsetDef
    calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (st α j μ : ℝ) * st α j μ / μ
        ≤ ∑ j ∈ Finset.range n, (if j < m then (1 : ℝ) else 0) := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact aux_sym_6793 α j
          · rw [aux_sym_5242 α j (not_lt.1 h)]
      _ = (((Finset.range n).filter (· < m)).card : ℝ) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ ≤ m := by
          have : ((Finset.range n).filter (· < m)) ⊆ Finset.range m := fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; exact hj.2
          exact_mod_cast (Finset.card_le_card this).trans (Finset.card_range m).le
  unfold nnrealSumDef_5
  calc ∑ α, integralNnrealFinsetDef n (st α) (st α) ≤ ∑ _α : σ, (m : ℝ) := Finset.sum_le_sum fun α _ => hα α
    _ = Fintype.card σ * m := by simp [Finset.sum_const, nsmul_eq_mul]

theorem nnreal_eq_zero_lem_11 :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) → ∀ v : ℤ, (v = 0 ∨ v = 1) →
    ∀ lam : ℝ≥0,
      lam • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v Z) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 (zmodDef_281 e v B') =
          lam • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B')) ∧
        w.aux_sym_49 (aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (zmodDef_281 e v Z) (zmodDef_281 e v B'))) (sc.G / 2) (sc.G ^ 20) (sc.G ^ 4)⁻¹ := by
  refine ⟨30, ?_⟩
  intro c hc w sc g hR hG Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ Hc hC B' Z h_step_10233 v _ lam
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) hR.2.2.2.1
  have h_step_23152 : sc.T ^ 30 ≤ sc.G := by
    calc sc.T ^ 30 ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 hc
      _ ≤ (g.β * sc.T) ^ c := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) h_step_10953) c
      _ ≤ sc.G := hG
  obtain ⟨-, -, h_step_23585⟩ := aux_sym_3104.1 h_step_10233
  have hgV : auxDef_10189 (zmodDef_281 e v Z) Z := fun o o' h => by
    show zmodDef_281 e v Z o = zmodDef_281 e v Z o'
    unfold zmodDef_281
    rw [h]
  have h_step_13068 : auxDef_10189 (zmodDef_281 e v B') B' := fun o o' h => by
    show zmodDef_281 e v B' o = zmodDef_281 e v B' o'
    unfold zmodDef_281
    rw [h]
  have h_step_6581 : auxDef_10189 (zmodDef_281 e v Z) (aux_sym_352 B' Z) := fun o o' h => hgV o o' (congrArg Prod.snd h)
  have h_step_7186 : auxDef_10189 (zmodDef_281 e v B') (aux_sym_352 B' Z) := fun o o' h => h_step_13068 o o' (congrArg Prod.fst h)
  have hind : Indep (zmodDef_281 e v Z) (zmodDef_281 e v B') := h_step_23585.symm.mono hgV h_step_13068
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hC.card_le.trans (by
    calc sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
      _ = sc.T := Real.rpow_one _)
  have h_step_39897 : ∑ α, Real.log (Q α) ≤ sc.T ^ 2 / 2 := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, sc.T / 100 := Finset.sum_le_sum fun α _ => hC.log_fld_21 α
      _ = Fintype.card σ * (sc.T / 100) := by simp
      _ ≤ sc.T * (sc.T / 100) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ ≤ sc.T ^ 2 / 2 := by nlinarith
  have h_step_14151 : H (aux_sym_352 B' Z) ≤ sc.T ^ 2 := by
    rw [h_step_10233.H, log_card_eq_lem_11]
    have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => log_le_of_nnreal_lem_6 hC α
    linarith
  have hA := aux_sym_10207.AuxNs124.AuxNs6573.eq_of_nnreal_lem_211 w (zmodDef_281 e v Z) (zmodDef_281 e v B') (h_step_10233.1.aux_decl_1006 h_step_6581)
    (h_step_10233.1.aux_decl_1006 h_step_7186) hind hT h_step_23152 ((aux_le_lem_9674 h_step_10233.1 h_step_6581).trans h_step_14151) ((aux_le_lem_9674 h_step_10233.1 h_step_7186).trans h_step_14151) 0
    (by simp only [NNReal.coe_zero]; exact pow_nonneg (by linarith [sc.aux_sym_10381]) 3)
  refine ⟨?_, hA.2⟩
  rw [(aux_sym_9780 (W := w.A.toAuxStruct53) hind).1, aux_sym_7451]

end aux_sym_10207.AuxNs124.MeasureIntegrableNs4
