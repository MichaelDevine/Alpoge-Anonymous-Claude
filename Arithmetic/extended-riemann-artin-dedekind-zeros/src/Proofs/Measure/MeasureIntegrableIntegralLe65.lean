module
public import Proofs.Measure.MeasureZmodNnreal15
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureZmodLogLe10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasureIntegrableNs39

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124 aux_sym_10207.AuxNs124.AuxNs1530

theorem aux_le_lem_3197 {m n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 m a) (h1 : ∀ j μ, a j μ ≤ 1) {lo hi : ℝ}
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hs : ∀ j μ, a j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) :
    integralNnrealFinsetDef n a a ≤ m * Real.log (hi / lo) := by
  have hL : 0 ≤ Real.log (hi / lo) := Real.log_nonneg (by rw [le_div_iff₀ hlo]; linarith)
  have key : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ ≤ Real.log (hi / lo) := by
    intro j
    have hg : Integrable ((Set.Icc lo hi).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
      refine (IntegrableOn.integrable_indicator ?_ measurableSet_Icc).restrict
      exact (continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc lo hi) =>
        (ne_of_gt (lt_of_lt_of_le hlo hμ.1))).integrableOn_Icc
    calc ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Icc lo hi).indicator (fun μ => μ⁻¹) μ := by
          refine integral_mono_of_nonneg ?_ hg ?_
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            exact div_nonneg (mul_nonneg (a j μ).2 (a j μ).2) (le_of_lt hμ)
          · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
            by_cases h : a j μ = 0
            · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
              exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_trans hlo.le hx.1)) μ
            · dsimp only
              rw [Set.indicator_of_mem (show μ ∈ Set.Icc lo hi from hs j μ h)]
              have hμ0 : (0 : ℝ) < μ := hμ
              have aux_sym_4153 : (a j μ : ℝ) ≤ 1 := by exact_mod_cast h1 j μ
              rw [div_eq_mul_inv]
              calc (a j μ : ℝ) * a j μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by
                    gcongr
                _ = μ⁻¹ := by ring
      _ = Real.log (hi / lo) := by
          rw [setIntegral_indicator measurableSet_Icc,
            show Set.Ioi (0 : ℝ) ∩ Set.Icc lo hi = Set.Icc lo hi from
              Set.inter_eq_right.mpr fun μ hμ => lt_of_lt_of_le hlo hμ.1, integral_Icc_eq_integral_Ioc,
            ← intervalIntegral.integral_of_le hlh, integral_inv_of_pos hlo (lt_of_lt_of_le hlo hlh)]
  have zero : ∀ j, m ≤ j → ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ = 0 := by
    intro j hj
    simp [ha.2.2.2 j hj]
  unfold integralNnrealFinsetDef
  rcases le_or_gt n m with hnm | hmn
  · calc ∑ j ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range n, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = n * Real.log (hi / lo) := by simp
      _ ≤ m * Real.log (hi / lo) := mul_le_mul_of_nonneg_right (by exact_mod_cast hnm) hL
  · rw [← Finset.sum_subset (Finset.range_mono hmn.le) fun j _ hj => zero j (by simpa using hj)]
    calc ∑ j ∈ Finset.range m, ∫ μ in Set.Ioi (0 : ℝ), (a j μ : ℝ) * a j μ / μ
        ≤ ∑ _j ∈ Finset.range m, Real.log (hi / lo) := Finset.sum_le_sum fun j _ => key j
      _ = m * Real.log (hi / lo) := by simp

theorem card_le_of_nnreal_lem_19 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} {m : ℕ} {lo hi : ℝ} (J : ∀ α, w.AuxNs3805 sc (Q α) (st α))
    (hst : ∀ α, AuxNs5949 m (st α)) (h1 : ∀ α j μ, st α j μ ≤ 1)
    (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (he : 100 * sc.e * sc.T ≤ 1) (V : aux_sym_1797 → Box Q) (hV : AuxNs2909 V) :
    aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V) ^ 2 ≤ Fintype.card σ * ((m : ℝ) + 1) := by
  have hBc := (aux_iff_lem_1763 (E := fun α ω => V ω α)).1 hV
  have h_step_20234 : ∀ α, (J α).toAuxStruct96.toAuxStruct302.Y (fun o => V o α) ∈ auxDef_11741 w.A (fun o => V o α) :=
    fun α => ⟨(J α).toAuxStruct96.toAuxStruct302.fix _ (hBc.1 α), (J α).toAuxStruct96.toAuxStruct302.mean _ (hBc.1 α)⟩
  have P : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302).Y V) ^ 2 =
      ∑ α, aux_sym_2804 ((J α).toAuxStruct96.toAuxStruct302.Y fun o => V o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7357.aux_sym_7504.finset_sum_eq_lem_75 hBc.2 h_step_20234 h_step_20234
  have h_step_44527 : Real.log (hi / lo) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hlo hlh) hlo)
    have h2 : hi / lo ≤ 19 / 10 := by rw [div_le_iff₀ hlo]; linarith
    linarith
  have aux_sym_805 : ∀ α, aux_sym_2804 ((J α).toAuxStruct96.toAuxStruct302.Y fun o => V o α) ^ 2 ≤ (m : ℝ) + 1 := by
    intro α
    have e1 : aux_sym_2804 ((J α).toAuxStruct96.toAuxStruct302.Y fun o => V o α) ^ 2 - integralNnrealFinsetDef sc.n (st α) (st α) ≤
        100 * sc.e * sc.T := (abs_le.1 (aux_sym_9833.AuxNs1686.AuxNs3805.le_of_nnreal_lem_24 w (J α) (hBc.1 α))).2
    have e2 := aux_le_lem_3197 (n := sc.n) (hst α) (h1 α) hlo hlh (hs α)
    have aux_sym_7858 : (m : ℝ) * Real.log (hi / lo) ≤ m := by
      have := mul_le_mul_of_nonneg_left h_step_44527 (Nat.cast_nonneg (α := ℝ) m)
      linarith
    linarith
  rw [P]
  calc ∑ α, aux_sym_2804 ((J α).toAuxStruct96.toAuxStruct302.Y fun o => V o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => aux_sym_805 α
    _ = Fintype.card σ * ((m : ℝ) + 1) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem aux_le_lem_10375 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ^ 2 ≤ 2 * aux_sym_2804 x ^ 2 + 2 * aux_sym_2804 y ^ 2 := by
  rw [aux_eq_lem_15214]
  have h := le_abs_self (aux_sym_6129 x y)
  have h' := aux_le_lem_2748 x y
  nlinarith [sq_nonneg (aux_sym_2804 x - aux_sym_2804 y)]

theorem log_sum_eq_lem_31 {σ : Type} [Fintype σ] [DecidableEq σ] {Q : σ → ℕ} [∀ α, NeZero (Q α)] {B : aux_sym_1797 → Box Q}
    (hB : AuxNs2909 B) : H B = ∑ α, Real.log (Q α) := by
  rw [AuxNs2909.H hB, Fintype.card_pi]
  simp only [ZMod.card]
  push_cast
  exact Real.log_prod fun α _ => Nat.cast_ne_zero.mpr (NeZero.ne (Q α))

theorem log_nnreal_ne_zero_lem_9 (hS : expNnrealDef_4) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ] (e : aux_sym_6449 Pl h_step_43816 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      AuxNs5511 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi → 1 ≤ lo →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) →
    ∀ (J : ∀ α, w.AuxNs3805 sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (B' : aux_sym_1797 → Box Q) (Z : aux_sym_1797 → Box N), AuxNs2909 (aux_sym_352 B' Z) →
      aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤
              4 * Fintype.card σ * (m + Θ + 1) ∧
        aux_sym_2804 ((zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z)) ^ 2 ≤ 4 * Fintype.card σ * (m + Θ + 1) ∧
        aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ^ 2 ≤
          4 * Fintype.card σ * (m + Θ + 1) := by
  refine ⟨2, fun c hc w sc g hR _ => ?_⟩
  intro Pl h_step_43816 σ _ _ _ _ e st m l L q₀ N Q _ _ H hCS lo hi hsupp hhi hlh h_step_11548 Θ h_step_22233 h_step_49063 J u _ B' Z h_step_10233
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have he : 100 * sc.e * sc.T ≤ 1 := by
    have h1 : sc.e ≤ (sc.T ^ c)⁻¹ := hR.1.1
    have h2 : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ (by linarith) hc
    have h3 : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h2
    have h4 : sc.e * sc.T ≤ sc.T⁻¹ := by
      calc sc.e * sc.T ≤ (sc.T ^ 2)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (h1.trans h3) aux_sym_4786.le
        _ = sc.T⁻¹ := by field_simp
    have h5 : sc.T⁻¹ ≤ 1 / 100 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
    linarith
  have h_step_41279 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h_step_23845 : 0 ≤ Θ := le_trans (Nat.cast_nonneg _) h_step_22233
  have hlo : (0 : ℝ) < lo := by linarith
  have hX1 : AuxNs2909 fun o => zmodDef_292 (B' o) (Z o) := AuxNs2909.comp h_step_10233 aux_lem_29417
  have hV : AuxNs2909 fun o => e.aux_sym_4519 u (zmodDef_292 (B' o) (Z o)) := AuxNs2909.comp hX1 (e.aux_lem_9120 u)
  have h_step_24901 : aux_sym_2804 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o))) ^ 2 ≤
      Fintype.card σ * ((m : ℝ) + 1) :=
    card_le_of_nnreal_lem_19 J hCS.aux_sym_3831 hCS.le_one hsupp hhi hlo hlh he _ hV
  have hB' : AuxNs2909 B' := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 h_step_10233
  have aux_sym_5944 : AuxNs2909 Z := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 h_step_10233
  have hQs : ∑ α, Real.log (Q α) ≤ Fintype.card σ * Θ := by
    calc ∑ α, Real.log (Q α) ≤ ∑ _α : σ, Θ := Finset.sum_le_sum fun α _ => h_step_49063 α
      _ = Fintype.card σ * Θ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_3798 : ∀ α, Real.log (N α) ≤ Real.log (Q α) := by
    intro α
    have aux_sym_6804 : (0 : ℝ) < N α := Nat.cast_pos.mpr (NeZero.pos _)
    have h_step_13241 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have := hCS.fld_374 α
    exact Real.log_le_log aux_sym_6804 (by nlinarith)
  have h_step_38299 : ∑ α, Real.log (N α) ≤ Fintype.card σ * Θ :=
    (Finset.sum_le_sum fun α _ => h_step_3798 α).trans hQs
  have h_step_49776 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 B') ^ 2 ≤ Fintype.card σ * Θ := by
    rw [aux_eq_lem_12804 hB'.1, log_sum_eq_lem_31 hB']
    exact hQs
  have hp1 := mul_nonneg h_step_41279 (Nat.cast_nonneg (α := ℝ) m)
  have hp2 := mul_nonneg h_step_41279 h_step_23845
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  ·
    have hsum := aux_le_lem_10375 ((zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)))
      ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B')
    rw [one_smul] at hsum
    have hY : (zmodDef_263 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u N).Y (aux_sym_352 B' Z) =
        (zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) u).Y (fun o => zmodDef_292 (B' o) (Z o)) ⊞₂
          (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 B' := rfl
    rw [hY, one_smul]
    linarith
  ·
    have h_step_4797 : auxDef_10189 (zmodDef_73 e Z) Z := fun ω ω' h => by
      funext x
      simp only [zmodDef_73, h]
    have hfB : auxDef_10189 (zmodDef_73 e B') B' := fun ω ω' h => by
      funext x
      simp only [zmodDef_73, h]
    have h1 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [aux_eq_lem_12804 (Loc.aux_decl_1006 aux_sym_5944.1 h_step_4797)]
      exact (aux_le_lem_9674 aux_sym_5944.1 h_step_4797).trans (by rw [log_sum_eq_lem_31 aux_sym_5944]; exact h_step_38299)
    have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B')) ^ 2 ≤ Fintype.card σ * Θ := by
      rw [aux_eq_lem_12804 (Loc.aux_decl_1006 hB'.1 hfB)]
      exact (aux_le_lem_9674 hB'.1 hfB).trans (by rw [log_sum_eq_lem_31 hB']; exact hQs)
    have h3 := aux_le_lem_10375 (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e Z)) (aux_sym_9505 w.A.toAuxStruct53 (zmodDef_73 e B'))
    linarith

end aux_sym_10207.AuxNs124.MeasureIntegrableNs39
