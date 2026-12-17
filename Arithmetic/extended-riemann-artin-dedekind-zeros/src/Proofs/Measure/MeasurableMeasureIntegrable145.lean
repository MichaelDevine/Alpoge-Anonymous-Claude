module
public import Proofs.Measure.MeasureZmodDistLe60
public import Proofs.Measure.MeasureDistLogLe14
public import Proofs.Measure.MeasureIntegrableIntegralEq47
public import Proofs.Measure.MeasureIntegrableIntegralLe43
public import Proofs.Measure.MeasureNnrealFinset7
public import Proofs.Measure.MeasureMatrixDet19
public import Proofs.Measure.MeasurableMeasureIntegrable95
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3752

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.aux_sym_5838 aux_sym_10207.AuxNs124

section Depth

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}

private theorem of_nnreal_lem_336 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hmeas, ⟨B, hB⟩, h_step_31253, aux_sym_6647⟩ := ha
  refine ⟨fun m => (hmeas m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (h_step_31253 m μ) t.2
  · rw [Pi.smul_apply, aux_sym_6647 m hm, _root_.smul_zero]

private theorem eq_of_nnreal_lem_141 (σ : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    aux_decl_156 p n (σ • a) (σ • a) = (σ : ℝ) ^ 2 * aux_decl_156 p n a a := by
  simp only [aux_decl_156, Finset.mul_sum, integralPrimeNnrealDef]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [aux_sym_9833.aux_sym_23]
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [Set.indicator_of_notMem hμ]

private theorem eq_of_nnreal_lem_374 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    primeNnrealDef_5 p n (σ • a) (σ • c) = (σ : ℝ) ^ 2 * primeNnrealDef_5 p n a c := by
  simp only [primeNnrealDef_5, eq_of_nnreal_lem_141, mul_add]

private theorem eq_of_nnreal_lem_383 (σ : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) :
    integralPrimeNnrealDef_4 p n (σ • a) (σ • c) = (σ : ℝ) * integralPrimeNnrealDef_4 p n a c := by
  simp only [integralPrimeNnrealDef_4, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private theorem eq_of_nnreal_lem_62 {m : ℕ} (hmn : m ≤ n) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 m a)
    (hc : AuxNs5949 m c) (k : ℕ) :
    aux_decl_156 p n (aux_sym_6004 k a c) (aux_sym_6004 k a c) = aux_decl_156 p m (aux_sym_6004 k a c) (aux_sym_6004 k a c) := by
  obtain ⟨-, -, -, hza⟩ := ha
  obtain ⟨-, -, -, aux_sym_1439⟩ := hc
  unfold aux_decl_156
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  have aux_sym_6739 : m ≤ i := by simpa using hi
  have h0 : aux_sym_6004 k a c i = 0 := by
    funext μ
    simp [aux_sym_6004, hza i aux_sym_6739, aux_sym_1439 i aux_sym_6739]
  simp [h0, aux_sym_9833.aux_sym_23, integralPrimeNnrealDef]

private theorem log_card_le_of_zmod_lem (hW : auxDef_5356) {a c : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hc : AuxNs5949 n c)
    {m : ℕ} (hmn : m ≤ n) (ham : AuxNs5949 m a) (aux_sym_7610 : AuxNs5949 m c)
    (hac : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (aux_sym_3898 : ∀ m μ, a m μ = c m μ ∨ 1 / 2 ≤ (a m μ : ℝ) - c m μ) (h_step_16452 : 4 * hi ≤ N.card * σ)
    (s : OnePoint (ZMod p)) :
    aux_sym_2804 (aux_sym_312 p N (fun v => zmodNnrealDef_14 S n (σ • a) (σ • c) E₁ E₂ v) s) ^ 2 ≤
      (N.card : ℝ) ^ 2 * σ ^ 2 * primeNnrealDef_5 p n a c - 2 * N.card * σ * integralPrimeNnrealDef_4 p n a c +
        2 * m * hi ^ 2 * Real.log 2 := by
  have h_step_35766 := of_nnreal_lem_336 ha σ
  have h_step_34771 := of_nnreal_lem_336 hc σ
  have aux_sym_6142 : (0 : ℝ) < N.card := by exact_mod_cast (show 0 < N.card by omega)
  have h_step_12821 : ∀ m, ∀ μ ∈ aux_decl_165 p, (σ • c) m μ ≤ (σ • a) m μ ∧ (σ • a) (m + 1) μ ≤ (σ • c) m μ :=
    fun m μ hμ => by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 σ.2, mul_le_mul_of_nonneg_left (hac m μ hμ).2 σ.2⟩
  have hd : ∀ m, ∀ μ ∈ aux_decl_165 p, (σ • a) m μ = (σ • c) m μ ∨
      (2 * μ / N.card ≤ ((σ • a) m μ : ℝ) - (σ • c) m μ ∧ ((σ • a) m μ : ℝ) - (σ • c) m μ ≤ μ) := by
    intro m μ _
    rcases aux_sym_3898 m μ with h | h
    · left
      simp only [Pi.smul_apply, h]
    · right
      have ha0 : a m μ ≠ 0 := by
        intro h0
        rw [h0, NNReal.coe_zero] at h
        have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
        linarith
      obtain ⟨h_step_32383, h_step_27654⟩ := hsupp m μ ha0
      have h_step_24842 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_4153 m μ
      have hc0 : (0 : ℝ) ≤ c m μ := NNReal.coe_nonneg _
      have h_step_41279 : (0 : ℝ) ≤ σ := NNReal.coe_nonneg _
      have h_step_41347 : (σ : ℝ) ≤ lo := by exact_mod_cast hσ
      have h_step_8373 : 4 * (hi : ℝ) ≤ N.card * σ := by exact_mod_cast h_step_16452
      have e : ((σ • a) m μ : ℝ) - (σ • c) m μ = σ * ((a m μ : ℝ) - c m μ) := by
        simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
        ring
      rw [e]
      constructor
      · rw [div_le_iff₀ aux_sym_6142]
        nlinarith
      · nlinarith
  have h_step_54710 : ∀ m μ, (σ • a) m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi := fun m μ h => by
    refine hsupp m μ fun h0 => h ?_
    simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero]
  have h_step_45126 := MeasureIntegrableNs23.log_le_of_nnreal_lem_7 (p := p) (n := m) (fun m μ hμ => (h_step_12821 m μ hμ).1) hlo hhi h_step_54710
    (k := N.card) (by omega)
  rw [MeasureIntegrableNs6.card_of_zmod_nnreal_lem_2 S hW h_step_35766 h_step_34771 h_step_12821 N hk hd hE s, eq_of_nnreal_lem_374, eq_of_nnreal_lem_383,
    eq_of_nnreal_lem_62 hmn (of_nnreal_lem_336 ham σ) (of_nnreal_lem_336 aux_sym_7610 σ)]
  nlinarith

end Depth

section Rat

variable {p : ℕ} [Fact p.Prime]

private theorem integrable_of_measurable_nnreal_lem_9 {a : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    {lo : ℝ} (aux_sym_10975 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 lo) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have h1 : IntegrableOn (fun μ => (a m μ : ℝ)) (Set.Ioo 1 lo) :=
    Integrable.mono' hI (ham m).coe_nnreal_real.aestronglyMeasurable
      (Filter.Eventually.of_forall fun μ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact_mod_cast aux_sym_4153 m μ)
  refine h1.of_forall_sdiff_eq_zero measurableSet_Ioi fun μ hμ => ?_
  by_contra h
  exact hμ.2 (aux_sym_10975 m μ (fun h0 => h (by simp [h0])))

private theorem eq_of_nnreal_lem_168 (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (aux_sym_10975 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo) (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    primeNnrealDef_5 p n a c = integralNnrealFinsetDef n a a + integralNnrealFinsetDef n c c := by
  unfold primeNnrealDef_5
  rw [eq_of_prime_nnreal_lem_5 hW hlo aux_sym_10975 aux_sym_10975, eq_of_prime_nnreal_lem_5 hW hlo hcs hcs]

private theorem eq_of_measurable_nnreal_lem_2 (hW : auxDef_5356) {lo : ℝ} (hlo : lo ≤ p) {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}
    (ham : ∀ m, Measurable (a m)) (aux_sym_7610 : ∀ m, Measurable (c m)) (aux_sym_4153 : ∀ m μ, a m μ ≤ 1)
    (hc1 : ∀ m μ, c m μ ≤ 1) (aux_sym_10975 : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < lo)
    (hcs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < lo) :
    integralPrimeNnrealDef_4 p n a c = integralNnrealFinsetDef_5 n a - integralNnrealFinsetDef_5 n c := by
  unfold integralPrimeNnrealDef_4 integralNnrealFinsetDef_5
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h_step_41930 : aux_decl_165 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have hmeas : MeasurableSet (aux_decl_165 p) := h_step_41930 ▸ measurableSet_Ioo
  rw [← integral_indicator hmeas, integral_eq_of_prime_lem (p := p)]
  · rw [← integral_sub (integrable_of_measurable_nnreal_lem_9 ham aux_sym_4153 aux_sym_10975 m) (integrable_of_measurable_nnreal_lem_9 aux_sym_7610 hc1 hcs m)]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : (0 : ℝ) < μ := hμ
    by_cases h : μ ∈ aux_decl_165 p
    · simp only [Set.indicator_of_mem h]
      field_simp
    · rw [Set.indicator_of_notMem h, zero_div]
      have ha0 : a m μ = 0 := by
        by_contra h'
        exact h (h_step_41930 ▸ ⟨(aux_sym_10975 m μ h').1, lt_of_lt_of_le (aux_sym_10975 m μ h').2 hlo⟩)
      have hc0 : c m μ = 0 := by
        by_contra h'
        exact h (h_step_41930 ▸ ⟨(hcs m μ h').1, lt_of_lt_of_le (hcs m μ h').2 hlo⟩)
      simp [ha0, hc0]
  · intro μ hμ
    have h := Set.mem_of_indicator_ne_zero hμ
    rw [h_step_41930] at h
    exact h

end Rat

theorem log_nnreal_ne_zero_lem_4 (hS : expNnrealDef_4) (c₁ : ℕ) :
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
    ∀ B : aux_sym_1797 → Box Q, AuxNs2909 B →
      ∃ h : ℝ, 0 ≤ h ∧
        h ^ 2 ≤ nnrealSumDef_5 sc.n st - 2 * nnrealSumDef_3 e sc.n st / (k * σ') + 2 * m * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 ∧
        aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B) ≤
          h + (sc.T ^ c₁)⁻¹ + 20 / σ' := by
  obtain ⟨h_step_8751, h_step_25790⟩ := zmod_dist_lem c₁
  refine ⟨max h_step_8751 1, fun c hc w sc g h_step_51115 hG σ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi hlh J k ν hν hk h_step_33949 h_step_11153
    σ' hσ1 h_step_41347 h_step_16452 hΛ R hR1 h_step_2433 s hs1 h_step_53213 B hB => ?_⟩
  have h_step_13127 : h_step_8751 ≤ c := le_trans (le_max_left _ _) hc
  have hc1 : 1 ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_49283 : sc.T ^ c ≤ g.β := h_step_51115.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_49283
  have h_step_13241 : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
    pow_le_pow_left₀ (by linarith) (by nlinarith) c
  have aux_sym_3898 : H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) := by
    have h := hC.fld_2502 ()
    have hH : 0 ≤ H := by linarith [hC.aux_sym_6723]
    have hQ : (0 : ℝ) ≤ Q (e.lo ()) := Nat.cast_nonneg _
    calc H * sc.T ^ c * Q (e.lo ()) ≤ H * (g.β * sc.T) ^ c * 1 * Q (e.lo ()) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_step_13241 hH) hQ
      _ ≤ _ := h
  have h_step_45126 := h_step_25790 c h_step_13127 e J hν hk h_step_33949 hC.aux_sym_6723 h_step_11153 hC.log_fld_53 aux_sym_3898 σ' hσ1 hΛ R hR1 h_step_2433 s hs1 h_step_53213 h_step_51115.1.1 B hB
  have hgp := MeasureMatrixNs54.zmod_le_of_log_lem c hc1 sc g h_step_51115 ν hν h_step_33949 hC.aux_sym_6723 hC.log_fld_53 h_step_11153 s hs1 h_step_53213
  obtain ⟨P, h_step_32314, ⟨h7, hinj, hsne⟩, h_step_3827⟩ := AuxNs26.AuxNs6603.exists sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω hgp h_step_45126)
    (by norm_num)
  have : Fact (P : ℕ).Prime := ⟨P.prop⟩
  have : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have h_step_43370 := sc.aux_sym_7862 P h_step_32314
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_step_17974 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_43586 : g.β ≤ (g.β * sc.T) ^ c :=
    le_trans (by nlinarith : g.β ≤ g.β * sc.T) (le_self_pow₀ h_step_17974 (by omega))
  have hQP : ∀ α, ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hP0 h_step_43370.2 _) (by positivity)) (hC.fld_981 α)
  have hPQ : ∀ α, (P : ℕ) ^ sc.n ≤ Q α := fun α => by
    have h := hQP α
    have h1 : ((P : ℕ) : ℝ) ^ sc.n ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_step_17974)
    exact_mod_cast h1.trans h
  obtain ⟨E, h_step_50981, h_step_25703⟩ := aux_sym_9833.zmod_le_lem_6 (X := fun α o => B o α) hB hPQ
  have h_step_36301 : AuxNs1163 sc.τ E (fun α => aux_sym_1850 fun o => B o α) := by
    refine ⟨h_step_50981, fun α => (h_step_25703 α).trans ?_⟩
    have h_step_18664 : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have h_step_49034 : (0 : ℝ) < (g.β * sc.T) ^ c := by positivity
    push_cast
    rw [div_le_iff₀ h_step_18664]
    calc ((P : ℕ) : ℝ) ^ sc.n ≤ g.β⁻¹ * (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) := by
          rw [← mul_assoc, mul_comm g.β⁻¹, mul_assoc]
          refine le_mul_of_one_le_right (by positivity) ?_
          rw [le_inv_mul_iff₀ (by linarith)]
          simpa using h_step_43586
      _ ≤ sc.τ * Q α := mul_le_mul h_step_51115.1.2 (hQP α) (by positivity) (le_trans (by positivity) h_step_51115.1.2)
  have h_step_36340 : Function.Injective fun v => ((ν v : ℤ) : aux_sym_7243 P) := by
    intro v v' h
    refine hinj ((algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective ?_)
    simp only [map_intCast]
    exact h
  have hsK : ∀ v, (((s - ν v : ℤ)) : aux_sym_7243 P) ≠ 0 := by
    intro v h
    refine hsne v ?_
    have h2 : ((s - ν v : ℤ) : ZMod (P : ℕ)) = 0 :=
      (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective (by rw [map_intCast, map_zero]; exact h)
    rw [Int.cast_sub, sub_eq_zero] at h2
    exact h2
  have h_step_42392 := MeasureMatrixNs54.aux_sym_8699 w P h7 e (fun α => (J α).aux_sym_3831) hC.aux_sym_3472 ν σ' s h_step_50981
  have hd := h_step_3827 E h_step_36301 h_step_36340 hsK _ h_step_42392.1
  rw [h_step_42392.2] at hd
  set X := aux_sym_2804 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν) (MeasureMatrixNs54.aux_sym_1053 w P h7 sc.n e st σ' E)
    (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s)) with hX
  have hK : (0 : ℝ) < (k : ℝ) * σ' := by
    have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℝ) < (σ' : ℝ) := by exact_mod_cast lt_of_lt_of_le zero_lt_one hσ1
    positivity
  have h_step_54353 : 0 ≤ X := by rw [hX]; exact dist_nonneg
  refine ⟨((k : ℝ) * σ')⁻¹ * X, by positivity, ?_, ?_⟩
  · have h_step_54627 : (0 : ℝ) ≤ lo := by linarith [hσ1, (show (1 : ℝ) ≤ σ' by exact_mod_cast hσ1)]
    have h_step_5248 : (0 : ℝ) ≤ hi := by linarith
    have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal lo h_step_54627
    have h_step_44547 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal hi h_step_5248
    have hcard : (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 (P : ℕ) ν).card = k := aux_sym_4249.aux_sym_1256.aux_sym_5838.card_eq_lem_126 hinj
    have hwit := log_card_le_of_zmod_lem (w.sys        P h7) w.aux_sym_545 (a := st (e.up ())) (c := st (e.lo ()))
      (J _).aux_sym_3831 (J _).aux_sym_3831 hC.depth (hC.aux_sym_3831 _) (hC.aux_sym_3831 _)
      (fun j μ _ => ⟨(hC.aux_sym_3472 () j  μ).1, (hC.aux_sym_3472 () j μ).2.1⟩) (J _).le_one
      (lo := lo.toNNReal) (hi := hi.toNNReal)
      (NNReal.coe_le_coe.mp (by
        rw [NNReal.coe_one, h_step_21306]
        exact le_trans (by exact_mod_cast hσ1) h_step_41347))
      (by rw [h_step_44547, h_step_21306]; exact hhi)
      (fun j μ h => by rw [h_step_21306, h_step_44547]; exact hs _ j μ h)
      (MeasureMatrixNs54.of_zmod_prime_lem_3                 h_step_50981 (MeasureMatrixNs54.aux_ne_lem_178 e))
      (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 (P : ℕ) ν) (by rw [hcard]; exact hk)
      (σ := σ') (NNReal.coe_le_coe.mp  (by rw [h_step_21306]; exact h_step_41347))
      (fun j μ => (hC.aux_sym_3472 () j μ).2.2.2)
      (NNReal.coe_le_coe.mp (by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_natCast, h_step_44547, hcard]
        exact h_step_16452))
      (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 (P : ℕ) s)
    have h_step_344 : sc.lo ≤ ((P : ℕ) : ℝ) := h_step_43370.1
    rw [eq_of_nnreal_lem_168 w.aux_sym_545 h_step_344 (J _).supp (J _).supp,
      eq_of_measurable_nnreal_lem_2 w.aux_sym_545 h_step_344 (J _).aux_sym_3831.1 (J _).aux_sym_3831.1 (J _).le_one (J _).le_one (J _).supp (J _).supp,
      hcard] at hwit
    rw [h_step_44547] at hwit
    have hsq : nnrealSumDef_5 sc.n st = integralNnrealFinsetDef sc.n (st (e.up ())) (st (e.up ())) +
        integralNnrealFinsetDef sc.n (st (e.lo ()))    (st (e.lo ())) := by
      unfold nnrealSumDef_5
      rw [(MeasureMatrixNs54.finset_ne_lem_5 e).1,       Finset.sum_pair (MeasureMatrixNs54.finset_ne_lem_5 e).2]
    have aux_sym_4448 : nnrealSumDef_3 e sc.n st = integralNnrealFinsetDef_5 sc.n (st (e.up ())) - integralNnrealFinsetDef_5 sc.n (st (e.lo ())) := by
      unfold nnrealSumDef_3
      rw [Fintype.sum_unique]
    have h_step_13688 : X ^ 2 ≤ ((k : ℝ) * σ') ^ 2 * nnrealSumDef_5 sc.n st - 2 * ((k : ℝ) * σ') * nnrealSumDef_3 e sc.n st +
        2 * m * hi ^ 2 * Real.log 2    := by
      rw [hsq, aux_sym_4448]
      have : X ^ 2 = aux_sym_2804 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν)
          (fun v => zmodNnrealDef_14 (w.sys P   h7) sc.n (σ' • st (e.up ())) (σ' • st (e.lo ())) (E (e.up ())) (E (e.lo ())) v)
          (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s)) ^ 2 := rfl
      rw [this]
      refine hwit.trans (le_of_eq ?_)
      ring
    calc (((k : ℝ) * σ')⁻¹ * X) ^ 2    = X ^ 2 / ((k : ℝ) * σ') ^ 2 := by
          rw [mul_pow, inv_pow, inv_mul_eq_div]
      _ ≤ (((k : ℝ) * σ') ^ 2 * nnrealSumDef_5 sc.n st - 2 * ((k : ℝ) * σ') * nnrealSumDef_3 e sc.n st +
            2 * m * hi ^ 2 * Real.log  2) / ((k : ℝ) * σ') ^ 2 :=
          div_le_div_of_nonneg_right   h_step_13688 (by positivity)
      _ = _ := by
          field_simp
  · have h2 : aux_sym_2804 ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν)
        (MeasureMatrixNs54.aux_sym_1053 w P h7 sc.n e st σ' E) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s))) = ((k : ℝ) * σ')⁻¹ * X := by
      rw [aux_sym_10020.aux_eq_lem_14871, ((w.core P).aux_eq_lem_14581 _ 0).2]
      push_cast
      rfl
    have h1 : aux_sym_2804 ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B) =
        aux_sym_2804 (w.A.auxDef_6224 P ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v => zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B)) :=
      (aux_sym_279.aux_eq_lem_7953 P _).symm
    rw [h1]
    have h3 := dist_triangle (w.A.auxDef_6224 P ((AuxNs207.aux_sym_5632 hν (s, 1) σ' R fun v =>
      zmodDef_145 e (fun α => (J α).toAuxStruct96.toAuxStruct302) (ν v)).Y B))
      ((((k : ℝ≥0) * σ')⁻¹) • (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_decl_114 P ν)
        (MeasureMatrixNs54.aux_sym_1053 w P h7 sc.n e st σ' E) (aux_sym_4249.aux_sym_1256.aux_sym_5838.aux_sym_118 P s))) 0
    change dist _ 0 ≤ _
    change _ ≤ _ + aux_sym_2804 _ at h3
    rw [h2] at h3
    linarith

end aux_sym_10207.AuxNs3752
