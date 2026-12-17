module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs16
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Galois.GaloisNumberFieldRingHomLe4
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero57

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536.MeasureGaloisNs116

open aux_sym_9833

theorem aux_lem_31628 (g : aux_sym_6503) {i j : ℕ} (hij : i < j) {μ : ℝ} (hi : μ ∈ g.aux_sym_2084 i) (hj : μ ∈ g.aux_sym_2084 j) :
    False := by
  have h1 := hi.2
  have h2 := hj.1
  have hij' : i + 1 ≤ j := hij
  have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij'
  have hle : ((i : ℝ) + 1) * g.η ≤ (j : ℝ) * g.η := mul_le_mul_of_nonneg_right hc g.fld_2681.le
  have he := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) g.fld_2271.le
  linarith

theorem nnreal_indicator_eq_lem_2 (g : aux_sym_6503) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 j) (i : ℕ) :
    (g.aux_sym_2084 i).indicator (1 : ℝ → ℝ≥0) μ = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [hμ]
  · rw [Set.indicator_of_notMem]
    intro hi
    rcases lt_or_gt_of_ne h with h' | h'
    · exact aux_lem_31628 g h' hi hμ
    · exact aux_lem_31628 g h' hμ hi

theorem finset_eq_zero_lem_16 (g : aux_sym_6503) (i₀ i₁ m : ℕ) {j : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 j) :
    g.nnrealFinsetIndicatorDef_9 i₀ i₁ m μ = if m = 0 ∧ j ∈ Finset.Ico i₀ i₁ then 1 else 0 := by
  unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
  by_cases hm : m = 0
  · simp [hm, nnreal_indicator_eq_lem_2 g hμ]
  · simp [hm]

theorem aux_lem_2613 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · rw [finset_eq_zero_lem_16 g i₀ i₁ m hμ, finset_eq_zero_lem_16 g i₀ i₁ m hμ']
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · apply Finset.sum_eq_zero
      intro i hi
      rw [Finset.mem_Ico] at hi
      exact Set.indicator_of_notMem (hμ i (by omega)) _
    · rfl

theorem nnreal_le_lem_84 (g : aux_sym_6503) (n : ℕ) :
    AuxNs5949 n (0 : ℕ → ℝ → ℝ≥0) ∧ g.AuxNs4445 (0 : ℕ → ℝ → ℝ≥0) ∧ ∀ m μ, (0 : ℕ → ℝ → ℝ≥0) m μ ≤ 1 :=
  ⟨⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩,
    ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => zero_le_one⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536.MeasureGaloisNs116

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type}
  [Fintype κ] [DecidableEq κ]

variable {ν : Type} [Fintype ν] [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]
  {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ} {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)}
  {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}

theorem aux_exists_lem_273 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi') (hlo : lo ≤ lo') :
    ∃ aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y),
      algHomNnrealDef_12 x y I.hxy X (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) σ lo aux_sym_7877 ∧ aux_sym_7877.AuxNs6111 lo' hi' := by
  classical
  have hx : ∀ m μ, AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) m μ = nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ := by
    intro m μ
    simp only [AuxNs1686.algHomNnrealDef_2]
    rw [if_pos trivial, ← I.fld_1122, I.aux_sym_6711.extend_apply]
  have hy : ∀ τ m μ, AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, τ) m μ = 0 := by
    intro τ m μ
    simp only [AuxNs1686.algHomNnrealDef_2]
    split_ifs
    · rw [Function.extend_apply' _ _ _ (fun ⟨α, hα⟩ => I.fld_915 ⟨α, hα⟩)]
      rfl
    · rfl
  have hoff : ∀ γ τ, τ ≠ σ → AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (γ, τ) = 0 := by
    intro γ τ h
    simp only [AuxNs1686.algHomNnrealDef_2]
    rw [if_neg h]
  have hx1 : ∀ m μ, 1 ≤ m → nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) m μ = 0 := by
    intro m μ hm
    simp [nnrealDef_131, aux_sym_6503.nnrealFinsetIndicatorDef_9, show m ≠ 0 by omega]
  have aux_sym_9572 : 1 ≤ aux_sym_5427 := by linarith [K.fld_1559]
  have h_step_50869 : 1 ≤ sc.T := by rw [K.T_eq]; exact one_le_pow₀ aux_sym_9572
  have h_step_13241 : sc.T ^ c ≤ g.β := K.aux_sym_7415.1.2.2.2.1
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ h_step_50869).trans h_step_13241
  have hΓ : sc.T ^ c ≤ (K.Γ : ℝ) := by
    have h1 : g.β ≤ g.β * aux_sym_5427 := le_mul_of_one_le_right (by linarith) aux_sym_9572
    have h2 : 1 ≤ g.β * aux_sym_5427 := h_step_10953.trans h1
    have h3 : g.β * aux_sym_5427 ≤ (g.β * aux_sym_5427) ^ 3 := le_self_pow₀ h2 (by norm_num)
    linarith [K.fld_2857]
  have hQ : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x :=
    (mul_le_mul_of_nonneg_left hΓ (Nat.cast_nonneg _)).trans I.ratio
  have h_step_32047 : lo ≤ g.β * sc.T ^ 2 := by
    have h_step_54424 : aux_sym_5427 ≤ sc.T := by rw [K.T_eq]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
    have h2 : aux_sym_5427 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_step_54424 2
    calc lo ≤ hi := I.lo_le
      _ ≤ g.β * aux_sym_5427 ^ 2 := I.aux_sym_6003
      _ ≤ g.β * sc.T ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  have hν : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 + 2 := by linarith [I.card]
  have hN : K.U.aux_sym_7570 (fun α => aux_sym_4014 (pos α)) := K.aux_lem_28808 fun α => K.aux_lem_10108 (I.fld_2778 α)
  have h_step_19489 : ∀ α, AuxNs5949 sc.n (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) ∧ g.AuxNs4445 (nnrealDef_131 g (K.iA α) (aux_sym_11017 p)) ∧
      ∀ m μ, nnrealDef_131 g (K.iA α) (aux_sym_11017 p) m μ ≤ 1 := by
    intro α
    have J := K.U.aux_sym_3394 α (aux_sym_4014 (pos α)) (hN α).2.1 (hN α).2.2
    refine ⟨?_, MeasureGaloisNs116.aux_lem_2613 g (K.fld_1628 α), J.le_one⟩
    have hs := J.aux_sym_3831
    rw [K.fld_2865.2.1] at hs
    exact hs
  have aux_sym_1515 : ∀ γ τ, AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (γ, τ) = 0 ∨
      ∃ α, AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (γ, τ) = nnrealDef_131 g (K.iA α) (aux_sym_11017 p) := by
    intro γ τ
    by_cases hτ : τ = σ
    · by_cases hγ : ∃ α, pos α = γ
      · obtain ⟨α, rfl⟩ := hγ
        refine Or.inr ⟨α, ?_⟩
        simp only [AuxNs1686.algHomNnrealDef_2]
        rw [if_pos hτ, I.aux_sym_6711.extend_apply]
      · refine Or.inl ?_
        simp only [AuxNs1686.algHomNnrealDef_2]
        rw [if_pos hτ, Function.extend_apply' _ _ _ hγ]
        rfl
    · exact Or.inl (hoff γ τ hτ)
  have h_step_22432 : K.algHomNnrealDef_10 aux_sym_4014 (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K)) := by
    refine ⟨fun i => ?_, I.ok.2⟩
    obtain ⟨γ, τ⟩ := i
    rcases aux_sym_1515 γ τ with h | ⟨α, h⟩
    · rw [h]
      exact MeasureGaloisNs116.nnreal_le_lem_84 g sc.n
    · rw [h]
      exact h_step_19489 α
  have hint : ∀ m μ, AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, σ) m μ ≤ AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) m μ ∧
      AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) (m + 1) μ ≤ AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, σ) m μ := by
    intro m μ
    simp only [hy, hx]
    rw [hx1 (m + 1) μ (by omega)]
    exact ⟨bot_le, le_rfl⟩
  have aux_sym_3898 : ∀ m μ, (AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) m μ : ℝ) - AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, σ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ lo * ((AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) m μ : ℝ) -
        AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, σ) m μ) ∧
      lo * ((AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, σ) m μ : ℝ) - AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, σ) m μ) ≤ μ := by
    intro m μ h
    simp only [hy, hx, NNReal.coe_zero, sub_zero] at h ⊢
    rcases aux_sym_10159.aux_sym_5182 g (K.iA α₀) (aux_sym_11017 p) m μ with h0 | h1
    · exact absurd (by rw [h0]; rfl) h
    · have hw := I.fld_2575 m μ h
      rw [h1, NNReal.coe_one, mul_one]
      refine ⟨?_, hlo.trans hw.1⟩
      have hd : g.β / sc.T ^ 2 ≤ g.β := div_le_self (by linarith) (one_le_pow₀ h_step_50869)
      linarith [I.aux_sym_4805]
  have heq : ∀ τ', τ' ≠ σ → AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (x, τ') = AuxNs1686.algHomNnrealDef_2 pos σ (algHomNnrealDef_3 K) (y, τ') :=
    fun τ' h => by rw [hoff x τ' h, hoff y τ' h]
  obtain ⟨aux_sym_7877, h_step_49945⟩ := AuxNs2624.exists_of_alg_hom_nnreal_lem K hc hc₂ h_step_22432 hν I.aux_sym_4795 I.hxy hQ σ I.aux_sym_4805 h_step_32047 hint aux_sym_3898 heq
  refine ⟨aux_sym_7877, h_step_49945, ?_⟩
  intro m μ h
  obtain ⟨hτ, -, -, -, -, -, -, ha⟩ := h_step_49945
  rw [ha, ha] at h
  have e1 : aux_sym_6703 x y I.hxy none = x := rfl
  have e2 : aux_sym_6703 x y I.hxy (some (.inr aux_sym_7877.j)) = y := rfl
  rw [e1, e2, hτ, hy, hx, NNReal.coe_zero, sub_zero] at h
  exact I.fld_2575 m μ h

theorem aux_le_lem_5777 (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) (I : AlgHomNnrealCardStruct K aux_sym_4014 a aux_sym_3172 Λ X x y lo hi pos α₀ lo' hi') :
    lo' ≤ hi' := by
  have hf1 : ringHomDef_152 p ≠ 1 := fun h => I.hσ ((iff_of_alg_hom_lem_3 p K.frob).1 h)
  have hf2 : 2 ≤ ringHomDef_152 p := by
    have := GaloisNumberFieldNs8.aux_le_lem_5162 p
    omega
  have hP2 : (2 : ℝ) ≤ aux_sym_1974 p := by exact_mod_cast p.1.P.2.two_le
  have hQ : (aux_sym_1974 p : ℝ) ≤ aux_sym_11017 p := by
    unfold aux_sym_11017
    exact le_self_pow₀ (by linarith) (by omega)
  obtain ⟨hm, -, -, -⟩ := exp_log_ne_zero_lem_15 g (K.iA α₀) (show 1 ≤ aux_sym_11017 p by linarith)
  have hpos : 0 < integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p)) := by
    have hl : Real.log 2 ≤ Real.log (aux_sym_11017 p) := Real.log_le_log (by norm_num) (by linarith)
    have h2 := Real.log_two_gt_d9
    have h3 := g.fld_1681
    linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p) 0 μ : ℝ) ≠ 0 := by
    by_contra h0
    push_neg at h0
    have h_step_44196 : integralNnrealFinsetDef_3 1 (nnrealDef_131 g (K.iA α₀) (aux_sym_11017 p)) = 0 := by simp [integralNnrealFinsetDef_3, h0]
    linarith
  exact (I.fld_2575 0 μ hμ).1.trans (I.fld_2575 0 μ hμ).2

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs6536
