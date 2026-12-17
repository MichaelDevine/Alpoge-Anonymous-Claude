module
public import Proofs.Measure.MeasureGaloisNumberField286
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Galois.GaloisNumberFieldPolyLe4
public import Proofs.Measure.MeasureGaloisNumberField362
public import Proofs.Measure.MeasureGaloisNumberFieldLe377
public import Proofs.Measure.MeasureGaloisNumberField272

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

theorem of_nnreal_lem_445 {n n' : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (h : n ≤ n') : AuxNs5949 n' a :=
  ⟨ha.1, ha.2.1, ha.2.2.1, fun m hm => ha.2.2.2 m (le_trans h hm)⟩

theorem nnreal_indicator_eq_of_finset_lem (g : aux_sym_6503) (s : Finset ℕ) {i : ℕ} {μ : ℝ} (hμ : μ ∈ g.aux_sym_2084 i) :
    ∑ j ∈ s, (g.aux_sym_2084 j).indicator (1 : ℝ → ℝ≥0) μ = if i ∈ s then 1 else 0 := by
  by_cases hi : i ∈ s
  · rw [Finset.sum_eq_single_of_mem i hi fun j _ hj =>
      Set.indicator_of_notMem (fun h' => Set.disjoint_left.mp (g.aux_lem_21761 hj) h' hμ) _]
    simp [hi, Set.indicator_of_mem hμ]
  · rw [if_neg hi]
    exact Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem
      (fun h' => Set.disjoint_left.mp (g.aux_lem_21761 (by rintro rfl; exact hi hj)) h' hμ) _

theorem aux_lem_4742 (g : aux_sym_6503) {i₀ i₁ : ℕ} (h : i₁ ≤ g.K) : g.AuxNs4445 (g.nnrealFinsetIndicatorDef_9 i₀ i₁) := by
  refine ⟨fun m i _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · rw [nnreal_indicator_eq_of_finset_lem g _ hμ, nnreal_indicator_eq_of_finset_lem g _ hμ']
    · rfl
  · unfold aux_sym_6503.nnrealFinsetIndicatorDef_9
    split_ifs
    · refine Finset.sum_eq_zero fun j hj => Set.indicator_of_notMem (hμ j ?_) _
      exact lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 h
    · rfl

theorem aux_le_lem_3189 {t a : ℝ} (ht : 1 ≤ t) {m k : ℕ} (h : a ≤ t ^ k) :
    a * (t ^ (m + k))⁻¹ ≤ (t ^ m)⁻¹ := by
  have aux_sym_3163 : 0 < t ^ k := pow_pos (by linarith) _
  have htm : 0 < t ^ m := pow_pos (by linarith) _
  rw [pow_add, mul_inv, ← mul_assoc, mul_comm a, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.mpr htm.le)
    (by rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ h aux_sym_3163.le)

theorem aux_le_lem_344 {x T : ℝ} (hT : 1 ≤ T) (h : x ^ 10 ≤ T) : x ≤ T ∧ x ^ 2 ≤ T := by
  constructor
  · by_cases hx : x ≤ 1
    · linarith
    · exact le_trans (le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)) h
  · by_cases hx : x ^ 2 ≤ 1
    · linarith
    · have : x ^ 2 ≤ (x ^ 2) ^ 5 := le_self_pow₀ (le_of_lt (not_le.mp hx)) (by norm_num)
      calc x ^ 2 ≤ (x ^ 2) ^ 5 := this
        _ = x ^ 10 := by ring
        _ ≤ T := h

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1960

namespace aux_sym_9833.Field.AuxNs305.AuxNs6869
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_finset_le_lem_14 (hH : expNnrealDef_4 L) (c₂ : ℕ) (hc₂ : 10 ≤ c₂) : ∃ h_step_42504 : ℕ, c₂ ≤ h_step_42504 ∧ ∀ cF : ℕ, h_step_42504 ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA aux_sym_6470 : κ → ℕ) (S : κ → AuxNs38 g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.AuxNs3532 sc (q α) (fun τ' => (algHomDef_44 σ (g.aux_sym_4361 (iA α) (aux_sym_6470 α)) (S α) τ').aux_sym_3831))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α)) (V : ∀ α, aux_sym_1797 → Θ α) (Ps : Finset (aux_sym_360 L)) (s : κ → aux_sym_360 L → ℝ),
      AuxNs4173 w c sc g σ iA aux_sym_6470 S q X V Ps s →
    ∀ sc₂ : AuxStruct286, auxDef_13731 w sc sc₂ g c₂ cF →
      ∀ p ∈ Ps, ∃ K : AuxNs3404 w c₂ cF sc₂ (logDef_70 g sc.T) sc.T σ p κ,
        K.iA = iA ∧ K.Γ = aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T) ∧
          K.algHomNnrealDef_10 (finsetDef_61 (Ps := Ps) g sc.T sc.n q) (algHomNnrealFinsetDef_2 g σ sc.n iA aux_sym_6470 S) := by
  obtain ⟨cH, h_step_39626, aux_sym_5952⟩ := alg_hom_log_le_lem_5 hH c₂ hc₂
  refine ⟨cH + 10, by omega, fun cF hcF => ?_⟩
  obtain ⟨c₁, hc₁⟩ := aux_sym_5952 cF hcF
  obtain ⟨c₃, hc₃⟩ := AuxNs1960.alg_hom_log_ne_zero_lem (L := L) cF
  refine ⟨max c₁ c₃, fun c hc w sc g σ κ _ _ iA aux_sym_6470 S q _ J Θ _ _ _ X V Ps s h sc₂ hI p hp => ?_⟩
  obtain ⟨sc₁, ⟨h_step_31824, h_step_40022, h_step_25026, h_step_42335⟩, h_step_53592, h_step_7975, h_step_17385, h_step_2083, h_step_33630, h_step_23851, h_step_11666, h_step_20624⟩ :=
    hc₁ c (le_of_max_le_left hc) w sc sc₂ g h.aux_sym_7415 h.eta hI
  have h_step_51285 := hc₃ c (le_of_max_le_right hc) w sc g σ κ iA aux_sym_6470 S q X V Ps s h fun α => (J α 1).log_fld_15
  obtain ⟨⟨h_step_7665, h2n, h_step_31031, h_step_10908, h_step_44630⟩, h_step_1831, ⟨h_step_28246, h_step_31494, h_step_49802⟩, h_step_6614, h_step_19441, h_step_4520⟩ := hI
  obtain ⟨h_step_34589, h_step_29760, h_step_28935, -⟩ := h.aux_sym_5528 p hp
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_23726 : sc.T ≤ sc₂.T := by rw [h_step_44630]; exact le_self_pow₀ aux_sym_9572 (by norm_num)
  have aux_sym_799 : (1 : ℝ) ≤ sc₂.T := le_trans aux_sym_9572 h_step_23726
  have h_step_15981 : (100 : ℝ) ≤ sc₂.T := le_trans hT h_step_23726
  have h_step_27655 : Real.exp (g.K * g.η) ≤ sc.T := h.aux_sym_7415.2.1.2.1
  have h_step_54648 : sc.T ^ c ≤ g.β := h.aux_sym_7415.2.1.2.2.1
  have h_step_10953 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_54648
  have h_step_49661 : w.aux_sym_9065 ^ 10 ≤ sc.T := h.aux_sym_7415.2.2.2
  obtain ⟨h_step_45000, h_step_4401⟩ := AuxNs1960.aux_le_lem_344 aux_sym_9572 h_step_49661
  have hP2 : 2 ≤ aux_sym_1974 p := (p.1.P).2.two_le
  have hP1 : (1 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast le_trans (by norm_num) hP2
  have h_step_45764 : Fintype.card w.D = Module.finrank ℚ L := (Module.finrank_eq_card_basis w.b).symm
  have aux_sym_1538 : 1 ≤ Fintype.card w.D := by rw [h_step_45764]; exact Module.finrank_pos
  have h_step_44540 : (aux_sym_1974 p : ℝ) ≤ sc.T :=
    le_trans (le_self_pow₀ hP1 (by omega)) h_step_28935
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have h_step_38452 : (Fintype.card w.D : ℝ) ≤ (2 : ℝ) ^ Fintype.card w.D := by
      exact_mod_cast (Nat.lt_two_pow_self (n := Fintype.card w.D)).le
    refine le_trans h_step_38452 (le_trans ?_ h_step_28935)
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hP2) _
  have h_step_50758 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← h_step_45764]; exact h_step_53920
  have h_step_30688 : (Fintype.card κ : ℝ) ≤ sc.T := h.card
  set Q := aux_sym_11017 p with hQ
  have h_step_8187 : 1 ≤ Q := one_le_pow₀ hP1
  have h_step_49029 : Q ≤ sc.T := by
    refine le_trans (pow_le_pow_right₀ hP1 ?_) h_step_28935
    have := (finrank_ideal_le_lem_7 p).2.2
    rw [← h_step_45764] at this
    exact le_trans (Nat.sub_le _ _) this
  have htop : ∀ α, logDef_10 (logDef_70 g sc.T) (iA α) Q ≤ (logDef_70 g sc.T).K := by
    intro α
    have h_step_47289 : iA α ≤ g.K := le_trans (h.tiles α).1 (h.tiles α).2
    have hfl : ⌊Real.log Q / g.η⌋₊ ≤ ⌈Real.log sc.T / g.η⌉₊ :=
      le_trans (Nat.floor_mono (div_le_div_of_nonneg_right
        (Real.log_le_log (by linarith) h_step_49029) g.fld_2681.le)) (Nat.floor_le_ceil _)
    show iA α + ⌊Real.log Q / g.η⌋₊ - 1 ≤ g.K + ⌈Real.log sc.T / g.η⌉₊
    omega
  have h_step_30031 : ∀ α, AuxNs5949 sc.n (nnrealDef_131 (logDef_70 g sc.T) (iA α) Q) := fun α =>
    AuxNs1960.of_nnreal_lem_445 (exp_log_ne_zero_lem_15 (logDef_70 g sc.T) (iA α) h_step_8187).2.1 sc.aux_sym_1418
  have h_step_36535 : ∀ α, (logDef_70 g sc.T).AuxNs4445 (nnrealDef_131 (logDef_70 g sc.T) (iA α) Q) := fun α =>
    AuxNs1960.aux_lem_4742 _ (htop α)
  have h_step_22516 : ∀ α, ∀ m μ, nnrealDef_131 (logDef_70 g sc.T) (iA α) Q m μ ≤ 1 := fun α =>
    (exp_log_ne_zero_lem_15 (logDef_70 g sc.T) (iA α) h_step_8187).2.2.1
  have h_step_22987 : (1 : ℝ) ≤ g.β * sc₂.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_799
  have hadm : ∀ N : ℕ, sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ N →
      sc.Y ^ sc.n * (g.β * sc₂.T) ^ cH ≤ N := by
    intro N hN
    rw [h_step_42335, h_step_40022, h_step_53592, Real.rpow_natCast] at hN
    rcases le_or_gt 0 (sc.Y ^ sc.n) with h_step_33655 | h_step_33655
    · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_22987 (by omega)) h_step_33655) hN
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg h_step_33655.le (pow_nonneg (by linarith) _))
        (Nat.cast_nonneg _)
  let U : w.AuxNs4423 sc₁ σ κ (fun α => nnrealDef_131 (logDef_70 g sc.T) (iA α) Q) g.β cF :=
    { aux_sym_3394 := fun α N _ hN aux_sym_5417 => Classical.choose
        (h_step_20624 σ (nnrealDef_131 (logDef_70 g sc.T) (iA α) Q) N (h_step_30031 α) (h_step_36535 α) (h_step_22516 α) (hadm N hN)
          (by rw [← h_step_53592]; exact aux_sym_5417)) }
  have he₂ : sc₂.e ≤ 1 / 100 := by
    rw [h_step_1831, one_div]
    exact inv_anti₀ (by norm_num) (le_trans h_step_15981 (le_self_pow₀ aux_sym_799 (by omega)))
  have h_step_20872 : 0 ≤ sc₂.e := sc₂.aux_sym_1729.le
  have h_step_18868 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have he : 3600 * (Fintype.card κ : ℝ) * sc₁.e ≤ sc₂.e := by
    rw [h_step_17385, h_step_1831]
    refine AuxNs1960.aux_le_lem_3189 aux_sym_799 ?_
    calc 3600 * (Fintype.card κ : ℝ) ≤ sc₂.T ^ 2 * sc₂.T := by
          have h_step_48463 : (3600 : ℝ) ≤ sc₂.T ^ 2 :=
            le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_step_15981 2)
          exact mul_le_mul h_step_48463 (le_trans h_step_30688 h_step_23726) h_step_18868 (pow_nonneg (by linarith) 2)
      _ = sc₂.T ^ 3 := by ring
      _ ≤ sc₂.T ^ 10 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
  have hε : (Fintype.card κ : ℝ) * sc₁.e + sc₂.e / 2 ≤ 1 / 10 := by
    have h_step_30326 : 0 ≤ sc₁.e := sc₁.aux_sym_1729.le
    have : 0 ≤ (Fintype.card κ : ℝ) * sc₁.e := mul_nonneg h_step_18868 h_step_30326
    linarith
  have hG : (50 * w.aux_sym_9065 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2 * sc₁.G ≤ sc₂.G := by
    have h_step_41509 : 0 ≤ sc₁.G := by linarith [sc₁.aux_sym_10381, sc₁.aux_sym_5686]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h_step_41509) h_step_23851
    have hc : 2500 * w.aux_sym_9065 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc₂.T := by
      calc 2500 * w.aux_sym_9065 ^ 2 * (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 2 * sc.T * sc.T ^ 4 := by
            have aux_sym_10464 : (2500 : ℝ) ≤ sc.T ^ 2 :=
              le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 2)
            have e1 : 2500 * w.aux_sym_9065 ^ 2 ≤ sc.T ^ 2 * sc.T :=
              mul_le_mul aux_sym_10464 h_step_4401 (sq_nonneg _) (pow_nonneg aux_sym_4786.le 2)
            have e2 : (Fintype.card κ : ℝ) ^ 4 ≤ sc.T ^ 4 := pow_le_pow_left₀ h_step_18868 h_step_30688 4
            exact mul_le_mul e1 e2 (pow_nonneg h_step_18868 4) (mul_nonneg (pow_nonneg aux_sym_4786.le 2) aux_sym_4786.le)
        _ = sc.T ^ 7 := by ring
        _ ≤ sc.T ^ 30 := pow_le_pow_right₀ aux_sym_9572 (by norm_num)
        _ = sc₂.T := h_step_44630.symm
    calc (50 * w.aux_sym_9065 * (Fintype.card κ : ℝ) ^ 2 * sc₂.T) ^ 2
        = (2500 * w.aux_sym_9065 ^ 2 * (Fintype.card κ : ℝ) ^ 4) * sc₂.T ^ 2 := by ring
      _ ≤ sc₂.T * sc₂.T ^ 2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
      _ = sc₂.T ^ 3 := by ring
  have ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₁.e * sc₁.T ^ 2 ≤ (sc₂.T ^ 5)⁻¹ := by
    rw [h_step_17385, h_step_53592, show c₂ + 10 = 5 + (c₂ + 5) by omega]
    have h_step_41509 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T ^ (c₂ + 5) := by
      calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2 ≤ sc₂.T * sc₂.T ^ 2 * sc₂.T ^ 2 := by
            have aux_sym_9449 : (0 : ℝ) ≤ sc₂.T := by linarith
            have h_step_47979 : (1000 : ℝ) ≤ sc₂.T :=
              le_trans (by norm_num) (le_trans (pow_le_pow_left₀ (by norm_num) hT 2)
                (by rw [h_step_44630]; exact pow_le_pow_right₀ aux_sym_9572 (by norm_num)))
            have e1 : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 ≤ sc₂.T * sc₂.T ^ 2 :=
              mul_le_mul h_step_47979 (pow_le_pow_left₀ h_step_41509 (le_trans h_step_50758 h_step_23726) 2) (pow_nonneg h_step_41509 2) aux_sym_9449
            exact mul_le_mul e1 le_rfl (pow_nonneg aux_sym_9449 2) (mul_nonneg aux_sym_9449 (pow_nonneg aux_sym_9449 2))
        _ = sc₂.T ^ 5 := by ring
        _ ≤ sc₂.T ^ (c₂ + 5) := pow_le_pow_right₀ aux_sym_799 (by omega)
    calc 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ * sc₂.T ^ 2
        = (1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc₂.T ^ 2) * (sc₂.T ^ (5 + (c₂ + 5)))⁻¹ := by ring
      _ ≤ (sc₂.T ^ 5)⁻¹ := AuxNs1960.aux_le_lem_3189 aux_sym_799 this
  have h_step_52168 : U.aux_sym_8606 sc₂ (sc₂.T ^ 5)⁻¹ := by
    refine AuxNs1686.AuxNs4423.aux_decl_173 w U (AuxNs1686.AuxNs1736.aux_sym_1790 (w := w) h_step_4520.2.2.1) ?_ (h_step_31824.trans h_step_7665.symm)
      (h_step_40022.trans h2n.symm) h_step_7975 (h_step_42335.trans h_step_10908.symm) (le_of_eq h_step_53592.symm) ?_ hε he h_step_11666 ?_ hG
      (inv_le_one_of_one_le₀ (one_le_pow₀ aux_sym_799)) ho
    · rw [h_step_53592]; exact le_trans h_step_45000 h_step_23726
    · intro α; rw [h2n]; exact h_step_30031 α
    · exact le_trans (le_trans h_step_30688 h_step_23726) (le_trans (by linarith) (Real.add_one_le_exp _))
  have hx1 : 1 < auxDef_9944 g sc.T := by
    unfold auxDef_9944
    have h_step_40367 := mul_le_mul h_step_10953 hT (by norm_num) g.fld_2271.le
    have : (1 : ℝ) < g.β * sc.T := by linarith
    exact one_lt_pow₀ this (by norm_num)
  obtain ⟨h_step_52570, h_step_28309, -⟩ := aux_le_lem_10037 hP2 hx1
  have h_step_27423 : (aux_sym_1974 p : ℝ) ≤ g.β * sc.T := le_trans h_step_44540 (le_mul_of_one_le_left aux_sym_4786.le h_step_10953)
  have h_step_5994 : c₂ ≤ cF := by omega
  have h_step_55422 : sc.T⁻¹ ≤ (logDef_70 g sc.T).η := h.eta
  have h_step_56121 : (sc₂.n : ℝ) * Real.log sc₂.Y ≤ sc.T := by rw [h2n, h_step_10908]; exact sc.log_fld_46
  have h_step_1701 : ∀ α, (logDef_70 g sc.T).β * Real.exp (iA α * (logDef_70 g sc.T).η) ≤
      (logDef_70 g sc.T).β * sc.T := fun α =>
    mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by exact_mod_cast le_trans (h.tiles α).1 (h.tiles α).2) g.fld_2681.le)) h_step_27655) g.fld_2271.le
  have h_step_48665 : sc₁.ω = sc₂.ω ∧ sc₁.n = sc₂.n ∧ sc₁.Y = sc₂.Y ∧ sc₁.T = sc₂.T ∧ sc₁.τ = sc₂.τ :=
    ⟨h_step_31824.trans h_step_7665.symm, h_step_40022.trans h2n.symm, h_step_42335.trans h_step_10908.symm, h_step_53592, h_step_7975⟩
  refine ⟨⟨h_step_4520, h_step_5994, h_step_44630, hT, h_step_55422, h_step_49661, h_step_34589, h_step_29760, h_step_28935, h_step_30688, h_step_56121, iA, htop, h_step_1701, sc₁, h_step_48665,
    U, h_step_52168, aux_sym_3226 (aux_sym_1974 p) (auxDef_9944 g sc.T), ⟨_, rfl⟩, h_step_52570, ?_⟩, rfl, rfl, ?_, ?_⟩
  · refine le_trans h_step_28309.le ?_
    show (aux_sym_1974 p : ℝ) * (g.β * sc.T) ^ 3 ≤ (g.β * sc.T) ^ 4
    rw [pow_succ' (g.β * sc.T) 3]
    exact mul_le_mul_of_nonneg_right h_step_27423 (pow_nonneg (mul_nonneg g.fld_2271.le aux_sym_4786.le) 3)
  · intro i
    have := AuxNs1960.le_of_alg_hom_finset_lem_2 g sc.T σ sc.n sc.aux_sym_1418 κ Ps iA aux_sym_6470 S h.depth h.below i
    rw [h2n]; exact this
  · intro γ
    obtain ⟨h0, hY, aux_sym_5417⟩ := h_step_51285 γ
    refine ⟨h0, ?_, aux_sym_5417⟩
    show sc₁.Y ^ sc₁.n * (g.β * sc₁.T) ^ (cF : ℝ) ≤ _
    rw [h_step_42335, h_step_40022, h_step_53592, h_step_44630]
    exact hY

end aux_sym_9833.Field.AuxNs305.AuxNs6869
