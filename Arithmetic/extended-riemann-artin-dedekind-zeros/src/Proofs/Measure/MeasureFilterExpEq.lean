module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasurableMeasureZmod34
public import Proofs.Finset.FinsetLe13
public import Proofs.Measure.MeasureDistNnrealEq9
public import Proofs.Measure.MeasurableExpLog
public import Proofs.Measure.MeasureContinuousExpNeZero
public import Proofs.General.NnrealLe3
public import Proofs.Measure.MeasurableMeasureIntegrableLe46
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureExpLogLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs1394
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

theorem eq_of_nnreal_lem_156 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.AuxNs3805 sc q a) : (cast (congrArg (fun c => w.AuxNs3805 sc q c) h) J).toAuxStruct96.toAuxStruct302 = J.toAuxStruct96.toAuxStruct302 := by
  subst h
  rfl

theorem exp_log_le_lem_110 (hTS : AuxNs77.zmodExpLogDef_2) (h_step_8873 : aux_sym_9833.expNnrealDef_4) (h_step_27684 : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g f)) (J' : ∀ l : Fin (r + 1), w.AuxNs3805 sc q' (nnrealFinsetIndicatorDef_3 g f r l)),
      AuxNs207.aux_sym_7087 (zmodNnrealDef r 0 J q' ϖ R)
        (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-(A : ℝ)))) :
    ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), AuxNs1240 c₀ sc g →
    aux_sym_4585 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → aux_sym_7357.auxDef_12108 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r : ℕ), 1 ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ (U : Finset ℕ) (n' : ℕ), r ≤ n' → n' ≤ sc.n →
      (∀ i ∈ U, i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (q q' : ℕ) [NeZero q] [NeZero q'], (∃ e' : ℕ, q' = 2 ^ e') → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) → (C : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q' →
    ∀ (J : w.AuxNs3805 sc q (nnrealFinsetIndicatorDef_6 g fun i => if i ∈ U then n' else 0))
      (J' : ∀ l : Fin (r + 1), w.AuxNs3805 sc q' (nnrealFinsetIndicatorDef_2 g U r l)),
      AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 (5 * r : ℝ≥0) (zmodNnrealDef r 0 J q' ϖ R))
        (AuxStruct302.smul (r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-(A : ℝ))) := by
  obtain ⟨h_step_13413, hF⟩ := h_step_27684
  obtain ⟨h_step_13021, hR⟩ := AuxNs2957.exp_log_ne_zero_lem_4 h_step_8873
  refine ⟨max (max h_step_13413 h_step_13021) 2, ?_⟩
  intro ce hce A
  obtain ⟨C₁, c₁, h1⟩ := hF ce (by omega) (A + 1)
  obtain ⟨aux_sym_2847, h_step_44942⟩ := hR ce (by omega)
  obtain ⟨cF, h_step_51983⟩ := aux_sym_5838.AuxNs5409.log_nnreal_le_lem_10 h_step_8873 ce
  obtain ⟨aux_sym_9789, hE⟩ := AuxNs2957.nnreal_le_lem_12 A
  refine ⟨max C₁ 1, max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11, ?_⟩
  intro w sc g h_step_4520 h_step_10817 hG h_step_50137 h_step_29810 he Θ r hr1 hrn h_step_8765 hΘ aux_sym_7601 h_step_55190 h_step_35486 hη ϖ i₀ hi₀ hK hϖ U n' h_step_42534 h_step_25850 hU
    R hR1 h_step_2433 q q' _ _ aux_sym_5010 h_step_55426 aux_sym_5417 hq' J J'
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith [sc.aux_sym_5686]
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := aux_sym_9572.trans sc.aux_sym_10381
  have h_step_36657 : (1 : ℝ) ≤ Θ := by linarith
  have h_step_49283 : sc.T ≤ g.β := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_10817.2.2.1
  have h_step_45884 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hY : (0 : ℝ) ≤ sc.Y ^ sc.n := pow_nonneg (by linarith [AuxNs2957.aux_le_lem_7825 sc]) _
  have h_step_43586 : ∀ k, k ≤ max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11 →
      (g.β * sc.T) ^ k ≤ (g.β * sc.T) ^ max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11 :=
    fun k hk => pow_le_pow_right₀ h_step_45884 hk
  have h_step_2826 : (1 : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r := one_le_pow₀ (by exact_mod_cast le_max_right C₁ 1)
  have h_step_40341 : ∀ k, k ≤ max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11 → sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤ q' := by
    intro k hk
    have h_step_48525 : sc.Y ^ sc.n * (g.β * sc.T) ^ k ≤
        sc.Y ^ sc.n * (g.β * sc.T) ^ max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11 :=
      mul_le_mul_of_nonneg_left (h_step_43586 k hk) hY
    have h2' := le_mul_of_one_le_left
      (mul_nonneg hY (pow_nonneg (by linarith : (0 : ℝ) ≤ g.β * sc.T) (max (max (max c₁ aux_sym_2847) (max cF aux_sym_9789)) 11))) h_step_2826
    rw [mul_assoc] at hq'
    linarith
  have h_step_7959 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
  have h_step_51316 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have h_step_29097 : Real.log q' ≤ sc.T := by linarith
  have h_step_33239 : (q' : ℝ) * sc.T ^ 10 ≤ q := by
    have h3 : (1 : ℝ) ≤ 3 ^ r * (r + 1) := by
      have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := r)
      have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
      nlinarith
    have h_step_53183 : (0 : ℝ) ≤ q' * sc.T ^ 10 := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg aux_sym_4786.le _)
    calc (q' : ℝ) * sc.T ^ 10 = (q' * sc.T ^ 10) * 1 := by ring
      _ ≤ (q' * sc.T ^ 10) * (3 ^ r * (r + 1)) := mul_le_mul_of_nonneg_left h3 h_step_53183
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_55426
  have hf_le : ∀ i, (fun i => if i ∈ U then n' else 0) i ≤ sc.n := by
    intro i
    dsimp only
    split_ifs <;> omega
  have h_step_17037 : ∀ i, (fun i => if i ∈ U then n' else 0) i ≠ 0 →
      i < g.K ∧ g.aux_sym_2084 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ) := by
    intro i hi
    dsimp only at hi
    by_cases h : i ∈ U
    · exact hU i h
    · simp [h] at hi
  have hst : ∀ l : ℕ, AuxNs5949 sc.n (nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => AuxNs2957.of_nnreal_lem_328 (AuxNs2957.mem_of_finset_lem_88 g U n' r l) h_step_25850
  have hle : ∀ l : ℕ, ∀ j μ, nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l j μ ≤ 1 :=
    fun l => AuxNs2957.aux_le_lem_7590 g _ hr1 l
  have hon : ∀ l : ℕ, g.AuxNs4445 (nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l) :=
    fun l => AuxNs2957.aux_lem_7216 g _ r l
  have h_step_37521 : g.β⁻¹ ≤ sc.τ := h_step_4520.1.2
  have h_step_35565 : aux_sym_4585 cF sc g sc.T := AuxNs2957.aux_lem_15531 (by omega) h_step_10817
  have h_step_52251 : (g.β * sc.T) ^ cF ≤ sc.G := (h_step_43586 cF (by omega)).trans hG
  have aux_sym_2506 : ∀ l : Fin (r + 1), w.AuxNs3805 sc q' (nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l) := fun l =>
    (h_step_51983 w sc g h_step_35565 h_step_52251 he h_step_37521 _ q' (hst l) (hon l) (hle l) (h_step_40341 cF (by omega)) h_step_29097).some
  have h_step_48988 : ∀ l : Fin (r + 1),
      w.AuxNs3805 sc q' (fun j μ => nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := fun l =>
    (h_step_51983 w sc g h_step_35565 h_step_52251 he h_step_37521 _ q' (AuxNs2957.of_nnreal_lem_9 _ (hst l)) (AuxNs2957.of_nnreal_lem_351 _ (hon l))
      (fun j μ => tsub_le_self.trans (hle l j μ)) (h_step_40341 cF (by omega)) h_step_29097).some
  have hi₀' : ⌈(C₁ : ℝ) * Real.log Θ / g.η⌉₊ ≤ i₀ := by
    refine le_trans (Nat.ceil_mono ?_) hi₀
    have hl : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
    have hC : (C₁ : ℝ) ≤ ((max C₁ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left C₁ 1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC hl) g.fld_2681.le
  have h_step_25148 : (C₁ : ℝ) ^ r * sc.Y ^ sc.n * (g.β * sc.T) ^ c₁ ≤ q' := by
    have hC : (C₁ : ℝ) ^ r ≤ ((max C₁ 1 : ℕ) : ℝ) ^ r :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast le_max_left C₁ 1) r
    have hb : 0 ≤ (g.β * sc.T) ^ c₁ := pow_nonneg (by linarith) _
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hC hY) (h_step_43586 c₁ (by omega)) hb
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hY)).trans hq'
  have hA := h1 w sc g (AuxNs2957.aux_lem_11334 (by omega) h_step_4520) (AuxNs2957.aux_lem_15531 (by omega) h_step_10817)
    ((h_step_43586 c₁ (by omega)).trans hG) h_step_50137 ((pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_29810) he Θ r hr1 hrn h_step_8765 hΘ
    ((pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601) h_step_55190 h_step_35486 hη ϖ i₀ hi₀' hK hϖ
    (fun i => if i ∈ U then n' else 0) hf_le h_step_17037 R hR1 h_step_2433 q q' h_step_55426 aux_sym_5417 h_step_25148 J aux_sym_2506
  have h_step_22753 := AuxNs207.aux_sym_7087.aux_sym_1960 (5 * r : ℝ≥0) hA
  have hB := AuxNs2957.of_nnreal_lem_372 (w := w) (10 * r : ℝ≥0) (1 / 2)
    (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (aux_sym_2506 α.2).toAuxStruct96.toAuxStruct302)
  rw [show (10 * r : ℝ≥0) * (1 / 2) = 5 * r by apply NNReal.eq; push_cast; ring] at hB
  have h_step_42760 : AuxNs1240 h_step_13021 sc g := AuxNs2957.aux_lem_11334 (by omega) h_step_4520
  have h_step_25227 : aux_sym_4585 aux_sym_2847 sc g sc.T := AuxNs2957.aux_lem_15531 (by omega) h_step_10817
  have h_step_54421 : (g.β * sc.T) ^ aux_sym_2847 ≤ sc.G := (h_step_43586 aux_sym_2847 (by omega)).trans hG
  have aux_sym_10077 : ∀ l : Fin (r + 1),
      AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 (1 / 2) (aux_sym_2506 l).toAuxStruct96.toAuxStruct302) (h_step_48988 l).toAuxStruct96.toAuxStruct302 (aux_sym_7357.aux_decl_302 sc 4) := fun l =>
    h_step_44942 w sc g h_step_42760 h_step_25227 h_step_54421 h_step_50137 he _ n' h_step_25850 (AuxNs2957.mem_of_finset_lem_88 g U n' r l) (hle l) (hon l) i₀ _
      (AuxNs2957.le_of_log_lem_54 g hK) (AuxNs2957.aux_sym_8665 g sc.aux_sym_5686) (AuxNs2957.log_finset_ne_zero_of_exp_lem g U n' r l i₀ ϖ hϖ hU)
      q q' aux_sym_5010 h_step_33239 aux_sym_5417 (h_step_40341 aux_sym_2847 (by omega)) (aux_sym_2506 l) (h_step_48988 l)
  have h_step_45179 : 0 ≤ aux_sym_7357.aux_decl_302 sc 4 := Real.rpow_nonneg aux_sym_4786.le _
  have hC := MeasurableMeasureNs90.card_of_nnreal_lem_6 (θ := 1 / 2) h_step_45179 (fun α : Unit × Fin (r + 1) => aux_sym_2506 α.2)
    (fun α => h_step_48988 α.2) (fun α => aux_sym_10077 α.2)
  have hC' := AuxNs207.aux_sym_7087.smul (10 * r : ℝ≥0) hC
  have aux_sym_2099 : ∀ l : Fin (r + 1), nnrealFinsetIndicatorDef_2 g U r l =
      (10 : ℝ≥0) • (fun j μ => nnrealFinsetIndicatorDef_3 g (fun i => if i ∈ U then n' else 0) r l j μ - 1 / 2) := by
    intro l
    rw [AuxNs2957.nnreal_mem_of_finset_lem g U hr1 h_step_42534 l, smul_smul]
    norm_num
  have hD := MeasurableMeasureNs90.of_nnreal_lem_118 (10 : ℝ≥0) (fun α : Unit × Fin (r + 1) => h_step_48988 α.2)
    (fun α => cast (congrArg (fun b => w.AuxNs3805 sc q' b) (aux_sym_2099 α.2)) (J' α.2))
  have hD' := AuxNs207.aux_sym_7087.smul (r : ℝ≥0) hD
  have h_step_44373 : (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) =>
      (cast (congrArg (fun b => w.AuxNs3805 sc q' b) (aux_sym_2099 α.2)) (J' α.2)).toAuxStruct96.toAuxStruct302) =
      AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302 := by
    congr 1
    funext α
    exact eq_of_nnreal_lem_156 (aux_sym_2099 α.2) (J' α.2)
  intro X hX
  have e1 := h_step_22753 X hX
  have e2 := hB X hX
  have aux_sym_7858 := hC' X hX
  have aux_sym_755 := hD' X hX
  rw [h_step_44373] at aux_sym_755
  have hd : (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (h_step_48988 α.2).toAuxStruct96.toAuxStruct302)).Y X =
      (AuxStruct302.smul (r : ℝ≥0) (AuxStruct302.smul 10 (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (h_step_48988 α.2).toAuxStruct96.toAuxStruct302))).Y X := by
    show (10 * r : ℝ≥0) • _ = (r : ℝ≥0) • (10 : ℝ≥0) • _
    rw [smul_smul, mul_comm]
  rw [← hd] at aux_sym_755
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = ((r + 1 : ℕ) : ℝ) := by simp
  rw [hcard] at aux_sym_7858 aux_sym_755
  have h_step_42058 := hE sc ce (by omega) he Θ r h_step_8765 hΘ ((pow_le_pow_right₀ h_step_36657 (by omega)).trans aux_sym_7601)
  have h_step_35581 := dist_triangle4 ((AuxNs207.aux_sym_1960 (5 * r : ℝ≥0) (zmodNnrealDef r 0 J q' ϖ R)).Y X)
    ((AuxNs207.aux_sym_1960 (5 * r : ℝ≥0) (AuxStruct302.smul (10 * r : ℝ≥0)
      (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (aux_sym_2506 α.2).toAuxStruct96.toAuxStruct302))).Y X)
    ((AuxStruct302.smul (10 * r : ℝ≥0) (AuxNs207.aux_sym_1960 (1 / 2)
      (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (aux_sym_2506 α.2).toAuxStruct96.toAuxStruct302))).Y X)
    ((AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (h_step_48988 α.2).toAuxStruct96.toAuxStruct302)).Y X)
  have h_step_9563 := dist_triangle ((AuxNs207.aux_sym_1960 (5 * r : ℝ≥0) (zmodNnrealDef r 0 J q' ϖ R)).Y X)
    ((AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (h_step_48988 α.2).toAuxStruct96.toAuxStruct302)).Y X)
    ((AuxStruct302.smul (r : ℝ≥0) (AuxStruct302.aux_decl_151 fun α : Unit × Fin (r + 1) => (J' α.2).toAuxStruct96.toAuxStruct302)).Y X)
  linarith

end aux_sym_10207.aux_sym_142.AuxNs1394
