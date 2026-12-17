module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistLogEq6
public import Proofs.Measure.MeasureZmodLogLe3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_5838

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

private def nnrealDef_86 (f : ℝ≥0 → ℝ≥0) (P : aux_sym_2427) : aux_sym_2427 := fun j k => f (P j k)

private theorem eq_of_nnreal_lem_242 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : aux_sym_2427) (h η : ℝ) :
    (nnrealDef_86 f P).aux_sym_3831 h η = fun j μ => f (P.aux_sym_3831 h η j μ) := by
  funext j μ
  simp only [aux_sym_2427.aux_sym_3831, nnrealDef_86]; split_ifs <;> simp [hf]

private def nnrealDef_181 {σ : Type} (κ : ℝ≥0) (P : σ → aux_sym_2427) (α : σ) : aux_sym_2427 :=
  nnrealDef_86 (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem eq_of_nnreal_lem_443 {σ : Type} (κ : ℝ≥0) (P : σ → aux_sym_2427) (α : σ) (h η : ℝ) :
    (nnrealDef_179 κ P α).aux_sym_3831 h η = κ • (P α).aux_sym_3831 h η := by
  have e := eq_of_nnreal_lem_242 (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (nnrealDef_86 (fun x => κ * x) (P α)).aux_sym_3831 h η j μ = κ * (P α).aux_sym_3831 h η j μ
  rw [e]

private theorem nnreal_eq_lem_41 {σ : Type} (κ : ℝ≥0) (P : σ → aux_sym_2427) (α : σ) (h η : ℝ) :
    (nnrealDef_181 κ P α).aux_sym_3831 h η = (1 / 2 : ℝ≥0) • ((P α).aux_sym_3831 h η + (nnrealDef_179 κ P α).aux_sym_3831 h η) := by
  rw [eq_of_nnreal_lem_443]
  funext j μ
  simp only [nnrealDef_181, nnrealDef_86, aux_sym_2427.aux_sym_3831, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem of_nnreal_lem_449 {σ : Type} {κ : ℝ≥0} {P : σ → aux_sym_2427} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).AuxNs149 m k₀ k₁) (hκ : (nnrealDef_179 κ P α).AuxNs149 m k₀ k₁) : (nnrealDef_181 κ P α).AuxNs149 m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k aux_sym_8036 => hs j k fun h0 => aux_sym_8036 ?_⟩
  · simp only [nnrealDef_181, nnrealDef_86]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [nnrealDef_181, nnrealDef_86]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [nnrealDef_181, nnrealDef_86, hz j k hj]
  · simp [nnrealDef_181, nnrealDef_86, h0]

private theorem of_log_nnreal_lem_17 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : aux_sym_7357.auxDef_12108 sc)
    (aux_sym_2264 : w.AuxNs3805 sc Q a) (aux_sym_10635 : w.AuxNs3805 sc Q b) (aux_sym_5531 : w.AuxNs3805 sc Q mm) {h_step_49150 : ZmodDistLogStruct2 w sc q mm}
    (h_step_6966 : aux_sym_7357.ZmodNnrealStruct h_step_49150) {h_step_46274 : ZmodDistLogStruct2 w sc q a} {h_step_8617 : ZmodDistLogStruct2 w sc q b} (ha : aux_sym_7357.ZmodNnrealStruct h_step_46274)
    (hb' : aux_sym_7357.ZmodNnrealStruct h_step_8617) : aux_sym_7087 (AuxStruct302.smul c h_step_46274.toAuxStruct302) h_step_8617.toAuxStruct302 ((1 + c) * aux_sym_7357.aux_decl_302 sc 2) := by
  subst hm; subst hb
  exact aux_sym_10207.aux_sym_7357.of_log_nnreal_lem_8 c hQ h_step_49029 hT aux_sym_2264 aux_sym_10635 aux_sym_5531 h_step_6966 ha hb'

private theorem le_of_nnreal_lem_170 {sc : AuxStruct286} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * aux_sym_7357.aux_decl_302 sc k ≤ o₁ sc := by
  have aux_sym_4786 : 0 < sc.T := by linarith
  have he : 0 ≤ aux_sym_7357.aux_decl_302 sc k := by unfold aux_sym_7357.aux_decl_302; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * aux_sym_7357.aux_decl_302 sc k ≤ sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold aux_sym_7357.aux_decl_302; rw [Real.rpow_add aux_sym_4786]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def expDef_82 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem aux_lt_lem_50 (x : ℝ) : 0 < expDef_82 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem log_le_lem_31 (x : ℝ) : x ≤ Real.log (expDef_82 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast aux_lt_lem_50 x)]
  exact Nat.le_ceil _

private theorem log_le_lem_194 {x : ℝ} (hx : 0 ≤ x) : Real.log (expDef_82 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast aux_lt_lem_50 x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((expDef_82 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem aux_lem_23914 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → aux_sym_2427} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ h_step_27043 : ℝ}
    (κ : ℝ≥0),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → AuxNs207.AuxStruct74 S S₁ h_step_27043 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (nnrealDef_179 κ P α).AuxNs149 m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : AuxStruct23 w sc h η P q D R o ε,
      ∃ s' : AuxStruct23 w sc h η (nnrealDef_179 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + h_step_27043) (κ * o + h_step_27043)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) s.y lo U δ →
          aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η (nnrealDef_179 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ h_step_27043 κ hT _ hS hP aux_sym_1439 hz aux_sym_10234 hcz hr hR h_step_32146 hD h_step_51167
    hlo _ h_step_832 h_step_48330 h_step_41720 h_step_30688 _ s
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h_step_54981 : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have h_step_7959 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [h_step_51167 α]
  have h_step_50089 : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_10234) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have aux_sym_7333 : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (aux_sym_1386 α)) (by linarith))
  obtain ⟨aux_sym_6353, hQf⟩ : ∃ aux_sym_6353 : σ → ℕ, ∀ α, aux_sym_6353 α = expDef_82 (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (aux_sym_6353 α) := fun α => ⟨by rw [hQf]; exact (aux_lt_lem_50 _).ne'⟩
  have h_step_53901 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log aux_sym_4786]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ aux_sym_6353 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [aux_sym_1386 α]), h_step_53901]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ aux_sym_6353 α := by rw [hQf]; exact Nat.le_ceil _
  have h_step_18382 : ∀ α, lo ≤ Real.log (aux_sym_6353 α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (log_le_lem_31 (M α))
  have h_step_6071 : ∀ α, Real.log (aux_sym_6353 α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (log_le_lem_194 (aux_sym_7333 α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [h_step_51167 α]
    · rw [max_eq_left hle]; linarith
  have h_step_49029 : ∀ α, Real.log (aux_sym_6353 α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (h_step_6071 α).trans h_step_832
  choose ζ' hζ' using fun α => (hS _ (h_step_48330 α)).2 (q α) (aux_sym_1439 α) (h_step_7959 α)
  choose h_step_49150 h_step_6966 using fun α => (hS _ (of_nnreal_lem_449 (hP α) (h_step_48330 α))).2 (q α) (aux_sym_1439 α) (h_step_7959 α)
  have hcell : ∀ α, aux_sym_7087 (AuxStruct302.smul κ (s.ζ α).toAuxStruct302) (ζ' α).toAuxStruct302 ((1 + κ) * aux_sym_7357.aux_decl_302 sc 2) := fun α =>
    of_log_nnreal_lem_17 (eq_of_nnreal_lem_443 κ P α h η) (nnreal_eq_lem_41 κ P α h η) (hQ α) (h_step_49029 α) hT
      ((hS _ (hP α)).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)).some
      ((hS _ (h_step_48330 α)).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)).some
      ((hS _ (of_nnreal_lem_449 (hP α) (h_step_48330 α))).1 (aux_sym_6353 α) (h_step_18382 α) (h_step_6071 α)).some
      (h_step_6966 α) (s.good α) (hζ' α)
  have hpi := AuxNs207.aux_sym_7087.aux_decl_151 hcell
  have aux_sym_5187 : 0 ≤ (1 + (κ : ℝ)) * aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * aux_sym_7357.aux_decl_302 sc 2) ^ 2) =
      (1 + (κ : ℝ)) * aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq aux_sym_5187, mul_comm]
  have h_step_54397 := le_of_nnreal_lem_170 aux_sym_9572 h_step_30688 (k := 2) le_rfl
  have h_step_22583 : ∀ X : aux_sym_1797 → (∀ α, ZMod (q α)),
      ((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).smul κ).Y X = (AuxStruct302.aux_decl_151 fun α => AuxStruct302.smul κ (s.ζ α).toAuxStruct302).Y X :=
    fun X => aux_sym_4249.aux_sym_1256.aux_sym_670 κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact AuxNs207.aux_lem_31831 hr κ h_step_41720 (by linarith [hr.fld_2679])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.fld_1307]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := aux_sym_7087.smul κ s.aux_sym_3679 X hX
    have a2 := hpi X hX
    rw [hsq, ← h_step_22583 X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((AuxStruct302.aux_decl_151 fun α => (s.ζ α).toAuxStruct302).smul κ).Y X)
      ((AuxStruct302.aux_decl_151 fun α => (ζ' α).toAuxStruct302).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right h_step_54397 hs0
    nlinarith
  · intro δ hA
    have h1 := aux_sym_7357.of_zmod_log_lem_16 hT hcard h_step_832 κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : aux_sym_9581 h η (nnrealDef_179 κ P) = fun α => κ • aux_sym_9581 h η P α :=
      funext fun α => eq_of_nnreal_lem_443 κ P α h η
    have h_step_1806 := le_of_nnreal_lem_170 aux_sym_9572 h_step_30688 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact AuxNs207.aux_lem_29511 (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end aux_sym_10207.aux_sym_5838
