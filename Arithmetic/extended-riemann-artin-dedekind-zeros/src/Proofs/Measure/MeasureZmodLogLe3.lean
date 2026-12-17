module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureLogNnrealLe9
public import Proofs.Measure.MeasureZmodDistEq
public import Proofs.Measure.MeasureZmodLog10
public import Proofs.Measure.MeasurableMeasureIntegrableLe46

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.MeasurableMeasureNs90

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

private theorem zmod_log_le_lem_22 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    auxDef_12108 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    0 ≤ lo → lo + (c + 30) * Real.log sc.T ≤ U → ∀ (y : AuxStruct302 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc q' (fun m μ => min (p α m μ) θ), ZmodNnrealStruct ζ) →
    AuxNs6750 sc p y lo U δ →
    AuxNs6750 sc (fun α m μ => p α m μ - θ) (aux_sym_1960 θ y) lo (U - 10 * Real.log sc.T) (δ + 2 * aux_decl_302 sc 4 + 2 * aux_decl_302 sc 1) := by
  obtain ⟨c₀, hc₀⟩ := log_nnreal_le_lem_20
  refine ⟨c₀, ?_⟩
  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ h_step_54627 hlo y hex hcell h
  intro Q _ hQ hQl J'
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_8187 : ∀ α, (1 : ℝ) ≤ Q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
  have aux_sym_1386 : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    have := Nat.pos_of_ne_zero (NeZero.ne (q α)); exact_mod_cast this
  have aux_sym_3024 := fun α => log_le_lem_687 (c₀ := c₀) hT.1 h_step_54627 hlo
    (Nat.pos_of_ne_zero (NeZero.ne (Q α))) (hQl α).2
  choose q' Q₀ h_step_53183 hdvd h_step_2634 h_step_32681 h_step_1847 h_step_53135 h_step_40536 using aux_sym_3024
  have h_step_44045 : ∀ α, (Q α : ℝ) ≤ Q₀ α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_8187 α]) (one_le_pow₀ aux_sym_9572)) (h_step_53135 α)
  have h_step_44558 : ∀ α, (1 : ℝ) ≤ Q₀ α := fun α => (h_step_8187 α).trans (h_step_44045 α)
  haveI : ∀ α, NeZero (q' α) := fun α => ⟨Nat.pos_iff_ne_zero.1 (h_step_53183 α)⟩
  haveI : ∀ α, NeZero (Q₀ α) := fun α => ⟨by have := h_step_44558 α; intro h0; rw [h0] at this; norm_num at this⟩
  set aux_sym_4014 : σ → ℕ := fun α => ⌈(Q₀ α : ℝ) * sc.T ^ 10⌉₊ with h_step_40447
  have hQb := fun α => log_le_lem_67 (h_step_44558 α) aux_sym_9572 10
  have h_step_23638 : ∀ α, (1 : ℝ) ≤ aux_sym_4014 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_step_44558 α) (one_le_pow₀ aux_sym_9572)) (hQb α).1
  haveI : ∀ α, NeZero (aux_sym_4014 α) := fun α => ⟨by have := h_step_23638 α; intro h0; rw [h0] at this; norm_num at this⟩
  set aux_sym_6486 : σ → ℕ := fun α => ⌈(aux_sym_4014 α : ℝ) * sc.T ^ 10⌉₊ with h_step_24236
  have h_step_21208 := fun α => log_le_lem_67 (h_step_23638 α) aux_sym_9572 10
  have h_step_36739 : ∀ α, (1 : ℝ) ≤ aux_sym_6486 α := fun α =>
    le_trans (one_le_mul_of_one_le_of_one_le (h_step_23638 α) (one_le_pow₀ aux_sym_9572)) (h_step_21208 α).1
  haveI : ∀ α, NeZero (aux_sym_6486 α) := fun α => ⟨by have := h_step_36739 α; intro h0; rw [h0] at this; norm_num at this⟩
  have h_step_6634 : ∀ α, lo ≤ Real.log (Q α) := fun α => (hQl α).1
  have h_step_4010 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α =>
    (h_step_6634 α).trans (Real.log_le_log (by linarith [h_step_8187 α]) (h_step_44045 α))
  have h_step_51494 : ∀ α, (Q₀ α : ℝ) ≤ aux_sym_4014 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_44558 α]) (one_le_pow₀ aux_sym_9572)) (hQb α).1
  have h_step_32440 : ∀ α, (aux_sym_4014 α : ℝ) ≤ aux_sym_6486 α := fun α =>
    le_trans (le_mul_of_one_le_right (by linarith [h_step_23638 α]) (one_le_pow₀ aux_sym_9572)) (h_step_21208 α).1
  have h_step_39413 : ∀ α, lo ≤ Real.log (aux_sym_4014 α) := fun α =>
    (h_step_4010 α).trans (Real.log_le_log (by linarith [h_step_44558 α]) (h_step_51494 α))
  have h_step_49379 : ∀ α, lo ≤ Real.log (aux_sym_6486 α) := fun α =>
    (h_step_39413 α).trans (Real.log_le_log (by linarith [h_step_23638 α]) (h_step_32440 α))
  have aux_sym_9303 : (1 : ℝ) ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le aux_sym_4786]
    refine le_trans (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (le_trans ?_ hT.1)
    exact le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h_step_15378 : lo + 1 ≤ U + 30 * Real.log sc.T := by
    have := mul_nonneg (Nat.cast_nonneg c₀ : (0 : ℝ) ≤ c₀) hL
    nlinarith
  have h_step_8843 : ∀ α, Real.log (aux_sym_4014 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (hQb α).2; have := h_step_40536 α; push_cast at *; linarith
  have h_step_43969 : ∀ α, Real.log (aux_sym_6486 α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := (h_step_21208 α).2; have := (hQb α).2; have := h_step_40536 α; push_cast at *; linarith
  have h_step_3981 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α := hQ
  have h_step_35091 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (h_step_3981 α).trans (h_step_44045 α)
  have h_step_49968 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ aux_sym_4014 α := fun α => (h_step_35091 α).trans (h_step_51494 α)
  have h_step_52781 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ aux_sym_6486 α := fun α => (h_step_49968 α).trans (h_step_32440 α)
  have e0 := hex Q₀ h_step_35091 (fun α => ⟨h_step_4010 α, by linarith [h_step_40536 α]⟩)
  have aux_sym_8738 := hex aux_sym_4014 h_step_49968 (fun α => ⟨h_step_39413 α, h_step_8843 α⟩)
  have e2 := hex aux_sym_6486 h_step_52781 (fun α => ⟨h_step_49379 α, h_step_43969 α⟩)
  have J₀ : ∀ α, w.AuxNs3805 sc (Q₀ α) (p α) := fun α => Classical.choice (e0 α).1
  have J₀' : ∀ α, w.AuxNs3805 sc (Q₀ α) (fun m μ => p α m μ - θ) := fun α => Classical.choice (e0 α).2.2.1
  have h_step_51077 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [h_step_40536 α]
  have h_step_26491 : ∀ α, aux_sym_7087 (aux_sym_1960 θ (J₀ α).toAuxStruct96.toAuxStruct302) (J₀' α).toAuxStruct96.toAuxStruct302 (aux_decl_302 sc 4) := fun α => by
    obtain ⟨h_step_2587, -, h_step_23532⟩ := eq_of_log_nnreal_lem_2 hT (h_step_51077 α) (Classical.choice (e0 α).2.2.2)
    exact hc₀ hT hθ (hdvd α) (h_step_1847 α) (by push_cast; exact (hQb α).1) (by linarith [h_step_8843 α])
      (aux_sym_8738 α).1 (aux_sym_8738 α).2.1 (aux_sym_8738 α).2.2.1 (hcell (q' α) (h_step_2634 α) (by linarith [h_step_32681 α, h_step_15378]) α)
      (Q₂ := aux_sym_6486 α) (by push_cast; exact (h_step_21208 α).1) (by linarith [h_step_43969 α]) (e2 α).1 (e2 α).2.1
      (aux_sym_8738 α).2.2.2 ⟨h_step_2587, h_step_23532⟩ (e0 α).2.1 (J₀ α) (J₀' α)
  have aux_sym_7858 : 0 ≤ aux_decl_302 sc 4 := Real.rpow_nonneg (le_of_lt aux_sym_4786) _
  have h₀ := aux_lem_9056 (of_nnreal_lem_453 (h Q₀ h_step_35091 (fun α => ⟨h_step_4010 α, by linarith [h_step_40536 α]⟩) J₀) θ)
    (card_of_nnreal_lem_6 aux_sym_7858 J₀ J₀' h_step_26491)
  have h₀' : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J₀' α).toAuxStruct96.toAuxStruct302) (aux_sym_1960 θ y)
      ((δ + 2 * aux_decl_302 sc 4) * √(Fintype.card σ)) := aux_lem_29511 h₀ (le_of_eq (by ring))
  have hq4 : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by norm_num)) (by linarith [aux_sym_1386 α])) (h_step_3981 α)
  refine aux_lem_29511 (aux_lem_32676 hT hσ (aux_sym_1960 θ y) h_step_51077 J₀' h₀' hq4 h_step_53135 J') (le_of_eq ?_)
  ring

theorem of_zmod_log_lem_16 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (c : ℝ≥0) (y : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)))
    (h : AuxNs6750 sc p y lo U δ) :
    AuxNs6750 sc (fun α => c • p α) (AuxStruct302.smul c y) lo U (c * δ + (1 + c) * aux_decl_302 sc 1) := by
  intro Q _ hQ hQl J'
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_5417 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have J : ∀ α, w.AuxNs3805 sc (Q α) (p α) := fun α =>
    Classical.choice (hex Q hQ (fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩) α)
  have h1 := aux_lem_6993 (h Q hQ hQl J) c
  have h2 := aux_lem_9056 h1 (of_nnreal_lem_118 c J J')
  refine aux_lem_29511 h2 ?_
  have hs := aux_le_lem_2583 hT
  have hc : (0 : ℝ) ≤ c := c.2
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.aux_sym_1729) (by linarith))]
  have key : 2 * ((1 + (c : ℝ)) * (10 * √(sc.e * sc.T))) ≤ (1 + c) * aux_decl_302 sc 1 := by nlinarith [Real.sqrt_nonneg (sc.e * sc.T)]
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem of_zmod_nnreal_lem_27 {Θ : Type} [Fintype Θ] (ρ : ℝ≥0) (φ : (∀ α, ZMod (q α)) → Θ)
    (y : AuxStruct302 w (∀ α, ZMod (q α))) (h : AuxNs6750 sc p y lo U δ) : AuxNs6750 sc p (nnreal_aux ρ φ y) lo U δ := by
  intro Q _ hQ hQl J
  have h1 := aux_lem_278 (h Q hQ hQl J) (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w (∀ α, ZMod (q α))))
  refine ⟨h1.1, fun A X h_step_34477 => ?_⟩
  have h2 := h1.2 A X h_step_34477
  simpa [AuxNs207.add, AuxStruct302.auxDef_12680, nnreal_aux, AuxNs207.aux_sym_256, aux_sym_10020.aux_sym_3680] using h2

theorem of_zmod_log_lem_10 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) {p' : σ → ℕ → ℝ → ℝ≥0} {δ' : ℝ}
    (y y' : AuxStruct302 w (∀ α, ZMod (q α)))
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (p' α)))
    (h : AuxNs6750 sc p y lo U δ) (h' : AuxNs6750 sc p' y' lo U δ') :
    AuxNs6750 sc (p + p') (add y y') lo U (δ + δ' + aux_decl_302 sc 1) := by
  intro Q _ hQ hQl aux_sym_2506
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_5417 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have h_step_17876 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have J : ∀ α, w.AuxNs3805 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_step_17876 α).1
  have J' : ∀ α, w.AuxNs3805 sc (Q α) (p' α) := fun α => Classical.choice (hex Q hQ h_step_17876 α).2
  have h1 := aux_lem_398 (h Q hQ hQl J) (h' Q hQ hQl J')
  have h2 := aux_lem_9056 h1 (card_of_nnreal_lem_2 J J' aux_sym_2506)
  refine aux_lem_29511 h2 ?_
  have hs := aux_le_lem_2583 hT
  have hq : (0 : ℝ) ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (mul_nonneg (le_of_lt sc.aux_sym_1729) (by linarith))]
  have key : 2 * (30 * √(sc.e * sc.T)) ≤ aux_decl_302 sc 1 := by linarith
  nlinarith [mul_le_mul_of_nonneg_right key hq]

theorem zmod_log_le_lem_6 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ]
    {q : σ → ℕ} [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ} {θ : ℝ≥0},
    auxDef_12108 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → θ ≤ 1 →
    lo + (c + 30) * Real.log sc.T ≤ U → ((c : ℝ) + 30) * Real.log sc.T ≤ U → ∀ (y : AuxStruct302 w (∀ α, ZMod (q α))),
    (∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ)))) →
    (∀ (q' : ℕ) [NeZero q'], lo ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc q' (fun m μ => min (p α m μ) θ), ZmodNnrealStruct ζ) →
    AuxNs6750 sc p y lo U δ →
    AuxNs6750 sc (fun α m μ => p α m μ - θ) (aux_sym_1960 θ y) lo (U - 10 * Real.log sc.T) (δ + 3 * aux_decl_302 sc 4) := by
  obtain ⟨c, hc⟩ := zmod_log_le_lem_22
  refine ⟨c, ?_⟩

  intro w sc σ _ _ q _ p lo U δ θ hT hσ hU hθ hlo hcU y hex hcell h
  have hL : 0 ≤ Real.log sc.T := Real.log_nonneg (le_trans (one_le_pow₀ (by norm_num)) hT.1)
  have h_step_50089 : lo ≤ max lo 0 := le_max_left _ _
  have h0 : 0 ≤ max lo 0 := le_max_right _ _
  have h_step_10132 : max lo 0 + (c + 30) * Real.log sc.T ≤ U := by
    rcases max_cases lo 0 with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> linarith
  have hex' : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => min (p α m μ) θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (fun m μ => p α m μ - θ)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) ((1 / 2 : ℝ≥0) • (p α + fun m μ => min (p α m μ) θ))) :=
    fun Q _ hQ hQl => hex Q hQ fun α => ⟨h_step_50089.trans (hQl α).1, (hQl α).2⟩
  have h_step_20036 : ∀ (q' : ℕ) [NeZero q'], max lo 0 ≤ Real.log q' → Real.log q' ≤ U + 30 * Real.log sc.T →
      ∀ α, ∃ ζ : ZmodDistLogStruct2 w sc q' (fun m μ => min (p α m μ) θ), ZmodNnrealStruct ζ :=
    fun q' _ h1 h2 => hcell q' (h_step_50089.trans h1) h2
  have h' : AuxNs6750 sc p y (max lo 0) U δ :=
    fun Q _ hQ hQl J => h Q hQ (fun α => ⟨h_step_50089.trans (hQl α).1, (hQl α).2⟩) J
  intro Q _ hQ hQl J'
  have h_step_17876 : ∀ α, max lo 0 ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T := fun α => by
    have h_step_8187 : (1 : ℝ) ≤ Q α := by
      have := Nat.pos_of_ne_zero (NeZero.ne (Q α)); exact_mod_cast this
    exact ⟨max_le (hQl α).1 (Real.log_nonneg h_step_8187), (hQl α).2⟩
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_17156 : (16 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (16 : ℝ) ≤ 10 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hx : (2 : ℝ) ≤ sc.T ^ (26 / 81 : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h4 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 < 2 ^ 4 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (le_of_lt aux_sym_4786) _) (by norm_num)
    have h5 : (sc.T ^ (26 / 81 : ℝ)) ^ 4 = sc.T ^ (104 / 81 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt aux_sym_4786)]; norm_num
    have aux_sym_10106 : sc.T ≤ sc.T ^ (104 / 81 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (show (1 : ℝ) ≤ 104 / 81 by norm_num)
      simpa using this
    rw [h5] at h4
    linarith
  have h_step_24143 : 2 * aux_decl_302 sc 1 ≤ aux_decl_302 sc 4 := by
    have hsplit : aux_decl_302 sc 4 = aux_decl_302 sc 1 * sc.T ^ (26 / 81 : ℝ) := by
      unfold aux_decl_302
      rw [← Real.rpow_add aux_sym_4786]; norm_num
    have he : 0 ≤ aux_decl_302 sc 1 := Real.rpow_nonneg (le_of_lt aux_sym_4786) _
    rw [hsplit]; nlinarith
  refine aux_lem_29511 (hc hT hσ hU hθ h0 h_step_10132 y hex' h_step_20036 h' Q hQ h_step_17876 J') ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end aux_sym_10207.aux_sym_7357
