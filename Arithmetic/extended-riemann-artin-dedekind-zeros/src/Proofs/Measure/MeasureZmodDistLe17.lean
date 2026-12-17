module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureZmodLog4
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureZmodExpBijective
public import Proofs.Measure.MeasureZmodDistLe28
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureZmodDistEq5
public import Proofs.Measure.MeasureZmodDistEq4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1747

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_7357

theorem aux_le_lem_6875 {sc : AuxStruct286} (hT : auxDef_12108 sc) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733) (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ)) :
    1 / sc.T + 20 * aux_decl_302 sc 2 * aux_sym_2733 ≤ auxDef_10536 sc ^ 2 / 4 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have e2 : aux_decl_302 sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold aux_decl_302; norm_num
  have aux_sym_10146 : auxDef_10536 sc ^ 2 = sc.T ^ (-(2 / 27 : ℝ)) := by
    unfold auxDef_10536 aux_decl_302
    rw [← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  set a : ℝ := -(1 / 9 : ℝ) + 1 / 1000 with ha
  have hinv : 1 / sc.T ≤ sc.T ^ a := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num [ha])
  have hmul : aux_decl_302 sc 2 * aux_sym_2733 ≤ sc.T ^ a := by
    rw [e2, ha, Real.rpow_add aux_sym_4786]
    exact mul_le_mul_of_nonneg_left h_step_38455 (by positivity)
  have h_step_35297 : (84 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    have h5 : (84 : ℝ) ^ (30 : ℕ) ≤ sc.T :=
      le_trans (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10)
        (by norm_num : (60 : ℕ) ≤ 5000))) hT.1
    have h := Real.rpow_le_rpow (by positivity) h5 (by norm_num : (0 : ℝ) ≤ 1 / 30)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      show ((30 : ℕ) : ℝ) * (1 / 30) = 1 by norm_num, Real.rpow_one] at h
  have hb : sc.T ^ (1 / 30 : ℝ) ≤ sc.T ^ (-(2 / 27 : ℝ) - a) :=
    Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num [ha])
  have hsplit : sc.T ^ (-(2 / 27 : ℝ)) = sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) := by
    rw [← Real.rpow_add aux_sym_4786]; ring_nf
  have h_step_31216 : 0 ≤ sc.T ^ a := by positivity
  rw [aux_sym_10146, hsplit]
  have hk := mul_le_mul_of_nonneg_left (h_step_35297.trans hb) h_step_31216
  calc 1 / sc.T + 20 * aux_decl_302 sc 2 * aux_sym_2733 = 1 / sc.T + 20 * (aux_decl_302 sc 2 * aux_sym_2733) := by ring
    _ ≤ sc.T ^ a + 20 * sc.T ^ a := add_le_add hinv (mul_le_mul_of_nonneg_left                  hmul (by norm_num))
    _ = sc.T ^ a * 84 / 4 := by ring
    _ ≤ sc.T ^ a * sc.T ^ (-(2 / 27 : ℝ) - a) / 4 := div_le_div_of_nonneg_right                 hk (by norm_num)

end aux_sym_10207.aux_sym_7357.AuxNs1747

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem zmod_dist_le_of_nnreal_lem_7 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733)
    (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ)) {q D q' Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (D α)]
    [∀ α, NeZero (q' α)] [∀ α, NeZero (Q α)] {p p' : σ → ℕ → ℝ → ℝ≥0} {lo U δ δ' S Λ e₀ : ℝ}
    (hgp : ∀ α, integralNnrealFinsetDef sc.n (p α) (p α) ≤ aux_sym_2733 ^ 2) (h_step_33319 : ∀ α, integralNnrealFinsetDef sc.n (p' α) (p' α) ≤ aux_sym_2733 ^ 2)
    (hU : U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_51167 : ∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U)
    (h_step_11372 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ D α) (h_step_12366 : ∀ α, (D α : ℝ) * sc.T ^ 4 ≤ q α)
    (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T)
    (hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) ∧
        Nonempty (w.AuxNs3805 sc (Q α) (p' α)))
    (v : AuxStruct302 w (∀ α, ZMod (q α))) (aux_sym_6589 : AuxNs6750 sc p v lo U δ)
    (h_step_48820 : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {h_step_44609 : ∀ α, ZmodDistLogStruct2 w sc (D α) (p' α)} (h_step_24907 : ∀ α, ZmodNnrealStruct (h_step_44609 α))
    (hle : Le zmodDef_292 v (AuxStruct302.aux_decl_151 fun α => (h_step_44609 α).toAuxStruct302) (δ' * √(Fintype.card σ))) (aux_sym_3024 : AuxNs462 v S Λ e₀)
    {h_step_50171 : ∀ α, ZmodDistLogStruct2 w sc (q' α) (p α)} (h_step_35904 : ∀ α, ZmodNnrealStruct (h_step_50171 α)) :
    AuxNs6750 sc p (aux_decl_105 1 q' v) lo (U - 10 * Real.log sc.T) (δ + auxDef_10536 sc) ∧
      ∀ X : aux_sym_1797 → ∀ α, ZMod (q' α), AuxNs2909 X →
        dist ((aux_decl_105 1 q' v).Y X) ((AuxStruct302.aux_decl_151 fun α => (h_step_50171 α).toAuxStruct302).Y X) ^ 2 ≤
          (√(∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)) +
              ((δ' + auxDef_10536 sc) * √(Fintype.card σ) + e₀ +
                Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S)) ^ 2 -
            ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) + 20 * (δ + auxDef_10536 sc) * Fintype.card σ * aux_sym_2733 := by
  classical
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_2708 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have h_step_22689 : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h1 := h_step_11372 α
    have h2 := h_step_12366 α
    have h3 : (D α : ℝ) ≤ D α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2708
    linarith
  have h_step_13406 : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (p α)) := fun Q _ h1 h2 α => (hex Q h1 h2 α).1
  have hA1 : AuxNs6750 sc p (aux_decl_105 1 q' v) lo (U - 10 * Real.log sc.T) (δ + aux_decl_302 sc 2) :=
    log_of_zmod_card_lem hT hσ hU h_step_22689 h_step_51167 v h_step_13406 aux_sym_6589
  have h_step_17073 : aux_decl_302 sc 2 ≤ auxDef_10536 sc := by
    unfold auxDef_10536 aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hA2 : AuxNs6750 sc p (aux_decl_105 1 q' v) lo (U - 10 * Real.log sc.T) (δ + auxDef_10536 sc) := by
    intro Q' _ h1 h2 J
    exact aux_lem_29511 (hA1 Q' h1 h2 J) (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  refine ⟨hA2, fun X hX => ?_⟩
  have hn := AuxNs1747.card_sum_le_of_zmod_lem_7 hT hσ h_step_16038 h_step_38455 h_step_33319 h_step_11372 h_step_12366 v h_step_48820 h_step_24907 hle aux_sym_3024 hX
  have h_step_41736 : ∀ X : aux_sym_1797 → ∀ α, ZMod (q' α), AuxNs2909 X → aux_sym_2804 ((aux_decl_105 1 q' v).Y X) ≤ sc.T ^ (1 / 2 : ℝ) :=
    fun X hX => AuxNs1747.le_of_zmod_lem_26 v h_step_48820 hX
  have h_step_43537 : ∀ α, (q' α : ℝ) * sc.T ^ 10 ≤ Q α := fun α => by
    have h1 := h_step_22689 α
    have h2 := hQ α
    have h3 : (q' α : ℝ) ≤ q' α * sc.T ^ 4 := le_mul_of_one_le_right (Nat.cast_nonneg _) aux_sym_2708
    have h4 : (0 : ℝ) ≤ sc.T ^ 10 := by positivity
    nlinarith
  have h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by
    have := (hQl α).2
    linarith
  have h_step_17876 : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T :=
    fun α => ⟨(hQl α).1, by linarith [(hQl α).2]⟩
  have aux_sym_3377 : ∀ α, w.AuxNs3805 sc (Q α) (p α) := fun α => Classical.choice (hex Q hQ h_step_17876 α).1
  have hip := card_sum_le_of_zmod_lem hT hσ h_step_16038 h_step_38455 hgp hgp (aux_decl_105 1 q' v) hA1 h_step_41736 h_step_43537 hQl h_step_49029 aux_sym_3377 aux_sym_3377 h_step_35904 hX
  have hXs := (aux_iff_lem_1763 (E := fun α o => X o α)).1 hX
  have mZ : ∀ α, (h_step_50171 α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(h_step_50171 α).toAuxStruct302.fix _ (hXs.1 α), (h_step_50171 α).toAuxStruct302.mean _ (hXs.1 α)⟩
  have hZ2 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (h_step_50171 α).toAuxStruct302).Y X) ^ 2 = ∑ α, aux_sym_2804 ((h_step_50171 α).Y fun o => X o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 hXs.2 mZ mZ
  have h_step_23105 : ∀ α, aux_sym_2804 ((h_step_50171 α).Y fun o => X o α) ^ 2 ≤ integralNnrealFinsetDef sc.n (p α) (p α) + 1 / sc.T := fun α => by
    have h := (h_step_35904 α).aux_sym_9005 _ (hXs.1 α)
    rw [abs_le] at h
    linarith [h.2]
  have aux_sym_5944 : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (h_step_50171 α).toAuxStruct302).Y X) ^ 2 ≤
      ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) + Fintype.card σ * (1 / sc.T) := by
    rw [hZ2]
    refine (Finset.sum_le_sum fun α _ => h_step_23105 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_27145 := AuxNs1747.aux_le_lem_6875 hT h_step_16038 h_step_38455
  have aux_sym_6804 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hsq : √(Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt aux_sym_6804
  have h5 : Fintype.card σ * (1 / sc.T) + 20 * aux_decl_302 sc 2 * aux_sym_2733 * Fintype.card σ ≤
      auxDef_10536 sc ^ 2 / 4 * Fintype.card σ := by
    have := mul_le_mul_of_nonneg_right h_step_27145 aux_sym_6804
    linarith
  have hd := aux_sym_10020.dist_lem ((aux_decl_105 1 q' v).Y X) ((AuxStruct302.aux_decl_151 fun α => (h_step_50171 α).toAuxStruct302).Y X)
  have ha0 := aux_sym_6881 ((aux_decl_105 1 q' v).Y X)
  set a := aux_sym_2804 ((aux_decl_105 1 q' v).Y X) with ha
  set A' := √(∑ α, integralNnrealFinsetDef sc.n (p' α) (p' α)) with hA'
  set d₀ := (δ' + auxDef_10536 sc / 2) * √(Fintype.card σ : ℝ) + e₀ +
    Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S with hd₀
  set s := auxDef_10536 sc / 2 * √(Fintype.card σ : ℝ) with hs
  have hc0 : 0 ≤ auxDef_10536 sc := by unfold auxDef_10536 aux_decl_302; positivity
  have hs0 : 0 ≤ s := by positivity
  have h2 : a ^ 2 ≤ (A' + d₀) ^ 2 := pow_le_pow_left₀ ha0 hn 2
  have aux_sym_1012 : 0 ≤ A' + d₀ := ha0.trans hn
  have aux_sym_10106 : (A' + d₀) ^ 2 + s ^ 2 ≤ (A' + (d₀ + s)) ^ 2 := by nlinarith [mul_nonneg aux_sym_1012 hs0]
  have h7 : s ^ 2 = auxDef_10536 sc ^ 2 / 4 * Fintype.card σ := by rw [hs, mul_pow, hsq]; ring
  have h_step_21241 : (δ' + auxDef_10536 sc) * √(Fintype.card σ : ℝ) + e₀ + Λ * aux_sym_406 (Fintype.card σ * (sc.T ^ 4)⁻¹) S =
      d₀ + s := by rw [hd₀, hs]; ring
  rw [h_step_21241]
  rw [hd]
  linarith [h2, aux_sym_5944, hip, h5, aux_sym_10106, h7]

end aux_sym_10207.aux_sym_7357
