module

public import Proofs.Measure.MeasureZmodLog4
public import Proofs.General.AuxModule151
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureZmodDistLe4
public import Proofs.Measure.MeasureNnrealFinset6

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

theorem card_sum_le_of_zmod_lem (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {g : σ → ℕ → ℝ → ℝ≥0} {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733) (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, integralNnrealFinsetDef sc.n (p α) (p α) ≤ aux_sym_2733 ^ 2) (hgg : ∀ α, integralNnrealFinsetDef sc.n (g α) (g α) ≤ aux_sym_2733 ^ 2)
    (y : AuxStruct302 w (∀ α, ZMod (q α))) (h : AuxNs6750 sc p y lo U δ)
    (hy : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ))
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_52896 : ∀ α, w.AuxNs3805 sc (Q α) (p α)) (h_step_10514 : ∀ α, w.AuxNs3805 sc (Q α) (g α))
    {ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (g α)} (hζ : ∀ α, ZmodNnrealStruct (ζ α)) {X : aux_sym_1797 → ∀ α, ZMod (q α)} (hX : AuxNs2909 X) :
    ∑ α, integralNnrealFinsetDef sc.n (p α) (g α) - 10 * (δ + auxDef_10536 sc) * Fintype.card σ * aux_sym_2733 ≤
      aux_sym_6129 (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) := by
  classical
  have hle := h Q hQ hQl h_step_52896
  have key := card_sum_le_of_zmod_lem_8 hT hσ h_step_16038 h_step_38455 hgp hgg h_step_52896 y hy hle hQ h_step_49029 h_step_10514 hζ hX
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have he : aux_decl_302 sc 1 ≤ auxDef_10536 sc := by
    unfold auxDef_10536 aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have hc0 : 0 ≤ auxDef_10536 sc := by
    unfold auxDef_10536 aux_decl_302
    exact Real.rpow_nonneg (by linarith) _
  have aux_sym_7719 : aux_decl_302 sc 1 ≤ 10 * auxDef_10536 sc * aux_sym_2733 := by nlinarith
  have hcard : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have h2 : aux_decl_302 sc 1 * Fintype.card σ ≤ 10 * auxDef_10536 sc * aux_sym_2733 * Fintype.card σ :=
    mul_le_mul_of_nonneg_right aux_sym_7719 hcard
  nlinarith

theorem card_sum_of_zmod_lem_2 (hT : auxDef_12108 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {aux_sym_2733 : ℝ} (h_step_16038 : 1 ≤ aux_sym_2733) (h_step_38455 : aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ))
    (hgp : ∀ α, integralNnrealFinsetDef sc.n (p α) (p α) ≤ aux_sym_2733 ^ 2)
    (y : AuxStruct302 w (∀ α, ZMod (q α))) (h : AuxNs6750 sc p y lo U δ)
    (hy : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) {e₀ : ℝ} (he₀ : 0 ≤ e₀) (h_step_22552 : e₀ ≤ sc.T ^ (1 / 4 : ℝ))
    (hn : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X →
      aux_sym_2804 (y.Y X) ≤ √(∑ α, integralNnrealFinsetDef sc.n (p α) (p α)) + e₀)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (hQl : ∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U) (h_step_49029 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_52896 : ∀ α, w.AuxNs3805 sc (Q α) (p α)) {ζ : ∀ α, ZmodDistLogStruct2 w sc (q α) (p α)} (hζ : ∀ α, ZmodNnrealStruct (ζ α)) :
    aux_sym_7087 y (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302)
      √(2 * e₀ * √(∑ α, integralNnrealFinsetDef sc.n (p α) (p α)) + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + auxDef_10536 sc) * Fintype.card σ * aux_sym_2733) := by
  classical
  intro X hX
  have hip := card_sum_le_of_zmod_lem hT hσ h_step_16038 h_step_38455 hgp hgp y h hy hQ hQl h_step_49029 h_step_52896 h_step_52896 hζ hX
  have h_step_18364 := (aux_iff_lem_1763 (E := fun α ω => X ω α)).1 hX
  have mZ : ∀ α, (ζ α).Y (fun o => X o α) ∈ auxDef_11741 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (h_step_18364.1 α), (ζ α).mean _ (h_step_18364.1 α)⟩
  have P : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ^ 2 =
      ∑ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← aux_sym_2604]
    simp only [← aux_sym_2604]
    exact aux_sym_7504.finset_sum_eq_lem_75 h_step_18364.2 mZ mZ
  have aux_sym_805 : ∀ α, aux_sym_2804 ((ζ α).Y fun o => X o α) ^ 2 ≤ integralNnrealFinsetDef sc.n (p α) (p α) + 1 / sc.T :=
    fun α => by linarith [(abs_le.1 ((hζ α).aux_sym_9005 _ (h_step_18364.1 α))).2]
  have hsum : aux_sym_2804 ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ^ 2 ≤
      ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) + Fintype.card σ / sc.T := by
    rw [P]
    refine (Finset.sum_le_sum fun α _ => aux_sym_805 α).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have h_step_41509 : 0 ≤ ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  set G := ∑ α, integralNnrealFinsetDef sc.n (p α) (p α) with hG
  have hs : √G ^ 2 = G := Real.sq_sqrt h_step_41509
  have hs0 : 0 ≤ √G := Real.sqrt_nonneg G
  have hny := hn X hX
  have hy0 := aux_sym_6881 (y.Y X)
  have h_step_55645 : aux_sym_2804 (y.Y X) ^ 2 ≤ G + 2 * e₀ * √G + e₀ ^ 2 := by nlinarith
  have hd := dist_lem (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X)
  have aux_sym_5488 : dist (y.Y X) ((AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302).Y X) ^ 2 ≤
      2 * e₀ * √G + e₀ ^ 2 + Fintype.card σ / sc.T +
        20 * (δ + auxDef_10536 sc) * Fintype.card σ * aux_sym_2733 := by
    rw [hd]
    linarith
  exact (le_abs_self _).trans (Real.abs_le_sqrt aux_sym_5488)

end aux_sym_10207.aux_sym_7357
