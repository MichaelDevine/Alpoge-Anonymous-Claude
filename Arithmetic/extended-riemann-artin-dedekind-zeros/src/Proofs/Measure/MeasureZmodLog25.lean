module

public import Proofs.Measure.MeasureZmodNnreal19
public import Proofs.Measure.MeasureZmodDistDefs
public import Proofs.Measure.MeasureZmodDistLe17

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

def sqrtDef_4 (sc : AuxStruct286) (G M aux_sym_2733 δ δ' e₀ Λ S : ℝ) : ℝ :=
  (Real.sqrt G + ((δ' + aux_sym_7357.auxDef_10536 sc) * Real.sqrt M + e₀ + Λ * aux_sym_406 (M * (sc.T ^ 4)⁻¹) S)) ^ 2 - G +
    20 * (δ + aux_sym_7357.auxDef_10536 sc) * M * aux_sym_2733

theorem zmod_log_le_lem_18 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] {P : σ → aux_sym_2427} {q q₂ q'' Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q₂ α)] [∀ α, NeZero (q'' α)] [∀ α, NeZero (Q α)]
    {R D o δ δ' S Λ e₀ aux_sym_4890 S₁ h_step_27043 aux_sym_2733 s : ℝ} (v : AuxStruct302 w (∀ α, ZMod (q α))),
    aux_sym_7357.auxDef_12108 sc → sc.e ≤ (sc.T ^ c)⁻¹ → AuxNs2680 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).AuxNs149 m k₀ k₁) → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ aux_sym_2733 → aux_sym_2733 ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α) ≤ aux_sym_2733 ^ 2) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    (∀ α, (q'' α : ℝ) * sc.T ^ 4 ≤ q₂ α) → (∀ α, (q₂ α : ℝ) * sc.T ^ 4 ≤ q α) →
    (∀ α, zc ≤ Real.log (q'' α)) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U - 10 * Real.log sc.T) →
    AuxNs243 v R D o → aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) v lo U δ →
    (∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (v.Y X) ≤ sc.T ^ (1 / 2 : ℝ)) →
    (∀ ζ : ∀ α, ZmodDistLogStruct2 w sc (q₂ α) (aux_sym_9581 h η P α), (∀ α, aux_sym_7357.ZmodNnrealStruct (ζ α)) →
      Le zmodDef_292 v (AuxStruct302.aux_decl_151 fun α => (ζ α).toAuxStruct302) (δ' * Real.sqrt (Fintype.card σ))) →
    AuxNs462 v S Λ e₀ →
    AuxStruct74 aux_sym_4890 S₁ h_step_27043 → 1 ≤ s → s ≤ S₁ → Real.log (∏ α, (q α : ℝ)) ≤ s ^ 2 →
    R + 20 * s * (1 + Real.log (s / h_step_27043)) + 2 ≤ S₁ → D ≤ aux_sym_4890 / 10 ^ 9 →
    ∃ st : AuxStruct23 w sc h η P q'' (D + 2 * S₁ ^ 6 * Real.log aux_sym_4890) (R + 20 * s * (1 + Real.log (s / h_step_27043)) + 2)
        (o + 5 * h_step_27043)
        (Real.sqrt (sqrtDef_4 sc (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α)) (Fintype.card σ) aux_sym_2733 δ δ'
          e₀ Λ S / Fintype.card σ)),
      st.y = aux_decl_105 1 q'' v ∧
        aux_sym_7357.AuxNs6750 sc (aux_sym_9581 h η P) st.y lo (U - 10 * Real.log sc.T) (δ + aux_sym_7357.auxDef_10536 sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc σ _ _ _ P q q₂ q'' Q _ _ _ _ R D o δ δ' S Λ e₀ aux_sym_4890 S₁ h_step_27043 aux_sym_2733 s v hT _hc hSup h_step_1921
    hσ h_step_43695 h_step_38455 hgp hU h_step_51167 h_step_35509 h_step_43962 aux_sym_1439 hQ hQl aux_sym_8683 h_step_46904 h_step_48820 hle aux_sym_3024 h_step_10213 hs1 hsS hH hRS h_step_48966
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg aux_sym_9572
  have aux_sym_2708 : 1 ≤ sc.T ^ 4 := one_le_pow₀ aux_sym_9572
  have hpos : ∀ (r : ℕ) [NeZero r], (0 : ℝ) < r := fun r _ => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne r))
  have h_step_2857 : ∀ (a b : ℕ) [NeZero a], (a : ℝ) * sc.T ^ 4 ≤ b → Real.log a ≤ Real.log b := fun a b _ hab =>
    Real.log_le_log (hpos a) (le_trans (le_mul_of_one_le_right (hpos a).le aux_sym_2708) hab)
  have h_step_15786 : ∀ α, Real.log (q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by
    have := h_step_2857 (q₂ α) (q α) (h_step_43962 α)
    linarith [h_step_51167 α]
  have h_step_41893 : ∀ α, Real.log (q'' α) ≤ U + 30 * Real.log sc.T := fun α =>
    le_trans (h_step_2857 (q'' α) (q₂ α) (h_step_35509 α)) (h_step_15786 α)
  have h_step_43736 : ∀ α, zc ≤ Real.log (q₂ α) := fun α => le_trans (aux_sym_1439 α) (h_step_2857 (q'' α) (q₂ α) (h_step_35509 α))
  have hcell : ∀ (α : σ) (r : ℕ) [NeZero r], zc ≤ Real.log r → Real.log r ≤ U + 30 * Real.log sc.T →
      ∃ ζ : ZmodDistLogStruct2 w sc r (aux_sym_9581 h η P α), aux_sym_7357.ZmodNnrealStruct ζ := fun α r _ h1 h2 =>
    (hSup (P α) (h_step_1921 α)).2 r h1 h2
  choose h_step_44609 h_step_24907 using fun α => hcell α (q₂ α) (h_step_43736 α) (h_step_15786 α)
  choose h_step_50171 h_step_35904 using fun α => hcell α (q'' α) (aux_sym_1439 α) (h_step_41893 α)
  have hex : ∀ (Q : σ → ℕ) [∀ α, NeZero (Q α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AuxNs3805 sc (Q α) (aux_sym_9581 h η P α)) ∧ Nonempty (w.AuxNs3805 sc (Q α) (aux_sym_9581 h η P α)) :=
    fun Q _ _ h_step_21208 α =>
      ⟨(hSup (P α) (h_step_1921 α)).1 (Q α) (h_step_21208 α).1 (h_step_21208 α).2, (hSup (P α) (h_step_1921 α)).1 (Q α) (h_step_21208 α).1 (h_step_21208 α).2⟩
  obtain ⟨h_step_41481, hdist⟩ := aux_sym_7357.zmod_dist_le_of_nnreal_lem_7 hT hσ h_step_43695 h_step_38455 (q := q) (D := q₂) (q' := q'') (Q := Q)
    (p := aux_sym_9581 h η P) (p' := aux_sym_9581 h η P) hgp hgp hU h_step_51167 h_step_35509 h_step_43962 hQ hQl hex v h_step_46904 h_step_48820 h_step_24907
    (hle h_step_44609 h_step_24907) aux_sym_3024 h_step_35904
  have h_step_26796 : 0 < S₁ := lt_of_lt_of_le (by norm_num) h_step_10213.fld_2679
  have h_step_4630 : 0 < h_step_27043 := lt_of_lt_of_le (one_div_pos.2 h_step_26796) h_step_10213.fld_1423
  have aux_sym_5417 : 0 ≤ Real.log (s / h_step_27043) :=
    Real.log_nonneg ((one_le_div h_step_4630).2 (le_trans h_step_10213.fld_2776 hs1))
  have h_step_31068 : R ≤ S₁ := by nlinarith
  have h_step_32952 := AuxNs207.log_of_zmod_nnreal_lem_5 h_step_10213 1 (by simpa using le_trans hs1 hsS) q'' hs1 hsS hH h_step_31068
    (by simpa using hRS) h_step_48966 aux_sym_8683
  refine ⟨{ ζ := h_step_50171, good := h_step_35904, y := aux_decl_105 1 q'' v, rat := ?_, aux_sym_3679 := ?_ }, rfl, h_step_41481⟩
  · convert h_step_32952 using 2 <;> first | rfl | (push_cast; ring)
  · intro X hX
    have hd := hdist X hX
    have hcR : (0 : ℝ) < Fintype.card σ := Nat.cast_pos.2 Fintype.card_pos
    have h_step_4308 : 0 ≤ sqrtDef_4 sc (∑ α, integralNnrealFinsetDef sc.n (aux_sym_9581 h η P α) (aux_sym_9581 h η P α)) (Fintype.card σ) aux_sym_2733 δ δ'
        e₀ Λ S := le_trans (sq_nonneg _) hd
    rw [← Real.sqrt_mul (div_nonneg h_step_4308 hcR.le), div_mul_cancel₀ _ hcR.ne']
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hd)

end aux_sym_10207.AuxNs200
