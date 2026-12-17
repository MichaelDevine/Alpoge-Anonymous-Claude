module

public import Proofs.Measure.MeasureZmodExp8
public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Metric.ZmodDistNnrealEq3
public import Proofs.General.ExpLogSqrtLe18
public import Proofs.Measure.MeasureDistSqrt2
public import Proofs.Measure.MeasureDistNnrealLe5
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe61

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs5084

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

theorem aux_eq_lem_9321 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {y y' : AuxStruct302 w Γ} (h : ∀ X, y.Y X = y'.Y X) : y = y' := by
  obtain ⟨Y, _, _, _⟩ := y
  obtain ⟨Y', _, _, _⟩ := y'
  obtain rfl : Y = Y' := funext h
  rfl

theorem sqrt_card_of_log_lem_8 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {σ Pl h_step_43816 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl]
    [DecidableEq Pl] {e : aux_sym_6449 Pl h_step_43816 σ} {q : σ → ℕ} [∀ α, NeZero (q α)] (hT : aux_sym_7357.auxDef_12108 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {v : ℤ} (aux_sym_6589 : 0 ≤ v)
    (h_step_508 : ∀ π, v * q (e.lo π) ≤ q (e.up π)) {Q₀ : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    (h_step_38679 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α) (h_step_183 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc (Q₀ α) (st α)) (y : AuxStruct302 w (Box q)) {d : ℝ}
    (h : Le zmodDef_292 (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302) y d) :
    Le zmodDef_292 (aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302))
      (e.auxDef_15 v y) (d + aux_sym_7357.aux_decl_302 sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  set P : AuxStruct302 w (Box q) := nnreal_aux 1 (e.aux_sym_6877 v) aux_sym_256 with hP
  set u : AuxStruct302 w (Box q) := aux_sym_254 (e.aux_sym_4519 v) (e.aux_lem_9120 v) y with hu
  have aux_sym_9303 : e.auxDef_15 v y = add u P := aux_eq_lem_9321 fun X => by
    change u.Y X ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => e.aux_sym_6877 v (X o)) =
      u.Y X ⊞₂ ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => e.aux_sym_6877 v (X o)))
    rw [aux_eq_lem_4669]
  have hL2 : e.auxDef_15 v y = add P u := by
    rw [aux_sym_9303]
    exact aux_eq_lem_9321 fun X => aux_sym_7494 _ _
  have h1 := aux_lem_278 (aux_lem_28672 (aux_lem_17874 h (e.aux_sym_4519 (q := Q₀) v)) (e.aux_lem_9120 (q := q) v)) P
  rw [← aux_sym_9303] at h1
  have h2 := aux_lem_278 (aux_lem_17874 (card_of_nnreal_lem e aux_sym_6589 h_step_508 h_step_38679 J) (e.aux_sym_4519 (q := Q₀) v)) u
  rw [← hL2] at h2
  have h3 := aux_lem_6171 h1 h2
  set τ' : ℝ := ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) with hτ'
  have hcard : ((Finset.univ.filter fun p : Box Q₀ × Box q => zmodDef_292 p.1 p.2 ≠
      (e.aux_sym_4519 v).symm (zmodDef_289 e v (e.aux_sym_4519 v ((e.aux_sym_4519 v).symm
        (zmodDef_292 (e.aux_sym_4519 v p.1) (e.aux_sym_4519 v p.2)))) p.2)).card : ℝ) ≤
      τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by
    have hsub : (Finset.univ.filter fun p : Box Q₀ × Box q => zmodDef_292 p.1 p.2 ≠
        (e.aux_sym_4519 v).symm (zmodDef_289 e v (e.aux_sym_4519 v ((e.aux_sym_4519 v).symm
          (zmodDef_292 (e.aux_sym_4519 v p.1) (e.aux_sym_4519 v p.2)))) p.2)) ⊆
        Finset.univ.biUnion fun π => Finset.univ.filter fun p : Box Q₀ × Box q =>
          Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
      by_contra hno
      push Not at hno
      apply hp
      rw [Equiv.apply_symm_apply, ← aux_eq_lem_11309 e v p.1 p.2 hno, Equiv.symm_apply_apply]
    calc ((Finset.univ.filter fun p : Box Q₀ × Box q => zmodDef_292 p.1 p.2 ≠
        (e.aux_sym_4519 v).symm (zmodDef_289 e v (e.aux_sym_4519 v ((e.aux_sym_4519 v).symm
          (zmodDef_292 (e.aux_sym_4519 v p.1) (e.aux_sym_4519 v p.2)))) p.2)).card : ℝ)
        ≤ ∑ π, ((Finset.univ.filter fun p : Box Q₀ × Box q =>
            Q₀ (e.lo π) ≤ (p.1 (e.lo π)).val + (p.2 (e.lo π)).val).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) * (Fintype.card (Box Q₀) * Fintype.card (Box q)) :=
          Finset.sum_le_sum fun π _ => card_lem_12 (e.lo π)
      _ = τ' * (Fintype.card (Box Q₀) * Fintype.card (Box q)) := by rw [hτ', Finset.sum_mul]
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := le_trans (by norm_num) sc.aux_sym_5686
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h5 : Function.Injective e.up := fun π π' h5 => by
      have aux_sym_10106 := e.injective h5
      simp only [Sum.inl.injEq, Prod.mk.injEq] at aux_sym_10106
      exact aux_sym_10106.1
    exact_mod_cast Fintype.card_le_of_injective _ h5
  have h_step_31128 : 0 ≤ τ' := Finset.sum_nonneg fun π _ => by positivity
  have h_step_46548 : τ' ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := by
    have h5 : ∀ π, (q (e.lo π) : ℝ) / Q₀ (e.lo π) ≤ (sc.T ^ 10)⁻¹ := fun π => by
      have hQ : (0 : ℝ) < Q₀ (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      rw [div_le_iff₀ hQ, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact h_step_38679 (e.lo π)
    calc τ' ≤ ∑ h_step_23829 : Pl, (sc.T ^ 10)⁻¹ := Finset.sum_le_sum fun π _ => h5 π
      _ = Fintype.card Pl * (sc.T ^ 10)⁻¹ := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ Fintype.card σ * (sc.T ^ 10)⁻¹ := mul_le_mul_of_nonneg_right hPl (by positivity)
  have hτ1 : τ' ≤ 1 := by
    have h5 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ 10 := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (10 : ℝ) := Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
        _ = sc.T ^ 10 := by norm_cast
    have aux_sym_10106 : (Fintype.card σ : ℝ) * (sc.T ^ 10)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by positivity)]
      linarith
    linarith
  set S : ℝ := ∑ α, Real.log (Q₀ α) with h_step_38171
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun α _ => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _))
  have hS : S ≤ Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by
    calc S ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => h_step_183 α
      _ = Fintype.card σ * sc.T ^ (1 / 1000 : ℝ) := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hM := aux_lem_29905 (e.aux_lem_9120 (q := Q₀) v) (aux_sym_7357.card_of_log_nnreal_lem_13 hT hσ h_step_183 J le_rfl)
  refine aux_lem_29511 (of_finset_card_lem_15 (act' := fun a d => zmodDef_292 a d) h3
    (fun d => (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q₀ α))).bijective) h_step_31128 hτ1 (by convert hcard) hM) ?_
  exact sqrt_le_lem_79 hT.1 sc.aux_sym_1729.le hT.2.2 sc.aux_sym_3445.le sc.fld_2523 hσ h_step_31128 h_step_46548 hS0 hS

end aux_sym_10207.aux_sym_5838.AuxNs5084
