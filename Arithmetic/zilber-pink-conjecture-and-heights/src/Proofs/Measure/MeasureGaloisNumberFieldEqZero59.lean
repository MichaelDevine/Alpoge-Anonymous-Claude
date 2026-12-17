module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Matrix.MatrixDetIdealLe5
public import Proofs.Measure.MeasureGaloisNumberFieldEq137
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasurableMeasureFinsetLe2
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.AuxNs795
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem eq_zero_of_exp_log_lem (w : AuxNs1686 L) (p : aux_sym_360 L) {T : ℝ} {N : ℕ} [NeZero N] {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925]
    [Fintype h_step_39495] (X : aux_sym_1797 → aux_sym_8728 w.D N) (T₀ : aux_sym_1797 → h_step_41925) (T₁ : aux_sym_1797 → h_step_39495) (h_step_1663 : AuxNs2909 fun o => (X o, T₀ o, T₁ o))
    (hN : (Fintype.card w.D : ℝ) * Real.log N ≤ T) (h_step_44881 : (Fintype.card h_step_41925 : ℝ) ≤ Real.exp T)
    (h_step_49748 : (Fintype.card h_step_39495 : ℝ) ≤ Real.exp T) (U : aux_sym_1797 → 𝓞 L) (hU : auxDef_10189 U T₁) :
    ∃ aux_sym_8534 : aux_sym_788, aux_sym_2804 (aux_sym_8534.top w.W) ^ 2 ≤ 3 * T ∧
      (w.res p).auxDef_6224 (aux_sym_8534.top w.W) ⊞₂ (w.res p).auxDef_6224 (aux_sym_8534.aux_sym_191 w.W) = 0 ∧
      ∀ u : 𝓞 L, AuxNs2909 (fun o => (w.auxDef_6287 1 X (fun o => u * U o) o, T₀ o)) ∧
        (w.res p).auxDef_6224 (aux_sym_9505 w.W T₁) ⊞₂ (w.res p).auxDef_6224 (aux_sym_9505 w.W fun o => (w.auxDef_6287 1 X (fun o => u * U o) o, T₀ o)) =
          (w.res p).auxDef_6224 (aux_sym_8534.top w.W) := by
  classical
  obtain ⟨aux_sym_8534, h_step_23733, -⟩ := AuxNs2909.aux_lem_17258 h_step_1663 (AuxNs325.aux_lem_29309 h_step_1663.1)
  have h_step_7190 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have aux_sym_4786 : 0 ≤ T := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hN1)) hN
  refine ⟨aux_sym_8534, ?_, ?_, ?_⟩
  · rw [aux_sym_788.Is.top h_step_23733, aux_eq_lem_12804 h_step_1663.1]
    refine (aux_sym_9833.log_card_le_lem_38 h_step_1663.1).trans ?_
    rcases Nat.eq_zero_or_pos (Fintype.card (aux_sym_8728 w.D N × h_step_41925 × h_step_39495)) with h0 | h0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      linarith only [aux_sym_4786]
    · have h_step_3918 : ((N : ℝ) ^ Fintype.card w.D) ≤ Real.exp T := by
        rw [← Real.exp_log (pow_pos h_step_7190 _), Real.log_pow]
        exact Real.exp_le_exp.2 hN
      have hc : (Fintype.card (aux_sym_8728 w.D N × h_step_41925 × h_step_39495) : ℝ) ≤ Real.exp (3 * T) := by
        rw [Fintype.card_prod, Fintype.card_prod, w.card_eq_lem_11]
        push_cast
        have aux_sym_7858 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
          rw [← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [aux_sym_7858]
        have h_step_48525 : (0 : ℝ) ≤ (Fintype.card h_step_39495 : ℝ) := by positivity
        exact mul_le_mul h_step_3918 (mul_le_mul h_step_44881 h_step_49748 h_step_48525 (Real.exp_pos T).le) (by positivity) (Real.exp_pos T).le
      calc Real.log (Fintype.card (aux_sym_8728 w.D N × h_step_41925 × h_step_39495)) ≤ Real.log (Real.exp (3 * T)) :=
            Real.log_le_log (by exact_mod_cast h0) hc
        _ = 3 * T := Real.log_exp _
  · show w.toAuxStruct6.auxDef_6224 p (aux_sym_8534.top w.W) ⊞₂ w.toAuxStruct6.auxDef_6224 p (aux_sym_8534.aux_sym_191 w.W) = 0
    rw [AuxNs6869.aux_eq_lem_7841, AuxNs6869.aux_eq_lem_8801, aux_sym_10020.aux_sym_7494]
    exact AuxNs2796.aux_eq_zero_lem_9 aux_sym_8534
  · intro u
    have hE : AuxNs2909 (aux_sym_352 (fun o => (X o, T₀ o)) T₁) :=
      aux_sym_1069.aux_lem_17925 h_step_1663 (Equiv.prodAssoc (aux_sym_8728 w.D N) h_step_41925 h_step_39495).symm
    obtain ⟨h_step_4308, aux_sym_9572, hind⟩ := aux_sym_3104.1 hE
    let f : h_step_39495 → 𝓞 L := fun t => if h : ∃ o, T₁ o = t then U h.choose else 0
    have hf : ∀ o, U o = f (T₁ o) := by
      intro o
      have h : ∃ o', T₁ o' = T₁ o := ⟨o, rfl⟩
      simp only [f, h, dite_true]
      exact hU o h.choose h.choose_spec.symm
    let e : h_step_39495 → (aux_sym_8728 w.D N × h_step_41925) ≃ (aux_sym_8728 w.D N × h_step_41925) := fun t =>
      (Equiv.addRight (zmodDef_268 (w.aux_decl_33 1) N (u * f t))).prodCongr (Equiv.refl h_step_41925)
    obtain ⟨h_step_21911, h_step_23325⟩ := Indep.aux_sym_4519 h_step_4308 hind e
    have hY : (fun o => (e (T₁ o)) (X o, T₀ o)) = fun o => (w.auxDef_6287 1 X (fun o => u * U o) o, T₀ o) := by
      funext o
      simp [e, AuxNs1686.auxDef_6287, auxDef_3892, hf o]
    rw [hY] at h_step_21911 h_step_23325
    refine ⟨h_step_21911, ?_⟩
    show w.toAuxStruct6.auxDef_6224 p (aux_sym_9505 w.W T₁) ⊞₂ w.toAuxStruct6.auxDef_6224 p (aux_sym_9505 w.W fun o => (w.auxDef_6287 1 X (fun o => u * U o) o, T₀ o)) =
      w.toAuxStruct6.auxDef_6224 p (aux_sym_8534.top w.W)
    rw [AuxNs6869.aux_eq_lem_6944 _ p aux_sym_9572.1, AuxNs6869.aux_eq_lem_6944 _ p h_step_21911.1, aux_sym_788.Is.top h_step_23733, AuxNs6869.aux_eq_lem_6944 _ p h_step_1663.1,
      ← (aux_sym_9780 (W := w.A.res p.1.P) h_step_23325.symm).1]
    apply aux_eq_lem_12077
    · intro o o' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨hX, h0, h1⟩ := h
      refine ⟨h1, ?_, h0⟩
      simp only [AuxNs1686.auxDef_6287, auxDef_3892, hf o, hf o', hX, h1]
    · intro o o' h
      simp only [aux_sym_352, Prod.mk.injEq] at h ⊢
      obtain ⟨h1, hX, h0⟩ := h
      refine ⟨?_, h0, h1⟩
      simp only [AuxNs1686.auxDef_6287, auxDef_3892, hf o, hf o', h1] at hX
      exact add_right_cancel hX

end aux_sym_9833.Field.AuxNs305.AuxNs795
