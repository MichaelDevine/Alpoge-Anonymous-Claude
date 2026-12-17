module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDistLe61
public import Proofs.Finset.NnrealFinsetListMem
public import Proofs.Metric.ZmodDistLogEq5
public import Proofs.Measure.MeasureDistLogEqZero
public import Proofs.Measure.MeasureZmodPrime68
public import Proofs.Measure.MeasurableMeasureIntegrableLe53

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1530

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

private theorem aux_le_lem_9314 (β : ℝ) (r : ℕ) (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89 aux_sym_3513
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private def nnrealDef_202 {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {a : ℕ → ℝ → ℝ≥0} (J : w.AuxNs3805 sc Q a) (c : ℝ≥0)
    (hc : c ≤ 1) : w.AuxNs3805 sc Q (fun m μ => c * a m μ) where
  Y X := c • J.Y X
  eqv := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).eqv
  mean := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).mean
  fix := (AuxStruct302.smul c J.toAuxStruct96.toAuxStruct302).fix
  approx X hX := w.of_nnreal_lem_461 (J.approx X hX) hc (by linarith [sc.aux_sym_5686, sc.aux_sym_10381])
  names X hX := by
    have hc' : (c : ℝ) ≤ 1 := by exact_mod_cast hc
    refine AuxNs26.AuxNs6603.mono sc.ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
    rw [aux_sym_279.eq_of_nnreal_lem_449, w.eq_of_zmod_nnreal_lem_55 P J.aux_sym_3831 c hE.1, aux_sym_10020.dist_eq_of_nnreal_lem]
    exact (mul_le_of_le_one_left dist_nonneg hc').trans (hP E hE)
  aux_sym_3831 := J.aux_sym_3831.smul c
  le_one m μ := (mul_le_of_le_one_left (by positivity) hc).trans (J.le_one m μ)
  supp m μ h := J.supp m μ fun h0 => h (by rw [h0, mul_zero])
  hat := J.hat
  log_fld_15 := J.log_fld_15

private theorem aux_lem_32208 {sc : AuxStruct286} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ}
    [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc Q (st α))
    (X : aux_sym_1797 → aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => Q) (hX : AuxNs2909 X) :
    (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)).Y X =
      (AuxStruct302.aux_decl_151 fun x : aux_sym_4585 Φ β r =>
        (nnrealDef_202 (J x.1) (nnrealDef_89 β r x.2) (aux_le_lem_9314 β r x.2)).toAuxStruct96.toAuxStruct302).Y X := by
  classical
  have h_step_27892 : ∀ x : aux_sym_4585 Φ β r, AuxNs2909 fun o => X o x := fun x => of_zmod_lem_169 (X := fun x o => X o x) hX x
  have hind : AuxNs2970 fun (x : aux_sym_4585 Φ β r) (o : aux_sym_1797) => X o x := (aux_iff_lem_1763.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 hind
    (x := fun x : aux_sym_4585 Φ β r => nnrealDef_89 β r x.2 • (J x.1).Y fun o => X o x) fun x =>
      ⟨aux_lem_17726 ((nnrealDef_202 (J x.1) (nnrealDef_89 β r x.2) (aux_le_lem_9314 β r x.2)).mean _ (h_step_27892 x)),
        (nnrealDef_202 (J x.1) (nnrealDef_89 β r x.2) (aux_le_lem_9314 β r x.2)).fix _ (h_step_27892 x)⟩
  show aux_sym_4518 Finset.univ (fun l => nnrealDef_89 β r l • aux_sym_4518 Finset.univ fun α => (J α).Y fun o => X o (α, l)) =
    aux_sym_4518 Finset.univ fun x : aux_sym_4585 Φ β r => nnrealDef_89 β r x.2 • (J x.1).Y fun o => X o x
  rw [finset_eq_lem_45 hK _ hmem]
  simp only [eq_of_nnreal_finset_lem_15]

theorem sqrt_card_of_log_lem {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc) {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}
    {Q : ℕ} [NeZero Q] {st : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AuxNs3805 sc Q (st α))
    (hM : (Fintype.card (aux_sym_4585 Φ β r) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_49029 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    {S : ℝ} (hS : Fintype.card (aux_sym_4585 Φ β r) * Real.log Q ≤ S) :
    AuxNs462 (aux_decl_291 (β := β) (AuxStruct302.aux_decl_151 fun α => (J α).toAuxStruct96.toAuxStruct302)) S 8
      (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
  classical
  have hS' : ∑ _x : aux_sym_4585 Φ β r, Real.log ((fun _ : aux_sym_4585 Φ β r => Q) _x) ≤ S := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; exact hS
  have aux_sym_3024 := aux_sym_7357.card_of_log_nnreal_lem_13 hT hM (Q := fun _ : aux_sym_4585 Φ β r => Q) (fun _ => h_step_49029)
    (fun x : aux_sym_4585 Φ β r => nnrealDef_202 (J x.1) (nnrealDef_89 β r x.2) (aux_le_lem_9314 β r x.2)) hS'
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  rw [aux_lem_32208 J X hX, aux_lem_32208 J X' hX']
  exact aux_sym_3024 X X' hX hX' τ h_step_31128 hτ1 hpr

end aux_sym_10207.AuxNs200.AuxNs1530
