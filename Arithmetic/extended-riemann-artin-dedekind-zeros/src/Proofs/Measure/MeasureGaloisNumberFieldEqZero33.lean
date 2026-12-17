module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureIntegralFilterExists2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureZmodLog11
public import Proofs.Measure.MeasureFilterDistEqZero4
public import Proofs.Measure.MeasurableMeasureIntegrableDefs4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs548
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_eq_zero_lem_2 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r q : ℕ) [NeZero q] (t : ℝ) (X : aux_sym_1797 → aux_sym_8728 E.w.D q), 1 ≤ m → (r : ℝ) ≤ E.Z → 0 ≤ t →
      t ≤ E.g.β * E.Z → E.auxDef_6628 m r q → AuxNs2909 X →
      E.S.aux_sym_10069 (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) = 0 ∧
        dist (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) AuxNs423.o ≤ E.A * E.Z ^ 2 := by
  refine ⟨0, fun E _ m r q _ t X _ hr ht h_step_53964 _ hX => ⟨(E.S.aux_sym_195.dist_nnreal_eq_zero_lem _ 0).2.1, ?_⟩⟩
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have hloc : Loc (E.aux_sym_81 r X) := hX.1.aux_decl_1006 fun ω ω' h => by
    simp only [AuxNs3964.aux_sym_81, AuxNs305.AuxNs1686.algHomDef_175, h]
  have hH : H (E.aux_sym_81 r X) ≤ Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) :=
    aux_sym_4249.AuxNs1028.AuxNs1232.log_card_le_lem_12 hloc
  have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.pos
  have hcard : (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r)) : ℝ) = ((E.P : ℝ) ^ Fintype.card E.w.D) ^ r := by
    rw [show Fintype.card (aux_sym_8728 E.w.D (E.P ^ r)) = (E.P ^ r) ^ Fintype.card E.w.D by
      simp [aux_sym_8728, Fintype.card_fun, ZMod.card]]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm]
  have h_step_55398 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
    Real.log_le_log (pow_pos hP _) E.pow_le
  have h_step_38502 : 0 ≤ Real.log E.Z := Real.log_nonneg aux_sym_5944
  have h_step_37881 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have aux_sym_5417 : Real.log (Fintype.card (aux_sym_8728 E.w.D (E.P ^ r))) ≤ E.Z ^ 2 := by
    rw [hcard, Real.log_pow]
    calc (r : ℝ) * Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ E.Z * Real.log E.Z :=
          mul_le_mul hr h_step_55398 (Real.log_nonneg (one_le_pow₀ (by exact_mod_cast E.p.1.P.prop.one_lt.le)))
            (by linarith)
      _ ≤ E.Z * E.Z := mul_le_mul_of_nonneg_left h_step_37881 (by linarith)
      _ = E.Z ^ 2 := by ring
  have h1 : aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)) ^ 2 ≤ E.Z ^ 2 := by
    rw [aux_eq_lem_12804 hloc]
    exact hH.trans aux_sym_5417
  have h0 := aux_sym_6881 (aux_sym_9505 E.w.W (E.aux_sym_81 r X))
  have hn : aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)) ≤ E.Z := by nlinarith
  have hc' : aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)).aux_sym_2728 ≤ aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)) := by
    have h2 := aux_sym_6440.aux_eq_lem_10909 (by rw [aux_sym_3844.aux_sym_10508]; exact E.w.W.mass) (aux_sym_9505 E.w.W (E.aux_sym_81 r X))
    have h3 := aux_sym_6881 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)).aux_sym_2728
    nlinarith [sq_nonneg (aux_sym_9505 E.w.W (E.aux_sym_81 r X)).aux_sym_181]
  have htA : t ≤ (E.A : ℝ) := by
    simp only [AuxNs3964.A, Real.coe_toNNReal']
    exact h_step_53964.trans (le_max_left _ _)
  calc dist (E.S.aux_sym_344 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X))) AuxNs423.o
        = aux_sym_2804 (t.toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 r X)).aux_sym_2728 := E.S.aux_sym_195.dist_eq_lem_21 _
    _ = t * aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 r X)).aux_sym_2728 := by rw [aux_sym_6440.eq_of_nnreal_lem_268, aux_eq_lem_14871, Real.coe_toNNReal _ ht]
    _ ≤ t * E.Z ^ 2 := mul_le_mul_of_nonneg_left (hc'.trans (hn.trans (by nlinarith))) ht
    _ ≤ E.A * E.Z ^ 2 := mul_le_mul_of_nonneg_right htA (by positivity)

end aux_sym_10207.AuxNs3964.AuxNs548

end
