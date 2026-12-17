module
public import Proofs.Measure.MeasureGaloisNumberField101
import Proofs.Measure.MeasureGaloisNumberFieldEq86
import Proofs.Measure.MeasureGaloisNumberFieldLe244
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurableMeasureFinsetLe2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6758
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs176

theorem eq_of_option_lem_50 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (ω : aux_sym_1797) :
    E.matrixSumDef_18 (matrixOptionDef_8 μ) r X none ω = E.aux_sym_81 r (X none) ω := by
  simp [AuxNs3964.matrixSumDef_18, matrixOptionDef_8, Fintype.sum_option]

theorem eq_of_option_lem_14 (E : AuxNs3964 L) {μ : Type} [Fintype μ] [DecidableEq μ] (r : ℕ) {q : Option μ → ℕ}
    (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (k : μ) (ω : aux_sym_1797) :
    E.matrixSumDef_18 (matrixOptionDef_8 μ) r X (some k) ω = E.aux_sym_81 r (X none) ω + E.aux_sym_81 r (X (some k)) ω := by
  simp [AuxNs3964.matrixSumDef_18, matrixOptionDef_8, Fintype.sum_option]

end MeasureGaloisNs176

open MeasureGaloisNs176

theorem top : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    ∃ W : Option (Fin F.M) → aux_sym_1797 → aux_sym_8728 E.w.D E.top, E.auxDef_4480 W ∧
      (∀ i, aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (W i) ω ≠ E.matrixSumDef_18 (matrixOptionDef_8 (Fin F.M)) (2 * F.r) F.aux_sym_1535 i ω) ≤
        E.sc.τ / 16) ∧
      ∀ j, aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) ω ≠ E.aux_sym_81 (2 * F.r) (W (some j)) ω) ≤
        E.sc.τ / 8 := by
  classical
  obtain ⟨c₁, h₁⟩ := AuxNs3630.aux_lem_232 (L := L)
  obtain ⟨c₂, h₂⟩ := aux_le_lem_6974 (L := L)
  obtain ⟨c₃, h₃⟩ := aux_le_lem_8171 (L := L)
  refine ⟨c₁ + c₂ + c₃, fun E hE F => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (by omega)
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (by omega)
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (by omega)
  obtain ⟨-, h_step_51285, -, -⟩ := h₂ E h_step_26162 F
  have h_step_7059 : ∀ i, E.AuxNs421 F.m (2 * F.r) (F.aux_sym_4692 i) := by
    intro i
    cases i with
    | none => exact h_step_51285 F.q (by simp)
    | some _ => exact h_step_51285 F.q₁ (by simp)
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have hr : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h1 : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
    have h2 := F.fld_90
    have hZ2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have h3 : (2 : ℝ) * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hZ2 (by linarith)
    push_cast
    linarith
  obtain ⟨-, -, -, h_step_97⟩ := aux_lem_6457 F
  obtain ⟨aux_sym_2741, hXs, h_step_24078⟩ := h₁ E h_step_20940 F.m (2 * F.r) F.aux_sym_4692 F.aux_sym_1535 hr h_step_7059 h_step_97
  obtain ⟨hW, hWr⟩ := AuxNs3630.sum_le_of_matrix_option_lem E (matrixOptionDef_8 (Fin F.M)) aux_sym_2741 (Or.inr rfl) hXs
  have key : ∀ i ω, E.aux_sym_81 (2 * F.r) (fun ω => ∑ j, matrixOptionDef_8 (Fin F.M) i j • aux_sym_2741 j ω) ω =
      E.matrixSumDef_18 (matrixOptionDef_8 (Fin F.M)) (2 * F.r) aux_sym_2741 i ω := fun i ω => congrFun (hWr (2 * F.r) hr i) ω
  have hτ : 0 ≤ E.sc.τ / 32 := (AuxNs325.aux_sym_9130 _).trans (h_step_24078 none)
  refine ⟨fun i ω => ∑ j, matrixOptionDef_8 (Fin F.M) i j • aux_sym_2741 j ω, hW, fun i => ?_, fun j => ?_⟩
  · beta_reduce
    simp only [key]
    cases i with
    | none =>
      simp only [eq_of_option_lem_50]
      linarith [h_step_24078 none]
    | some k =>
      simp only [eq_of_option_lem_14]
      refine (AuxNs325.aux_le_lem_2945 (B := fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 none) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_1535 none) ω)
        (C := fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 (some k)) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_1535 (some k)) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        push_neg at h1 h2
        exact h3 (by rw [h1, h2])
      · linarith [h_step_24078 none, h_step_24078 (some k)]
  · beta_reduce
    simp only [key, eq_of_option_lem_14]
    have hq₁ : F.q₁ * E.Υ ≤ F.q := by
      rw [F.q₁_eq]
      exact Nat.div_mul_le_self _ _
    have hU : AuxNs2909 (fun o => (F.X o, F.aux_sym_2741 j o)) := by
      let f : (aux_sym_8728 E.w.D F.q × (Fin F.M → aux_sym_8728 E.w.D F.q₁)) →+ (aux_sym_8728 E.w.D F.q × aux_sym_8728 E.w.D F.q₁) :=
        AddMonoidHom.prodMap (AddMonoidHom.id _) (Pi.evalAddMonoidHom (fun _ => aux_sym_8728 E.w.D F.q₁) j)
      have hs : Function.Surjective f := fun x => ⟨(x.1, fun _ => x.2), rfl⟩
      exact AuxNs2909.comp F.aux_sym_4795 (aux_lem_30302 f hs)
    have h_step_3873 := (h₃ E h_step_29921 (2 * F.r) F.q F.q₁ F.X (F.aux_sym_2741 j) hU hq₁).2
    have aux_sym_4104 : aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 none) ω ≠ E.aux_sym_81 (2 * F.r) F.X ω) ≤ E.sc.τ / 32 := h_step_24078 none
    have aux_sym_8842 : aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 (some j)) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω) ≤ E.sc.τ / 32 :=
      h_step_24078 (some j)
    have hC : aux_sym_297 (fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 none) ω ≠ E.aux_sym_81 (2 * F.r) F.X ω ∨
        E.aux_sym_81 (2 * F.r) (aux_sym_2741 (some j)) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω) ≤ E.sc.τ / 32 + E.sc.τ / 32 := by
      refine (AuxNs325.aux_le_lem_2945 (B := fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 none) ω ≠ E.aux_sym_81 (2 * F.r) F.X ω)
        (C := fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 (some j)) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω) ?_).trans ?_
      · intro ω h1 h2 h3
        rcases h3 with h3 | h3
        · exact h1 h3
        · exact h2 h3
      · linarith
    refine (AuxNs325.aux_le_lem_2945 (B := fun ω => E.aux_sym_81 (2 * F.r) (E.aux_sym_10502 F.X (F.aux_sym_2741 j)) ω ≠
        E.aux_sym_81 (2 * F.r) F.X ω + E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω)
        (C := fun ω => E.aux_sym_81 (2 * F.r) (aux_sym_2741 none) ω ≠ E.aux_sym_81 (2 * F.r) F.X ω ∨
          E.aux_sym_81 (2 * F.r) (aux_sym_2741 (some j)) ω ≠ E.aux_sym_81 (2 * F.r) (F.aux_sym_2741 j) ω) ?_).trans ?_
    · intro ω h1 h2 h3
      push_neg at h1 h2
      apply h3
      rw [h1, h2.1, h2.2]
    · linarith

end aux_sym_10207.AuxNs3964.AuxNs6758

end
