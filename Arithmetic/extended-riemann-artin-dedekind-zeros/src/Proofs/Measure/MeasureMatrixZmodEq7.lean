module
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasureMatrixZmodEq12
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasurableMeasureIntegral104
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs55
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)

theorem sum_of_zmod_nnreal_lem_2 {σ Δ : Type} [Fintype σ] [DecidableEq σ] {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ α, aux_sym_9833.AuxNs5949 n (A α)) {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) {Y : aux_sym_1797 → Δ} (hY : Indep E Y) :
    aux_sym_6129 (aux_sym_9505 W (aux_sym_352 E Y)) (aux_sym_9833.Cone.aux_decl_413 S n A E) = ∑ α, aux_sym_9833.Cone.aux_sym_127 p n (A α) := by
  have h_step_42058 := (aux_iff_lem_1763 (E := fun α ω => E ω α)).1 hE
  have key := dist_finset_eq_lem_9 (Z := fun α ω => E ω α) (Z' := Y) h_step_42058.2 hY
    (fun α => (S.aux_lem_5543 (h_step_42058.1 α)).1.aux_lem_24856) (fun α x hx => (S.aux_lem_5543 (h_step_42058.1 α)).2 x hx)
    (x := fun α => aux_sym_9505 W fun ω => E ω α) (x' := fun α => aux_sym_9833.zmodPrimeNnrealDef_6 S n (A α) fun ω => E ω α)
    (fun α => Cone.gen (Or.inr (Or.inr rfl))) (fun α => aux_sym_9833.Cone.aux_sym_6999 S (hA α))
    (aux_sym_9660 hY.2.1) ((aux_lem_5172 Y).1.zero)
  have h_step_39879 : aux_sym_9505 W E = aux_sym_4518 Finset.univ fun α => aux_sym_9505 W fun ω => E ω α :=
    eq_of_finset_lem_384 (e := fun α ω => E ω α) hE Finset.univ fun ω ω' => by
      simp only [Finset.mem_univ, true_implies]
      exact funext_iff
  have hsum := key.2.2.1
  rw [aux_sym_4274, aux_eq_zero_lem_235, add_zero] at hsum
  rw [(aux_sym_9780 hY).1, h_step_39879, aux_sym_9833.Cone.aux_decl_413, hsum]
  exact Finset.sum_congr rfl fun α _ => aux_sym_9833.Cone.aux_eq_lem_10408 S (hA α) (h_step_42058.1 α)

end aux_sym_10207.AuxNs829.MeasureMatrixNs55
