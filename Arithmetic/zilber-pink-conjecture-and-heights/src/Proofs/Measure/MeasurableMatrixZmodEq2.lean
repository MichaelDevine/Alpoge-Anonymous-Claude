module
public import Proofs.Measure.MeasureZmodPrime167
import Proofs.Measure.MeasurePrimeFilter22

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l η' l' : ℝ} {G : aux_sym_6687 W j}

private theorem aux_eq_lem_14205 {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q) (hy : Eqv y)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (σ : auxDef_4947) :
    aux_sym_5829 q y (aux_decl_574 σ E₁) (aux_decl_574 σ E₂) = fun s => σ • aux_sym_5829 q y E₁ E₂ s := by
  funext s
  rw [eq_comm, aux_sym_5829, aux_sym_5795, hq σ _ (aux_lem_14401 hE s).1.aux_decl_90, hy σ _ (aux_lem_14401 hE s).1.snd]
  cases s <;> rfl

theorem zmod_exists_of_measurable_indicator_lem_2 [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_1256.aux_sym_5591 p η l)
    (hG : aux_sym_8606 D η l j G) (h' : aux_sym_1256.aux_sym_5591 p η' l') {S : Set ℝ} (hS : MeasurableSet S)
    (hA : aux_sym_3054 η' l' ⊆ S) {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (aux_sym_5292 η' l') (aux_sym_18 η' l') q ∧ ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
      aux_sym_23 W (aux_sym_153 η' l')
              (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        aux_sym_5829 q (fun E => aux_sym_5292 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨g, hg⟩ := AuxNs2796.aux_lem_29971 (j := j) h
  obtain ⟨h_step_12601, h_step_26546, hb⟩ := AuxNs2796.aux_exists_lem_449 h'
  have hu := AuxNs2763.aux_sym_5632 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := AuxNs2763.aux_lem_21994 h hG h' hb hS hA hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have pl := AuxNs2796.aux_lem_33160 g zero_ne_one
  obtain ⟨σ, rfl, rfl⟩ := pl.aux_lem_2523 hE
  rw [aux_eq_lem_14205 hx.aux_sym_2841.eqv (AuxNs5555.of_nnreal_lem_43 h hG O _).aux_sym_2841.eqv pl, ← eq_of_zmod_lem_330,
    aux_eq_lem_14205 hq.aux_sym_2841.eqv (AuxNs5555.of_nnreal_lem_43 h hG O _).aux_sym_2841.eqv pl,
    ← eq_of_nnreal_lem_503 σ (hu.fix.aux_lem_32935 AuxNs2796.aux_lem_641.aux_decl_90.1), hΦ.cut (hΦ.aux_sym_35 h hG)]
  beta_reduce; congr 1
  rw [← hq.aux_lem_5479 h hG pl (AuxNs2796.matrixZmodPrimeDef_11 p j) (AuxNs2796.aux_lem_9865 h) ((6 : ZMod p) : OnePoint _)
    (by simp only [AuxNs2796.matrixZmodPrimeDef_11, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', AuxNs2796.aux_sym_2273, mul_one]
        exact AuxNs2796.zmod_eq_lem_169 6)]
  simp only [AuxNs3348.aux_eq_lem_3432, AuxNs2796.matrixZmodPrimeDef_11, Matrix.of_apply, Matrix.cons_val', one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    ← hg.zmod_eq_lem_38, ← hg.zmod_eq_lem_243]
  have aux_sym_3555 : auxDef_13770 (AuxNs2796.aux_sym_7866 p j 0) (aux_decl_921 (AuxNs2796.aux_sym_7866 p j 0) Φ) (AuxNs2796.aux_sym_7866 p j 0) = aux_decl_921 _ Φ :=
    (aux_eq_lem_10563 (AuxNs3348.aux_lem_19671 0) (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1).2
  rw [aux_sym_3555, aux_sym_7494]
  exact hΦ.split h hG

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
