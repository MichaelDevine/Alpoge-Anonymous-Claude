module

public import Proofs.Measure.MeasureZmodPrime167

import Proofs.Measure.MeasurePrimeFilterEq13
import Proofs.Measure.MeasureSubmoduleLinIndepEq2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}
  [W.IsDense]

theorem AuxNs5555.zmod_exists_of_measurable_indicator_lem (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
    {S : Set ℝ} (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S) {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) :
    ∃ q, O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q ∧ ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
      aux_sym_23 W (aux_sym_153 η l)
              (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l.toNNReal • G.up (j + 1) E) E₁ E₂) (6 : ZMod p)) =
        aux_sym_5829 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_step_12601, h_step_26546, hb⟩ := AuxNs2796.aux_exists_lem_449 h
  obtain ⟨g, hg⟩ := AuxNs2796.aux_lem_29971 (j := j) h
  have hu := AuxNs2796.aux_sym_5632 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := AuxNs2796.aux_lem_21994 h hG hb hS hA hu
  have hq := hΦ.lift h hG hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h₀ := AuxNs2796.aux_lem_33160 g (a := 0) (b := 1) (by decide)
  obtain ⟨σ, rfl, rfl⟩ := AuxNs2909.aux_lem_2523 h₀ hE
  have hG' := (AuxNs2796.aux_lem_8198 h hG).eqv.smul
  have hF : aux_sym_34 (AuxNs2796.aux_sym_7866 p j 0) (aux_decl_921 (AuxNs2796.aux_sym_7866 p j 0) Φ) :=
    AuxNs355.aux_sym_5184 ((aux_lem_5172 _).1.aux_sym_571 (aux_lem_5172 _).2) Φ
  have hl := hq.aux_lem_5479 h hG h₀ _ (AuxNs2796.aux_lem_9865 h) (6 : ZMod p)
    (show aux_sym_1611 p 0 (AuxNs2796.aux_sym_3836 j (6 : ZMod p)) = 6 * aux_sym_1611 p 0 1 by
      rw [AuxNs2796.aux_sym_2273, mul_one]; exact AuxNs2796.zmod_eq_lem_169 6)
  rw [← AuxNs1557.eq_of_zmod_lem_278 hq.aux_sym_2841.eqv (hG' _) h₀, ← hl, hg.aux_lem_11381, hg.aux_eq_lem_5504,
    (aux_eq_lem_10563 (aux_sym_3104.1 (aux_sym_3104.1 AuxNs2796.aux_lem_641).1).1 hF).2]
  rw [show aux_sym_5829 x _ (aux_decl_574 σ _) (aux_decl_574 σ _) = fun v => σ • aux_sym_5829 x _ _ _ v from
    funext fun v => (AuxNs1557.eq_of_zmod_lem_278 hx.aux_sym_2841.eqv (hG' _) h₀ σ v).symm, ← eq_of_zmod_lem_330,
    ← eq_of_nnreal_lem_503 _ (aux_sym_34.aux_lem_32935 hu.fix (aux_sym_3104.1 AuxNs2796.aux_lem_641).1.1),
    hΦ.cut (hΦ.aux_sym_35 h hG), aux_sym_10020.aux_sym_7494, ← hΦ.split h hG]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
