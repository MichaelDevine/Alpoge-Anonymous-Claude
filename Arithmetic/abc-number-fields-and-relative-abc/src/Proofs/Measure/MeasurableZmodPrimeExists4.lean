import Proofs.Measure.MeasureZmodPrime38
import Proofs.Measure.MeasurePrimeFilter9

section
open scoped NNReal
noncomputable section
namespace aux_sym_5167.E.AuxNs6906
open aux_sym_4249 aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l η' l' : ℝ} {G : aux_sym_6687 W j}
  [W.IsDense]

theorem zmod_indicator_exists_of_measurable_lem (O : AuxNs5555 D η l G) (h : aux_sym_1256.aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
    (h' : aux_sym_1256.aux_sym_5591 p η' l') {S : Set ℝ}
    (hS : MeasurableSet S) {x : aux_sym_6687 W (j + 1)}
    (hx : O.Lift l'.toNNReal (S.indicator fun _ => l'.toNNReal) x) :
    ∃ q, O.Lift (aux_sym_5292 η' l') (S.indicator (aux_sym_18 η' l')) q ∧ ∀ E₁ E₂, AuxNs2909 (aux_sym_352 E₁ E₂) →
      aux_sym_23 W (aux_sym_153 η' l') (aux_sym_312 p (aux_sym_1150 p) (aux_sym_5829 x (fun E => l'.toNNReal • G.up (j + 1) E) E₁ E₂)
              (6 : ZMod p)) =
        aux_sym_5829 q (fun E => aux_sym_5292 η' l' • G.up (j + 1) E) E₁ E₂ (6 : ZMod p) := by
  obtain ⟨h_step_12601, h_step_26546, hb⟩ := aux_sym_1256.AuxNs2796.aux_exists_lem_449 h'
  obtain ⟨g, hg⟩ := aux_sym_1256.AuxNs2796.aux_lem_29971 (j := j) h
  let K : AuxNs200.MeasurableClass := ⟨S, hS⟩
  have hu := AuxNs4096.AuxNs2763.aux_sym_5632 h hG hb hS hx hg
  obtain ⟨Φ, hΦ⟩ := AuxNs200.aux_lem_21994 (K := K) h hG h' hb hu
  have hq := hΦ.lift h hG h' hu
  refine ⟨_, hq, fun E₁ E₂ hE => ?_⟩
  have h_step_35869 := aux_sym_1256.AuxNs2796.aux_lem_33160 g zero_ne_one
  have base := hq.aux_lem_5479 h hG h_step_35869 _ (aux_sym_1256.AuxNs2796.aux_lem_9865 h) (6 : ZMod p)
    ((aux_sym_1256.AuxNs2796.zmod_eq_lem_169 6).trans
        ((mul_one _).symm.trans (congrArg _ aux_sym_1256.AuxNs2796.aux_sym_2273.symm)))
  have fix : aux_sym_34 (aux_sym_1256.AuxNs2796.aux_sym_7866 p j 0) (aux_decl_921 (aux_sym_1256.AuxNs2796.aux_sym_7866 p j 0) Φ) :=
      (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 Φ).1
  rw [hg.aux_lem_11381, hg.aux_eq_lem_5504, (aux_eq_lem_10563 (aux_sym_1256.AuxNs2796.aux_lem_10079 0).aux_sym_4795 fix).2, aux_sym_7494,
      ← hΦ.split h hG] at base
  obtain ⟨σ, hσ⟩ := aux_sym_1256.AuxNs2796.aux_lem_28708 h_step_35869 hE
  obtain rfl : aux_decl_574 σ (aux_sym_9634 (aux_sym_53 g 0)) = E₁ := funext fun ω => congrArg Prod.fst (congrFun hσ ω)
  obtain rfl : aux_decl_574 σ (aux_sym_9634 (aux_sym_53 g 1)) = E₂ := funext fun ω => congrArg Prod.snd (congrFun hσ ω)
  have move : ∀ {x : aux_sym_6687 W (j + 1)} (c : ℝ≥0), Eqv x → ∀ s : OnePoint (ZMod p),
      σ • aux_sym_5829 x (fun E => c • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s =
        aux_sym_5829 x (fun E => c • G.up (j + 1) E) (aux_decl_574 σ (aux_sym_9634 (aux_sym_53 g 0))) (aux_decl_574 σ (aux_sym_9634 (aux_sym_53 g 1))) s :=
                fun c hx s => by
    obtain ⟨u, u', -⟩ := aux_sym_3104.1 (aux_lem_14401 h_step_35869 s).1
    rw [aux_sym_5829, aux_sym_5795, hx σ _ u, (aux_sym_1256.AuxNs2796.of_nnreal_lem_113
        (aux_sym_1256.AuxNs2796.aux_lem_8198 h hG) c).eqv σ _ u']
    cases s <;> rfl
  rw [← move _ hq.aux_sym_2841.eqv, ← (hΦ.cut (hΦ.aux_sym_35 h hG)).trans base,
    eq_of_nnreal_lem_503 σ (hu.fix.aux_lem_32935 (aux_sym_1256.AuxNs2796.aux_lem_31127 zero_ne_one).aux_sym_4795.1), eq_of_zmod_lem_330]
  simp only [move _ hx.aux_sym_2841.eqv]

end aux_sym_5167.E.AuxNs6906
