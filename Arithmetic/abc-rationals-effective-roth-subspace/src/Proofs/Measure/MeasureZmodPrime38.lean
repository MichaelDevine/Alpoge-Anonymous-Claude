module

public import Proofs.General.AuxModule22
import Proofs.Measure.MeasureZmodPrime22

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j}

namespace AuxNs5555
variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
variable {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}
include h hG
theorem Lift.finsupp_lem_16 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (s) :
    AuxNs1563 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s) ∧
    O.aux_sym_8744 (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s) =
      O.Z.F γ (zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s) ⊞₂ ϱ • (O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)) := by
  obtain ⟨mem, aux_sym_8744⟩ := AuxNs1557.aux_eq_lem_14045 h hG hq g s
  exact ⟨mem, aux_sym_8744⟩
theorem Lift.of_zmod_finset_lem_17 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.aux_sym_8744 (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)) ⊞₂
        aux_sym_312 p C (fun v => O.Z.F γ (zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) v)) s :=
  (AuxNs1557.nnreal_card_mem_of_zmod_lem h hG hq g C s).2.trans (aux_sym_7494 _ _)
variable {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (C : Finset (OnePoint (ZMod p)))
include hE
theorem Lift.of_zmod_lem_119 (hq : O.Lift ϱ γ q) {Δ : Type} {Z : aux_sym_1797 → Δ} (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, aux_sym_34 Z (y v)) (s) :
    aux_sym_312 p C (fun v => aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ aux_sym_312 p C y s := by
  obtain ⟨σ, e₁, e₂, I, hI, off⟩ := AuxNs1557.eq_of_zmod_lem_167 hE aux_sym_5944
  have move := AuxNs1557.eq_of_zmod_lem_278 hq.aux_sym_2841.eqv (AuxNs1557.of_nnreal_lem_43 O h hG ϱ).aux_sym_2841.eqv hE σ
  refine MulAction.injective σ ?_
  simp only [aux_sym_5795, eq_of_zmod_lem_330, move, e₁, e₂]
  exact AuxNs1557.split h hG hq C (fun v aux_sym_6589 => ⟨I, ((hy v aux_sym_6589).smul σ).aux_sym_7447 hI, off⟩) s
theorem Lift.nnreal_card_lem_3 (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) := by
  obtain ⟨σ, e₁, e₂⟩ := AuxNs1557.aux_lem_28708 hE
  have hy := AuxNs1557.of_nnreal_lem_43 O h hG ϱ
  refine (integral_nnreal_le_of_zmod_lem h hq.aux_sym_8338 hq.aux_sym_2841.eqv hy.aux_sym_2841.eqv hq.aux_sym_3679 hy.aux_sym_3679 hE C s).2 (le_of_eq ?_) h3 hs
  rw [← AuxNs1557.aux_eq_lem_9803 σ, eq_of_zmod_lem_330]
  simp only [AuxNs1557.eq_of_zmod_lem_278 hq.aux_sym_2841.eqv hy.aux_sym_2841.eqv hE σ, e₁, e₂]
  rw [AuxNs1557.aux_lem_17049 h hG hq, (measure_integrable_eq_zero_of_finset_lem C).choose_spec.2.2 _ O.Z _ _ (AuxNs1557.aux_lem_21082 1) γ hq.aux_sym_8338, O.aux_decl_3 h hG]
theorem Lift.nnreal_of_exp_card_lem {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0} (hα : α ≤ 1)
    (hk : 2 * Real.exp (aux_sym_197 η) ≤ C.card * α) (s) :
    let aux_sym_10526 : ℝ≥0 → aux_sym_6687 W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • aux_sym_5829 (aux_sym_10526 α) (G.up (j + 1)) E₁ E₂ v
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 = C.card ^ 2 * aux_sym_2804 (x s) ^ 2 - 2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) +
      (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s) (aux_sym_5829 (aux_sym_10526 (α - (C.card : ℝ≥0)⁻¹)) (aux_sym_10526 (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * aux_sym_197 η) / C.card := by
  intro aux_sym_10526 c x
  obtain ⟨σ, e₁, e₂⟩ := AuxNs1557.aux_lem_28708 hE
  have eqv : ∀ α, Eqv (aux_sym_10526 α) := fun α g E u => by
    simp only [aux_sym_10526, aux_sym_5795, smul_comm g, AuxNs1557.aux_lem_1014 h hG g E u, hG'.aux_sym_2841.eqv g E u]
  have move : AuxNs1557.zmodDef_68 (fun E => c • aux_sym_10526 α E) (fun E => c • G.up (j + 1) E) 1 = fun v => σ • x v := funext fun v => by
    rw [smul_comm σ, AuxNs1557.eq_of_zmod_lem_278 (eqv α) (AuxNs1557.aux_lem_1014 h hG) hE σ, e₁, e₂]
    exact (aux_sym_7451 _ _ _).symm
  have last : ∀ a b, AuxNs1557.zmodDef_68 (aux_sym_10526 a) (aux_sym_10526 b) 1 s = σ • aux_sym_5829 (aux_sym_10526 a) (aux_sym_10526 b) E₁ E₂ s := fun a b => by
    rw [AuxNs1557.eq_of_zmod_lem_278 (eqv a) (eqv b) hE σ, e₁, e₂]
  have aux_sym_843 := AuxNs1557.nnreal_of_zmod_exp_lem_2 h hG hG' hα 1 C hk s
  dsimp only at aux_sym_843
  rwa [move, last, ← eq_of_zmod_lem_330, AuxNs1557.aux_eq_lem_9803, AuxNs1557.aux_eq_lem_9803, ← smul_comm σ, ← smul_comm σ, _root_.dist_smul,
    _root_.dist_smul] at aux_sym_843
set_option linter.unusedVariables false in
theorem Lift.of_card_lem_93 (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := aux_sym_5829 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) E₁ E₂
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η) := by
  intro Φ
  obtain ⟨σ, e₁, e₂⟩ := AuxNs1557.aux_lem_28708 hE
  rw [← dist_smul σ, smul_comm σ, eq_of_zmod_lem_330]
  simp only [Φ, AuxNs1557.eq_of_zmod_lem_278 hq.aux_sym_2841.eqv (AuxNs1557.of_nnreal_lem_43 O h hG _).aux_sym_2841.eqv hE σ, e₁, e₂]
  exact AuxNs1557.of_zmod_finset_lem_2 h hG hq 1 C s
end AuxNs5555

end aux_sym_4249.aux_sym_1256
