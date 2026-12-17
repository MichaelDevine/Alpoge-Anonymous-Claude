module

public import Proofs.General.AuxModule158

import Proofs.Measure.MeasureZmodPrime159

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_34 (smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_34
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

namespace AuxNs5555

variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)

variable {ϱ h_step_25787 : ℝ≥0} {γ γ' : ℝ → ℝ≥0} {q q' : aux_sym_6687 W (j + 1)}

include h hG

theorem Lift.finsupp_lem_16 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (s) :
    AuxNs1563 G g (Finsupp.single 0 (ϱ : ℝ) + Finsupp.single 1 (ϱ : ℝ))
      (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s) ∧
    O.aux_sym_8744 (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) s) =
      O.Z.F γ (zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) s) ⊞₂
        ϱ • (O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)) :=
  AuxNs1557.aux_eq_lem_14045 h hG hq g s

theorem Lift.of_zmod_finset_lem_17 (hq : O.Lift ϱ γ q) (g : aux_sym_2902 p j) (C : Finset (OnePoint (ZMod p))) (s) :
    O.aux_sym_8744 (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1))) s) =
      ((C.card : ℝ≥0) * ϱ) • (O.G' (aux_sym_53 g 0) ⊞₂ O.G' (aux_sym_53 g 1)) ⊞₂
        aux_sym_312 p C (fun v => O.Z.F γ (zmodDef_303 p (zmodDef_53 (aux_sym_53 g 0)) (zmodDef_53 (aux_sym_53 g 1)) v)) s := by
  rw [aux_sym_7494]
  exact (AuxNs1557.nnreal_card_mem_of_zmod_lem h hG hq g C s).2

variable {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
  (C : Finset (OnePoint (ZMod p)))

include hE

private theorem aux_lem_9743 (hq : O.Lift ϱ γ q) {σ : auxDef_4947} (h1 : aux_decl_574 σ E₁ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0))
    (h2 : aux_decl_574 σ E₂ = aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1)) (v) :
    σ • aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v =
      AuxNs1557.zmodDef_68 q (fun E => ϱ • G.up (j + 1) E) 1 v := by
  rw [AuxNs1557.eq_of_zmod_lem_278 hq.aux_sym_2841.eqv (of_nnreal_lem_43 h hG O ϱ).aux_sym_2841.eqv hE σ v, h1, h2]

theorem Lift.of_zmod_lem_119 (hq : O.Lift ϱ γ q) {Δ : Type} {Z : aux_sym_1797 → Δ}
    (aux_sym_5944 : Indep (aux_sym_352 E₁ E₂) Z)
    (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ C, aux_sym_34 Z (y v)) (s) :
    aux_sym_312 p C (fun v => aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂ v ⊞₂ y v) s =
      aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂ aux_sym_312 p C y s := by
  obtain ⟨σ, h1, h2, I, hI, h_step_9325⟩ := AuxNs1557.eq_of_zmod_lem_167 hE aux_sym_5944
  have hoff : ∀ v ∈ C, AuxNs4587 p j (σ • y v) := fun v aux_sym_6589 =>
    ⟨I, aux_sym_34.aux_sym_7447 (aux_sym_34.smul (hy v aux_sym_6589) σ) hI, h_step_9325⟩
  apply MulAction.injective σ
  dsimp only
  rw [eq_of_zmod_lem_330, aux_sym_5795, eq_of_zmod_lem_330, eq_of_zmod_lem_330]
  simp only [aux_sym_5795, aux_lem_9743 h hG hE hq h1 h2]
  exact AuxNs1557.split h hG hq C hoff s

theorem Lift.nnreal_card_lem_3 (hq : O.Lift ϱ γ q) (h3 : 3 ≤ C.card) {s} (hs : s ∉ C) :
    aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s)
      (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂
        zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
    ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q (fun E => ϱ • G.up (j + 1) E) E₁ E₂) s ⊞₂
      t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) := by
  have hy := of_nnreal_lem_43 h hG O ϱ
  refine (integral_nnreal_le_of_zmod_lem h hq.aux_sym_8338 hq.aux_sym_2841.eqv hy.aux_sym_2841.eqv hq.aux_sym_3679 hy.aux_sym_3679 hE C s).2 (le_of_eq ?_) h3 hs
  obtain ⟨σ, h1, h2⟩ := AuxNs1557.aux_lem_28708 hE
  have hc := (measure_integrable_eq_zero_of_finset_lem C).choose_spec.2.2 _ O.Z _ _
    (AuxNs1557.aux_lem_21082 (1 : aux_sym_2902 p j)) γ hq.aux_sym_8338 s
  rw [aux_decl_3 O h hG] at hc
  rw [← AuxNs1557.aux_eq_lem_9803 σ, eq_of_zmod_lem_330, funext (aux_lem_9743 h hG hE hq h1 h2),
    AuxNs1557.aux_lem_17049 h hG hq 1 C s]
  congr 1
  exact hc.symm

theorem Lift.nnreal_of_exp_card_lem {G' : aux_sym_6687 W (j + 1)} (hG' : O.Lift 1 (aux_sym_6937 η l) G') {α : ℝ≥0}
    (hα : α ≤ 1)
    (hk : 2 * Real.exp (aux_sym_197 η) ≤ C.card * α) (s) :
    let aux_sym_10526 : ℝ≥0 → aux_sym_6687 W (j + 1) := fun α E => (1 - α) • G.up (j + 1) E ⊞₂ α • G' E
    let c : ℝ≥0 := (lo η l).toNNReal
    let x := fun v => c • aux_sym_5829 (aux_sym_10526 α) (G.up (j + 1)) E₁ E₂ v
    aux_sym_2804 (aux_sym_312 p C x s) ^ 2 =
      C.card ^ 2 * aux_sym_2804 (x s) ^ 2 - 2 * C.card * α * lo η l * (aux_sym_231 η l - lo η l) +
      (aux_sym_231 η l ^ 2 - lo η l ^ 2) ∧
    dist (aux_sym_312 p C x s) ((C.card : ℝ≥0) • x s) ^ 2 = aux_sym_231 η l ^ 2 - lo η l ^ 2 ∧
    dist (((C.card : ℝ≥0) * c)⁻¹ • aux_sym_312 p C x s)
      (aux_sym_5829 (aux_sym_10526 (α - (C.card : ℝ≥0)⁻¹)) (aux_sym_10526 (C.card : ℝ≥0)⁻¹) E₁ E₂ s) ≤
      η * √(2 * aux_sym_197 η) / C.card := by
  intro aux_sym_10526 c x
  obtain ⟨σ, h1, h2⟩ := AuxNs1557.aux_lem_28708 (j := j) hE
  have aux_sym_9197 : (C.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ <| by
    contrapose! hk
    simp [Nat.lt_one_iff.1 (by exact_mod_cast hk), Real.exp_pos]
  have h_step_37178 := (of_nnreal_lem_43 h hG O c).aux_sym_2841.eqv
  have eA := ((AuxNs1557.of_nnreal_lem_427 h hG hG' hα).smul h hG c).aux_sym_2841.eqv
  have hx : ∀ v, σ • x v = AuxNs1557.zmodDef_68 (fun E => c • AuxNs1557.aux_sym_10526 G G' α E)
      (fun E => c • G.up (j + 1) E) 1 v := fun v => by
    change σ • x v = aux_sym_5829 _ _ (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 0)) (aux_sym_9634 (aux_sym_53 (1 : aux_sym_2902 p j) 1)) v
    rw [← h1, ← h2, ← AuxNs1557.eq_of_zmod_lem_278 eA h_step_37178 hE σ v]
    congr 1
    induction v using OnePoint.rec <;> simp [x, aux_sym_5829, aux_sym_7451, aux_sym_10526]
  have hH : σ • aux_sym_312 p C x s = aux_sym_312 p C (AuxNs1557.zmodDef_68 (fun E => c • AuxNs1557.aux_sym_10526 G G' α E)
      (fun E => c • G.up (j + 1) E) 1) s := by rw [eq_of_zmod_lem_330, funext hx]
  obtain ⟨aux_sym_10896, aux_sym_8738, aux_sym_4538⟩ := AuxNs1557.nnreal_of_zmod_exp_lem_2 h hG hG' hα 1 C hk s
  refine ⟨?_, ?_, ?_⟩
  · rw [← AuxNs1557.aux_eq_lem_9803 σ (aux_sym_312 p C x s), hH, ← AuxNs1557.aux_eq_lem_9803 σ (x s), hx]; exact aux_sym_10896
  · rw [← dist_smul σ, smul_comm σ, hH, hx]; exact aux_sym_8738
  · rw [← dist_smul σ, smul_comm σ _ (aux_sym_312 p C x s), hH,
      AuxNs1557.eq_of_zmod_lem_278 (AuxNs1557.of_nnreal_lem_427 h hG hG' (tsub_le_self.trans hα)).aux_sym_2841.eqv
        (AuxNs1557.of_nnreal_lem_427 h hG hG' aux_sym_9197).aux_sym_2841.eqv hE σ s, h1, h2]
    exact aux_sym_4538

set_option linter.unusedVariables false in
theorem Lift.of_card_lem_93 (hq : O.Lift (aux_sym_5292 η l) (aux_sym_18 η l) q) (h3 : 3 ≤ C.card) (s) :
    let Φ := aux_sym_5829 q (fun E => aux_sym_5292 η l • G.up (j + 1) E) E₁ E₂
    dist (aux_sym_312 p C Φ s) ((C.card : ℝ≥0) • Φ s) ≤ 7 * l * √(aux_sym_197 η) := by
  intro Φ
  obtain ⟨σ, h1, h2⟩ := AuxNs1557.aux_lem_28708 (j := j) hE
  have hΦ := aux_lem_9743 h hG hE hq h1 h2
  rw [← dist_smul σ, smul_comm σ, eq_of_zmod_lem_330, funext hΦ, hΦ]
  exact AuxNs1557.of_zmod_finset_lem_2 h hG hq 1 C s

end AuxNs5555

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
