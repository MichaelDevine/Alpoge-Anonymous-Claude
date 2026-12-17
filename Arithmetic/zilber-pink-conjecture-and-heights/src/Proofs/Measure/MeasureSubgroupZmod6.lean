module
public import Proofs.Measure.MeasureZmodPrimeDefs26

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

open Classical in
def zmodFinsetDef_16 {p : ℕ} (N' : Finset (ZMod p)) : Finset (OnePoint (ZMod p)) :=
  N'.image fun c : ZMod p => (c : OnePoint (ZMod p))

def zmodPrimeDef_18 (p : ℕ) [Fact p.Prime] (N' : Finset (ZMod p)) : Set (OnePoint (aux_sym_7932 p)) :=
  {s | ∃ c : ZMod p, s = aux_sym_138 (K := aux_sym_7932 p) p (c : OnePoint (ZMod p)) ∧ c ∉ N' ∧ c ≠ 0}

def subgroupZmodPrimeDef (p : ℕ) [Fact p.Prime] {Θ : Type} (c : Θ → ℤ) (G : Subgroup auxDef_4947) (x : Θ × G) : OnePoint (aux_sym_7932 p) :=
  aux_sym_138 (K := aux_sym_7932 p) p (((c x.1 : ℤ) : ZMod p) : OnePoint (ZMod p))

def subgroupZmodNnrealDef_2 (aux_sym_9860 : aux_sym_10109 D) (n : ℕ) (om : ℕ → ℝ → ℝ≥0) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (t e : ℝ) (I₀ : Finset aux_sym_247)
    (G : Subgroup auxDef_4947) {Θ : Type} (lv : Θ → aux_sym_1797 → ℤ) (x : Θ × G) : W.M.F :=
  t.toNNReal • ((zmodNnrealDef_28 aux_sym_9860 n om h_step_36706 h_step_26997 ⊞₂ aux_sym_9505 W (lv x.1)) ⊞₂ (1 / 2 + e.toNNReal) • ((x.2 : auxDef_4947) • finsetDef_215 W I₀))

structure SubgroupZmodDistStruct (aux_sym_9860 : aux_sym_10109 D) (n : ℕ) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (t lam e S : ℝ) (k i₀ : ℕ)
    (om : ℕ → ℝ → ℝ≥0) (I₀ : Finset aux_sym_247) (G : Subgroup auxDef_4947) [Fintype G] (N' : Finset (ZMod p))
    {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ) (sl : Λ → ℤ) (Lv : Λ → aux_sym_1797 → ℤ)
    (ε₁ δ' δ M η h_step_565 ζ ρ : ℝ) where
  hw : auxDef_5356
  hyps : NnrealStruct4 t lam e S k i₀ n om
  aux_sym_4795 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)
  T : ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om (zmodFinsetDef_16 N') ε₁ δ'
  aux_sym_5513 : δ' ≤ ε₁
  hM : 1 ≤ M
  hn : (n : ℝ) ≤ M
  hnp : n * Real.log p ≤ M
  hSM : S ≤ M
  aux_sym_4066 : aux_sym_2804 (aux_sym_9505 W (aux_sym_9859 I₀)) + 1 ≤ M
  ht : 1 ≤ t
  hH : zmodNnrealFinsetDef_9 aux_sym_9860 n I₀ ![h_step_36706, h_step_26997] h_step_565 (S + n + 2)
  lifts : aux_sym_57 W n h_step_36706 h_step_26997 I₀ N' η ζ ρ M ν a a' sl Lv
  hcard : N'.card = k
  hζ : ζ ≤ 1
  aux_sym_9068 : 3 ≤ k
  aux_sym_7550 : k * t ≤ p
  hG : ∀ g ∈ G, aux_decl_574 g (aux_sym_9859 I₀) = aux_sym_9859 I₀
  hpr : ∀ s : ZMod p, dist (Lift.subgroupDef_10 G (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀))
    (aux_decl_921 (aux_sym_9859 I₀) (aux_decl_921 (aux_sym_9859 I₀) (zmodNnrealDef_14 aux_sym_9860 n (nnrealDef_9 t lam e om n) (nnrealDef_130 t lam e om n) h_step_36706 h_step_26997
      (s : OnePoint (ZMod p))) ⊞₂ e.toNNReal • finsetDef_215 W I₀)) ≤ h_step_565
  hη : 0 ≤ η
  aux_sym_6897 : 0 ≤ h_step_565
  aux_sym_6355 : h_step_565 + 2 * η + ε₁ ≤ δ ^ 2
  hδ1 : δ ^ 2 ≤ 1
  aux_sym_6035 : 0 ≤ δ
  aux_sym_6898 : 0 ≤ δ'
  aux_sym_4691 : 0 ≤ ζ

end aux_sym_9833.Field.AuxNs305.AuxStruct27
