module
public import Proofs.Measure.MeasureSubgroupZmod9

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Field.AuxNs305.AuxStruct27
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532

structure aux_sym_57 {p : ℕ} [Fact p.Prime] (W : zmodPrimeDef_17 p) (n : ℕ) (h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)) (I₀ : Finset aux_sym_247)
    (N' : Finset (ZMod p)) (η ζ ρ M : ℝ) {Λ Θ J : Type} [Fintype Θ] [Fintype J] (ν : Θ → Λ) (a a' : J → Λ)
    (sl : Λ → ℤ) (Lv : Λ → aux_sym_1797 → ℤ) : Prop where
  fld_2478 : Nonempty Θ
  fld_2071 : Nonempty J
  aux_sym_1626 : ∀ j, ((sl (a' j) : ℤ) : ZMod p) = ((sl (a j) : ℤ) : ZMod p)
  edge : ∀ j, Nonempty (AuxNs5255 W n (sl (a j)) h_step_36706 h_step_26997 I₀ (Lv (a j)) (Lv (a' j)) η)
  aux_sym_1207 : ∀ θ, ∃ (v : ℤ) (L' : aux_sym_1797 → ℤ), ((v : ℤ) : ZMod p) = ((sl (ν θ) : ℤ) : ZMod p) ∧
    (Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 I₀ (Lv (ν θ)) L' η) ∨ Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L' (Lv (ν θ)) η))
  law : ∀ (f : Λ → ℝ) (C : ℝ), (∀ l, |f l| ≤ C) →
    𝔼 θ, f (ν θ) ≤ 𝔼 j, (f (a j) + f (a' j)) / 2 + C * ζ
  atom : ∀ c : ZMod p, ((Finset.univ.filter fun θ => ((sl (ν θ) : ℤ) : ZMod p) = c).card : ℝ) /
    Fintype.card Θ ≤ ρ
  off : ∀ θ, ((sl (ν θ) : ℤ) : ZMod p) ∉ N'
  fld_835 : ∀ l, aux_sym_2804 (aux_sym_9505 W (Lv l)) ≤ M
  fld_192 : ∀ θ, ∃ (v : ℤ) (L' : aux_sym_1797 → ℤ),
    (((v : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 I₀ (Lv (ν θ)) L' η)) ∨
      (((v + p : ℤ) : ZMod (p ^ n)) = ((sl (ν θ) : ℤ) : ZMod (p ^ n)) ∧
        Nonempty (AuxNs5255 W n v h_step_36706 h_step_26997 I₀ L' (Lv (ν θ)) η))

end aux_sym_9833.Field.AuxNs305.AuxStruct27
