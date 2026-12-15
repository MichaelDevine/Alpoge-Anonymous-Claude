module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs2798
open Finset
open scoped Classical

variable {Ω₁ Ω₂ h_step_hyp_16796 γ : Type}

def wittSubspaceDef_10 (x : (Ω₁ × Ω₂ × h_step_hyp_16796) × (Ω₁ × Ω₂ × h_step_hyp_16796)) : (Ω₁ × Ω₂ × h_step_hyp_16796) × (Ω₁ × Ω₂ × h_step_hyp_16796) :=
  ((x.2.1, x.2.2.1, x.1.2.2), (x.1.1, x.1.2.1, x.2.2.2))

theorem core_arithmetic_eq_lem_17792 (x : (Ω₁ × Ω₂ × h_step_hyp_16796) × (Ω₁ × Ω₂ × h_step_hyp_16796)) : wittSubspaceDef_10 (wittSubspaceDef_10 x) = x := rfl

theorem core_arithmetic_eq_lem_7154 (A : Finset Ω₁) (B : Finset Ω₂) (C : Finset h_step_hyp_16796) (W : Ω₁ × Ω₂ → γ)
    (E : (Ω₁ × Ω₂ × h_step_hyp_16796) × (Ω₁ × Ω₂ × h_step_hyp_16796) → Prop) :
    ((CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).IsSumEqPred fun ω => W (ω.1, ω.2.1)).normDef_24 (fun x => E (wittSubspaceDef_10 x)) =
      ((CoreArithmeticNs1810.ncard_eq_lem (A ×ˢ B ×ˢ C)).IsSumEqPred fun ω => W (ω.1, ω.2.1)).normDef_24 E := by
  unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
  refine sum_nbij' wittSubspaceDef_10 wittSubspaceDef_10 ?_ ?_ (fun x _ => core_arithmetic_eq_lem_17792 x) (fun x _ => core_arithmetic_eq_lem_17792 x) ?_
  · intro x hx
    simp only [mem_filter, mem_product, CoreArithmeticNs1810.ncard_eq_lem, wittSubspaceDef_10] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product, CoreArithmeticNs1810.ncard_eq_lem, wittSubspaceDef_10] at hx ⊢
    exact ⟨⟨⟨⟨hx.1.1.2.1, hx.1.1.2.2.1, hx.1.1.1.2.2⟩, ⟨hx.1.1.1.1, hx.1.1.1.2.1, hx.1.1.2.2.2⟩⟩, hx.1.2.symm⟩, hx.2⟩
  · intro x hx
    simp only [mem_filter, mem_product] at hx
    simp only [wittSubspaceDef_10, CoreArithmeticNs1810.ncard_eq_lem, hx.1.2]

end Corollaries.SumProduct.CoreArithmeticNs2798
