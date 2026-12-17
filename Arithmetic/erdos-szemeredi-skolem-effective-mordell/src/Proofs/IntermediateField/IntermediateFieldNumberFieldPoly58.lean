module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace86

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_9420
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_4157 AuxNs3019.AuxNs6255

def AuxNs6487 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X]) (t y : K),
  AuxNs6188 G t y → ∀ (Γ : Finset K) (h_step_40567 : Finset k), ∃ (Γ₀ : Finset k) (B : k[X]), h_step_40567 ⊆ Γ₀ ∧ B.Monic ∧
    (∀ i, B.coeff i ∈ Γ₀) ∧ ∀ (F : Type) [Field F] (z₀ : AuxStruct13 k F), auxDef_6647 z₀ Γ₀ → ∀ t' y' : F,
      (spec z₀ G).evalEval t' y' = 0 → (polyCoeffSumDef_6 z₀ B).eval t' ≠ 0 → ∃ z : AuxStruct13 K F, auxDef_6647 z Γ ∧ Over z z₀ ∧
        z.val t = t' ∧ z.val y = y'

def AuxNs2991 : Prop := AuxNs6487 → AuxNs57

def AuxNs2597 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : AuxNs143 k K), AuxNs6188 G t y → 𝓑.t = t → ∃ (Γ : Finset k) (Γ' : Finset K),
    ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 k F), auxDef_6647 z Γ → ∀ (K' : Type) [Field K'] [Algebra F K']
      (t' y' : K'), AuxNs6188 (spec z G) t' y' → ∀ w : AuxStruct13 K K', auxDef_6647 w Γ' →
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) →
        w.val t = t' → w.val y = y' →
          ∃ (h_step_25804 : AuxNs143 F K') (e : 𝓑.AuxNs73 ≃ h_step_25804.AuxNs73), h_step_25804.t = t' ∧ ∀ a, w.val (𝓑.s a) = h_step_25804.s (e a)

def polyAlgHomFinsetDef_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (G : k[X][X])
  (t y : K) (𝓑 : AuxNs143 k K), AuxNs699 k K → AuxNs6188 G t y → 𝓑.t = t → 𝓑.auxDef_101 → ∀ Γ'' : Finset K,
    ∃ Γ : Finset k, ∀ (F : Type) [Field F] [CharZero F] (z : AuxStruct13 k F), auxDef_6647 z Γ → ∀ (K' : Type) [Field K']
      [Algebra F K'] (t' y' : K'), AuxNs6188 (spec z G) t' y' → ∃ w : AuxStruct13 K K', auxDef_6647 w Γ'' ∧
        (∀ c ∈ z.A, algebraMap k K c ∈ w.A ∧ w.val (algebraMap k K c) = algebraMap F K' (z.val c)) ∧
        w.val t = t' ∧ w.val y = y' ∧ ∀ a, AuxNs19 F t' (w.val (𝓑.s a))

def AuxNs1520 : Prop := aux_sym_280 → AuxNs57 → polyAlgHomFinsetDef_3

def AuxNs5456 : Prop := AuxNs2597 → AuxNs1520 → auxDef_3724

end aux_sym_5167.aux_sym_9420
