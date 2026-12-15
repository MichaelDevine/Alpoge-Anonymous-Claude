module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsSumExists
public import Proofs.CoreArithmetic.PlaquetteModelsLogCardSum

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma sum_eq_lem_1612 {Y B : Type} [Fintype Y] [Fintype B] (s : Y → B) (r : B → Y) (h : ∀ y, r (s y) = y) (f : Y → ConvexMeasureNs1494) :
    ∑ b, propIndicator (b = s (r b)) * f (r b) = ∑ y, f y := by
  refine (Fintype.sum_of_injective s (Function.LeftInverse.injective h) _ _ (fun b hb => ?_) fun y => ?_).symm
  · rw [core_arithmetic_eq_zero_lem_742 fun e => hb ⟨r b, e.symm⟩, zero_mul]
  · rw [h, core_arithmetic_eq_zero_lem_194 rfl, one_mul]

namespace WittSubspaceNs422
variable {𝓛 : CoreArithmeticNs1872} {p : WittSubspaceNs422 𝓛} {w : BitHypercube 𝓛.T × (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → ArtinGaloisJoinNs (𝓛.l + 1)}

lemma core_arithmetic_eq_lem_15988 (s : F) (γ : 𝓛.MatrixLinearNs556) (sg : 𝓛.MatrixLinearNs1282) :
    p.IsCoreArithmeticEqPred1894 s γ (fun g k => w (g, .inl k.1) (Fin.cons s k.2)) sg = propIndicator (sg = p.IsZmodZmodExistsPred w s) *
      propIndicator (∀ g j r, γ g (.inr (.inl r, Fin.cons s j)) = p.coreArithmeticDef_2660 w (Fin.cons s j) (g, .inr r)) := by
  rw [IsCoreArithmeticEqPred1894, tensor_liouville_eq_zero_lem_10]
  refine core_arithmetic_eq_lem_7614 ⟨fun h => ⟨?_, fun g j => (h g j).2⟩, fun h g j => ⟨fun q => ?_, h.2 g j⟩⟩
  · funext g k; exact (h g k.2).1 k.1
  · rw [h.1]; rfl

def tags (β : BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1) → F) (t : BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632) : ArtinGaloisJoinNs (𝓛.l + 1) :=
  fun j => β t.1 (.inr (.inl t.2), j)

lemma core_arithmetic_eq_zero_lem_728 (κ : BitHypercube 𝓛.T → Fin 𝓛.k₀ → F) (β : BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1) → F) :
    p.IsCoreArithmeticEqZeroPred50 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
      (propIndicator (∀ g j r, β g (.inl r, Fin.cons 0 j) = p.coreArithmeticDef_2660 w (Fin.cons 0 j) (g, .inr r)) *
        propIndicator (∀ g j r, β g (.inl r, Fin.cons 1 j) = p.coreArithmeticDef_2660 w (Fin.cons 1 j) (g, .inr r))) =
    propIndicator (β = p.convexMeasureDef_398 w (tags β)) * propIndicator (∀ t, p.IsCoreArithmeticExistsPred54 (t.1, .inr (.inl (t.2, false))) = none → tags β t = 0) := by
  rw [IsCoreArithmeticEqZeroPred50, tensor_liouville_eq_zero_lem_10, tensor_liouville_eq_zero_lem_10, tensor_liouville_eq_zero_lem_10]
  refine core_arithmetic_eq_lem_7614 ⟨fun ⟨h, h0, h1⟩ => ⟨?_, fun t ht => funext fun j => (h t.1 j).1 t.2 ht⟩, fun ⟨h, hz⟩ => ?_⟩
  · funext g ⟨k, j⟩
    obtain r | r | a := k
    · rw [← Fin.cons_self_tail j]
      rcases (by decide : ∀ s : F, s = 0 ∨ s = 1) (j 0) with e | e <;> rw [e]
      exacts [h0 g _ r, h1 g _ r]
    · rfl
    · exact (h g j).2 a
  · exact ⟨fun g j => ⟨fun r hr => congrFun (hz (g, r) hr) j, fun a => congrFun (congrFun h g) (.inr (.inr a), j)⟩,
      fun g j r => congrFun (congrFun h g) (.inl r, _), fun g j r => congrFun (congrFun h g) (.inl r, _)⟩

lemma prod_eq_lem_76 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) {y : BitHypercube 𝓛.T × Fin 𝓛.ArtinGaloisNs2632 → ArtinGaloisJoinNs (𝓛.l + 1)}
    {γ : 𝓛.MatrixLinearNs556} (hγ : ∀ g k, γ g (.inr k) = p.convexMeasureDef_398 w y g k) :
    ∏ c, 𝓛.abelianHeightsDef_4 (prodDef_24 E) (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) =
      ∏ j, E (p.coreArithmeticDef_804 w y j) := by
  simp only [core_arithmetic_eq_lem_18070 hp hψ hγ, prodDef_24, Fintype.prod_prod_type]
  exact prod_comm

lemma core_arithmetic_prop_of_sum_prod_lem_6 (hp : p.ConvexMeasureSitesNs2) (hψ : p.CoreArithmeticNs444) (E : (𝓛.coreArithmeticDef_382 → F) → ConvexMeasureNs1494) (κ : BitHypercube 𝓛.T → Fin 𝓛.k₀ → F) :
    ∑ β : BitHypercube 𝓛.T → 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1) → F, ∑ sg : Fin (𝓛.H + 2) → 𝓛.MatrixLinearNs1282,
      p.IsCoreArithmeticEqZeroPred50 (fun g => Sum.elim (κ g) (β g)) (fun a => w (a.1, .inr a.2)) *
        p.IsCoreArithmeticEqPred1894 0 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 0 k.2)) (sg 0) *
        p.IsCoreArithmeticEqPred1894 1 (fun g => Sum.elim (κ g) (β g)) (fun g k => w (g, .inl k.1) (Fin.cons 1 k.2)) (sg (.last _)) *
        ∏ c : Fin (𝓛.H + 1), 𝓛.abelianHeightsDef_4 (prodDef_24 E) (p.IsNormLePred22 c (fun g => Sum.elim (κ g) (β g),
            (𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).1, (𝓛.coreArithmeticDef_2722 c (sg c.succ)).1)) *
          propIndicator ((𝓛.coreArithmeticDef_2722 c (sg c.castSucc)).2 = (𝓛.coreArithmeticDef_2722 c (sg c.succ)).2) = p.val E w := by
  refine (sum_congr rfl fun β _ => ?_).trans (sum_eq_lem_1612 (p.convexMeasureDef_398 w) tags (fun _ => rfl) fun y =>
    propIndicator (∀ t, p.IsCoreArithmeticExistsPred54 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (p.coreArithmeticDef_804 w y j))
  have h_step_hyp_45128 := 𝓛.prod_eq_of_sum_lem_18 (p.IsZmodZmodExistsPred w 0) (p.IsZmodZmodExistsPred w 1) fun c a b =>
    𝓛.abelianHeightsDef_4 (prodDef_24 E) (p.IsNormLePred22 c (fun g => Sum.elim (κ g) (β g), a, b))
  have h_step_hyp_33396 : propIndicator (β = p.convexMeasureDef_398 w (tags β)) * ∏ j, E (p.coreArithmeticDef_804 w (tags β) j) = propIndicator (β = p.convexMeasureDef_398 w (tags β)) *
      ∏ c, 𝓛.abelianHeightsDef_4 (prodDef_24 E) (p.IsNormLePred22 c (fun g => Sum.elim (κ g) (β g),
        (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 0)).1, (𝓛.coreArithmeticDef_2722 c (p.IsZmodZmodExistsPred w 1)).1)) := by
    by_cases h : β = p.convexMeasureDef_398 w (tags β)
    · rw [prod_eq_lem_76 hp hψ E fun g k => congrFun (congrFun h g) k]
    · rw [core_arithmetic_eq_zero_lem_742 h, zero_mul, zero_mul]
  rw [mul_left_comm, h_step_hyp_33396, ← mul_assoc, mul_comm (propIndicator _) (propIndicator _), ← core_arithmetic_eq_zero_lem_728 κ β, ← h_step_hyp_45128, mul_sum]
  refine sum_congr rfl fun sg _ => ?_
  simp only [core_arithmetic_eq_lem_15988, Sum.elim_inr]
  ring
end WittSubspaceNs422

end
end PlacedTensorLiouville.PlaquetteModels
