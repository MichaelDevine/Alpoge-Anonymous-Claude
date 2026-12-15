module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticEqPart13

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

lemma CoreArithmeticNs1730.elim [Val] {ι κ I : Type} {T s α : ℕ} [Fintype κ] {Φ : I → (BitHypercube T → ι ⊕ κ → F) → ConvexMeasureNs1494}
    {Ψ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs1730 s α Φ) (G : I → (BitHypercube T → ι → F) → BitHypercube T → κ → F)
    (e : ∀ i x b, Φ i (fun g => Sum.elim (x g) (b g)) = propIndicator (b = G i x) * Ψ i x) : CoreArithmeticNs1730 (card κ + s) α Ψ :=
  h.core_arithmetic_prop_lem_8.mono le_rfl le_rfl fun i x => by simp only [e]; exact sum_exists_lem_338 (G i x) fun _ => Ψ i x

namespace CoreArithmeticNs1194
variable (𝓛 : CoreArithmeticNs1872)

abbrev IsNormExistsPred56 := (𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) × BitHypercube (𝓛.l + 1)
abbrev ArtinGaloisNs1534 := Fin 𝓛.k₀ ⊕ 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1)
abbrev coreArithmeticDef_2402 := Fin (𝓛.H + 1 + 1) × 𝓛.coreArithmeticDef_1170 × BitHypercube 𝓛.l
abbrev MatrixLinearNs356 := Fin (𝓛.H + 1) × 𝓛.CoreArithmeticNs966 ⊕ 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ Fin 𝓛.ArtinGaloisNs2632
abbrev MatrixLinearNs2262 := (IsNormExistsPred56 𝓛 ⊕ ArtinGaloisNs1534 𝓛 ⊕ coreArithmeticDef_2402 𝓛) ⊕ MatrixLinearNs356 𝓛

variable {𝓛}

def core_arithmetic_prop_lem_58 (p : WittSubspaceNs422 𝓛) (g : BitHypercube 𝓛.T) : MatrixLinearNs356 𝓛 → F :=
  Sum.elim (fun k => p.matrix_linear_prop_of_val_lem_8 k.1 g k.2) (Sum.elim (fun k => p.sum_eq_lem_20 (g, k.1) k.2)
    fun r => propIndicator (p.IsCoreArithmeticExistsPred54 (g, .inr (.inl (r, false))) ≠ none))
def coreArithmeticDef_2720 (s : F) (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) : 𝓛.MatrixLinearNs1282 := fun g k => w g (.inl k.1, Fin.cons s k.2)
def coreArithmeticDef_536 (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) (a : BitHypercube 𝓛.T × Fin 𝓛.matrix_linear_prop_lem_860) : ArtinGaloisJoinNs (𝓛.l + 1) := fun j => w a.1 (.inr a.2, j)
def artin_galois_exists_lem_240 (u : BitHypercube 𝓛.T → coreArithmeticDef_2402 𝓛 → F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.MatrixLinearNs1282 := fun g k => u g (e, k)
def IsAbsPropPred6 (p : WittSubspaceNs422 𝓛) (w : BitHypercube 𝓛.T → IsNormExistsPred56 𝓛 → F) (γ : 𝓛.MatrixLinearNs556) (u : BitHypercube 𝓛.T → coreArithmeticDef_2402 𝓛 → F) (g : BitHypercube 𝓛.T) : MatrixLinearNs2262 𝓛 → F :=
  Sum.elim (Sum.elim (w g) (Sum.elim (γ g) (u g))) (core_arithmetic_prop_lem_58 p g)

def IsCoreArithmeticExistsPred126 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × BitHypercube 𝓛.l → MatrixLinearNs2262 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma core_arithmetic_eq_lem_22500 [V : Val] {c : ℕ} (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BitHypercube 𝓛.T → MatrixLinearNs2262 𝓛 → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (c * card 𝓛.coreArithmeticDef_1170 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : WittSubspaceNs422 𝓛, p.ConvexMeasureSitesNs2 → ∀ w γ u, Θ (IsAbsPropPred6 p w γ u) = p.IsCoreArithmeticEqPred1894 s γ (coreArithmeticDef_2720 s w) (artin_galois_exists_lem_240 u e) := by
  obtain ⟨Θ, hΘ, core_arithmetic_eq_lem_15176⟩ := hn (BitHypercube 𝓛.l)
  refine ⟨fun x => Θ fun g k => x g (IsCoreArithmeticExistsPred126 s e k), tensor_liouville_eq_lem_310 (TensorLiouvilleNs180.lift (by let _ : Val := Val.witt_subspace_exists_lem_2; exact tensor_liouville_eq_lem_668 hΘ fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (IsCoreArithmeticExistsPred126 s e k)))
    (by simp) fun x => rfl, fun p ok w γ u => ?_⟩
  have hk : (fun (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) t => IsAbsPropPred6 p w γ u o.1 (IsCoreArithmeticExistsPred126 s e (.inl (o.2, t)))) = p.sum_eq_lem_20 := rfl
  have hk' (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) : (fun t => IsAbsPropPred6 p w γ u o.1 (IsCoreArithmeticExistsPred126 s e (.inl (o.2, t)))) = p.sum_eq_lem_20 o := rfl
  show Θ (fun g k => IsAbsPropPred6 p w γ u g (IsCoreArithmeticExistsPred126 s e k)) = _
  rw [core_arithmetic_eq_lem_15176 _ (fun c' => by simp only [hk']; exact WittSubspaceNs422.abs_le_lem_2398 hb ok c') (fun o => by rw [hk']; exact WittSubspaceNs422.core_arithmetic_lt_lem_382 hb ok o)]
  rw [hk]
  refine core_arithmetic_eq_lem_7614 (forall_congr' fun g => ?_)
  simp only [Sum.forall, forall_and]
  exact and_congr forall_comm forall_comm

lemma core_arithmetic_eq_lem_2142 [V : Val] : ∃ Θ : (BitHypercube 𝓛.T → MatrixLinearNs2262 𝓛 → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860)) Θ ∧
    ∀ (p : WittSubspaceNs422 𝓛) w γ u, Θ (IsAbsPropPred6 p w γ u) = p.IsCoreArithmeticEqZeroPred50 γ (coreArithmeticDef_536 w) := by
  let P : BitHypercube (𝓛.l + 1) × (Fin 𝓛.ArtinGaloisNs2632 ⊕ Fin 𝓛.matrix_linear_prop_lem_860) → (MatrixLinearNs2262 𝓛 → F) → Prop := fun j y => j.2.elim
    (fun r => y (.inr (.inr (.inr r))) ≠ 1 → y (.inl (.inr (.inl (.inr (.inr (.inl r), j.1))))) = 0)
    fun a => y (.inl (.inr (.inl (.inr (.inr (.inr a), j.1))))) = y (.inl (.inl (.inr a, j.1)))
  have hP : TensorLiouvilleNs122 (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860)) fun y => propIndicator (∀ j, P j y) := by
    refine tensor_liouville_eq_lem_548 (card_eq_lem_458 (s := 1) fun j => ?_) (by simp)
    rcases j with ⟨j, r | a⟩
    · exact tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (Sum.inr (Sum.inr r)))) fun a b _ => a ≠ 1 → b = 0
    · exact tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (Sum.inl (Sum.inr a, j)))) fun a b _ => a = b
  refine ⟨fun x => ∏ g, propIndicator (∀ j, P j (x g)),
    tensor_liouville_eq_lem_310 (prod_eq_lem_326 (tensor_liouville_eq_lem_614 hP fun i => ((0 : BitHypercube 𝓛.T), i))) le_rfl fun x => by simp only [add_zero], ?_⟩
  intro p w γ u
  have h1 (q : Prop) : (propIndicator q : F) ≠ 1 ↔ ¬ q := by by_cases hq : q <;> simp [core_arithmetic_eq_zero_lem_194, core_arithmetic_eq_zero_lem_742, hq]
  dsimp only
  rw [prod_eq_lem_438]
  refine core_arithmetic_eq_lem_7614 (forall_congr' fun g => ?_)
  simp only [Prod.forall, Sum.forall, P, IsAbsPropPred6, core_arithmetic_prop_lem_58, coreArithmeticDef_536, Sum.elim_inl, Sum.elim_inr, h1, ne_eq, not_not, forall_and]

def coreArithmeticDef_2876 (c : Fin (𝓛.H + 1)) : 𝓛.ConvexMeasureNs1758 ⊕ Bool × 𝓛.MatrixLinearNs1762 → MatrixLinearNs2262 𝓛 :=
  Sum.elim (Sum.elim (fun k => .inr (.inl (c, k))) (Sum.elim (fun k => .inl (.inr (.inl (.inr k))))
      fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c, k.2.1), k.2.2)))))
    fun k => .inl (.inr (.inr (cond k.1 c.succ c.castSucc, (c.succAbove k.2.1, k.2.2.1), k.2.2.2)))

lemma core_arithmetic_eq_lem_21278 (p : WittSubspaceNs422 𝓛) (w γ u) (c : Fin (𝓛.H + 1)) : (fun g i => IsAbsPropPred6 p w γ u g (coreArithmeticDef_2876 c i)) =
    core_arithmetic_eq_lem_224 (p.IsNormLePred22 c (γ, (𝓛.coreArithmeticDef_2722 c (artin_galois_exists_lem_240 u c.castSucc)).1, (𝓛.coreArithmeticDef_2722 c (artin_galois_exists_lem_240 u c.succ)).1))
      (𝓛.coreArithmeticDef_2722 c (artin_galois_exists_lem_240 u c.castSucc)).2 (𝓛.coreArithmeticDef_2722 c (artin_galois_exists_lem_240 u c.succ)).2 := by
  funext g i
  rcases i with (k | k | ⟨_ | _, k⟩) | ⟨_ | _, k⟩ <;> rfl

end CoreArithmeticNs1194

end
end PlacedTensorLiouville.PlaquetteModels
