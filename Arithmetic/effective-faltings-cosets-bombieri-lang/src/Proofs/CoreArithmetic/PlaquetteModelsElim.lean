module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmeticNs1872
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
  h.core_arithmetic_prop_lem_8.mono le_rfl le_rfl fun i x => by
    simp only [e]
    exact sum_exists_lem_338 (G i x) fun _ => Ψ i x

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

lemma core_arithmetic_lt_lem_506 (p : WittSubspaceNs422 𝓛) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170) :
    matrixDef_726 (p.sum_eq_lem_20 o) = (p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2)).elim 0 Fin.val ∧ matrixDef_726 (p.sum_eq_lem_20 o) < 𝓛.H + 1 := by
  have h : (p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2)).elim 0 Fin.val < 𝓛.H + 1 := by
    cases p.IsCoreArithmeticExistsPred54 (o.1, .inl o.2) with
    | none => exact Nat.succ_pos _
    | some c => exact c.2
  have e : matrixDef_726 (p.sum_eq_lem_20 o) = _ := abs_le_lem_134 (h.trans_le hb)
  exact ⟨e, e ▸ h⟩

lemma abs_le_lem_2398 {p : WittSubspaceNs422 𝓛} (hp : p.ConvexMeasureSitesNs2) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (c : Fin (𝓛.H + 1)) :
    #{o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170 | matrixDef_726 (p.sum_eq_lem_20 o) = c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T := by
  refine le_trans (card_le_card fun o ho => ?_) (hp.2.2.2.2 c)
  rw [mem_filter, (core_arithmetic_lt_lem_506 p hb o).1] at ho
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 (hp.2.1 o.1 o.2)
  rw [hd] at ho
  exact mem_filter.2 ⟨mem_univ _, hd.trans (congrArg some (Fin.ext ho.2))⟩

def IsCoreArithmeticExistsPred126 (s : F) (e : Fin (𝓛.H + 1 + 1)) : 𝓛.coreArithmeticDef_1170 × Fin 𝓛.b ⊕ (𝓛.coreArithmeticDef_1170 ⊕ 𝓛.coreArithmeticDef_1170 ⊕ Fin 𝓛.CombinatoricsGraphNs470) × BitHypercube 𝓛.l → MatrixLinearNs2262 𝓛 :=
  Sum.elim (fun k => .inr (.inr (.inl k))) fun k => .inl (k.1.elim (fun q => .inl (.inl q, Fin.cons s k.2))
    (Sum.elim (fun q => .inr (.inr (e, q, k.2))) fun r => .inr (.inl (.inr (.inl r, Fin.cons s k.2)))))

lemma core_arithmetic_eq_lem_22500 [V : Val] {c : ℕ} (hn : 𝓛.AbsStruct58 c) (hb : 𝓛.H + 1 ≤ 2 ^ 𝓛.b) (s : F) (e : Fin (𝓛.H + 1 + 1)) :
    ∃ Θ : (BitHypercube 𝓛.T → MatrixLinearNs2262 𝓛 → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (c * card 𝓛.coreArithmeticDef_1170 * (2 ^ 𝓛.l + (𝓛.T + 1) ^ 4)) Θ ∧
      ∀ p : WittSubspaceNs422 𝓛, p.ConvexMeasureSitesNs2 → ∀ w γ u, Θ (IsAbsPropPred6 p w γ u) = p.IsCoreArithmeticEqPred1894 s γ (coreArithmeticDef_2720 s w) (artin_galois_exists_lem_240 u e) := by
  obtain ⟨Θ, h1, h2⟩ := hn (BitHypercube 𝓛.l)
  refine ⟨fun x => Θ fun g i => x g (IsCoreArithmeticExistsPred126 s e i), ?_, fun p hp w γ u => ?_⟩
  · refine matrixMatrixDef_14.mono (matrixMatrixDef_14.comp (f := fun x i => x (IsCoreArithmeticExistsPred126 s e i)) (TensorLiouvilleNs180.lift h1) fun _ => .polynomialRingsDef_42 _) (le_of_eq ?_)
    simp
  · have hk : ∀ o : BitHypercube 𝓛.T × 𝓛.coreArithmeticDef_1170,
        (fun t => IsAbsPropPred6 p w γ u o.1 (IsCoreArithmeticExistsPred126 s e (.inl (o.2, t)))) = p.sum_eq_lem_20 o := fun _ => rfl
    refine (h2 (fun g i => IsAbsPropPred6 p w γ u g (IsCoreArithmeticExistsPred126 s e i)) (by simpa only [hk] using abs_le_lem_2398 hp hb)
      fun o => by simpa only [hk] using (core_arithmetic_lt_lem_506 p hb o).2).trans (core_arithmetic_eq_lem_7614 ?_)
    exact ⟨fun h g j => ⟨fun q => h g (.inl q) j, fun r => h g (.inr r) j⟩, fun h g q j => by
      cases q with
      | inl q => exact (h g j).1 q
      | inr r => exact (h g j).2 r⟩

lemma core_arithmetic_eq_lem_2142 [V : Val] : ∃ Θ : (BitHypercube 𝓛.T → MatrixLinearNs2262 𝓛 → F) → ConvexMeasureNs1494, TensorLiouvilleNs180 (2 ^ (𝓛.l + 1) * (𝓛.ArtinGaloisNs2632 + 𝓛.matrix_linear_prop_lem_860)) Θ ∧
    ∀ (p : WittSubspaceNs422 𝓛) w γ u, Θ (IsAbsPropPred6 p w γ u) = p.IsCoreArithmeticEqZeroPred50 γ (coreArithmeticDef_536 w) := by
  have convexMeasureDef_398 : ∀ k : 𝓛.coreArithmeticDef_2472 × BitHypercube (𝓛.l + 1), LinearRecurrenceNs152 fun x : MatrixLinearNs2262 𝓛 → F => x (.inl (.inr (.inl (.inr k)))) :=
    fun _ => .polynomialRingsDef_42 _
  have h := card_eq_lem_458 fun j : BitHypercube (𝓛.l + 1) => tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun r : Fin 𝓛.ArtinGaloisNs2632 => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (.inr r)))) (convexMeasureDef_398 (.inr (.inl r), j))
      (convexMeasureDef_398 (.inr (.inl r), j)) fun a b _ => a ≠ 1 → b = 0)
    (card_eq_lem_458 fun a : Fin 𝓛.matrix_linear_prop_lem_860 => tensor_liouville_eq_lem_718 (convexMeasureDef_398 (.inr (.inr a), j)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl (.inr a, j))))
      (convexMeasureDef_398 (.inr (.inr a), j)) fun a b _ => a = b)
  refine ⟨_, matrixMatrixDef_14.mono (matrixMatrixDef_14.loc h) (by simp), fun p w γ u => ?_⟩
  rw [prod_eq_lem_438]
  refine core_arithmetic_eq_lem_7614 (forall₂_congr fun g j => and_congr_left' (forall_congr' fun r => imp_congr_left ?_))
  simp [IsAbsPropPred6, core_arithmetic_prop_lem_58, core_arithmetic_iff_lem_890]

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
