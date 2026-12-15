module

public import Proofs.ConvexMeasure.LiouvilleMeasureExtractiSetsConvexMeasureEqPart2
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiMatrixLinearMem
import Proofs.CoreArithmetic.CoreArithmeticNs3704ProdAbsSumPart2
import Proofs.CoreArithmetic.CoreArithmeticNs3704CoreArithmetic3896Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {B Z W V Z' W' V' A M P : Type} {X X' : V → Type}

namespace ConvexMeasureNs1988

theorem prod_eq_lem_446 [Fintype B] [DecidableEq B] [Fintype Z] (T : ConvexMeasureNs1988 B Z W V X) (m ν : ℕ)
    (u : Fin m → B → (Fin ν → Z) → Fin ν → W) (θ : Fin m → B → (Fin ν → Z) → ℚ)
    (hθ : ∀ s b z, θ s b z = 0 ∨ θ s b z = 1) :
    ∃ u' θ', (∀ b z, θ' b z = 0 ∨ θ' b z = 1) ∧ ∀ x : ∀ v, Fin (m * ν) → X v,
      (T.tensorPower (m * ν)).abelian_heights_le_lem u' θ' x =
        ∏ s, (T.tensorPower ν).abelian_heights_le_lem (u s) (θ s) fun v i => x v (finProdFinEquiv (s, i)) :=
  CoreArithmeticNs3704.prod_eq_lem_446 T m ν u θ hθ

end ConvexMeasureNs1988

def IsAbsLePred4 (node : A → B) (pos : A → EuclideanPlaneR2) (b : B) : Set EuclideanPlaneR2 := pos '' {a | node a = b}

variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)]
  [Fintype A] [DecidableEq A] [Fintype M] {G : ℝ}

namespace TensorLiouvilleExtNs
variable (ψ : TensorLiouvilleExtNs P B G)

theorem tensor_liouville_le_lem_6 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) : 0 ≤ ψ.val T y :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_6 ψ T y
theorem pow (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (n : ℕ) : ψ.val (T.tensorPower n) y = n * ψ.val T y :=
  CoreArithmeticNs3704.pow ψ T y n
theorem tensor_liouville_le_lem_64 (T : ConvexMeasureNs1988 B Z W V X) (y : V → P) (u : B → Z → W) (θ : B → Z → ℚ) :
    ψ.val (ConvexMeasureNs1988.coreArithmeticDef_2494 B (T.abelian_heights_le_lem u θ)) y ≤ ψ.val T y :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_64 ψ T y u θ
theorem core_arithmetic_eq_lem_24816 (hG : 0 < G) : ∃ F : LogPlacedTensorCost P, ψ.SchemesCurvesNs66 F id id :=
  CoreArithmeticNs3704.core_arithmetic_eq_lem_24816 ψ hG
set_option linter.unusedVariables false in
theorem log_card_sum_eq_lem_22 (hG : 0 < G) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P) (node : A → B)
    (pos : A → P) (MatrixLinearNs2340 : B → Finset M) (hM : ∀ b, (MatrixLinearNs2340 b).Nonempty) :
    ψ.val (T.coreArithmeticDef_88 node MatrixLinearNs2340) (Sum.elim y pos) =
      ψ.val T y + ∑ b, ψ.I b (fun a : {a // node a = b} => pos a) * Real.log (MatrixLinearNs2340 b).card :=
  CoreArithmeticNs3704.log_card_sum_eq_lem_22 ψ h0 y node pos MatrixLinearNs2340 hM
theorem tensor_liouville_le_lem_266 {A' : Type} [Fintype A'] [DecidableEq A'] (b : B) (pos : A → P) (f : A' → A) :
    ψ.I b (pos ∘ f) ≤ ψ.I b pos :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_266 ψ b pos f
theorem tensor_liouville_le_lem_164 {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos : A → P) : F.g pos ≤ ψ.I b pos :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_164 ψ hF b pos
theorem tensor_liouville_le_lem_28 (hG : 0 < G) {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) [Nonempty A] (b : B)
    (pos : A → P) (q : P) :
    ψ.I b (fun o : Option A => o.elim q pos) ≤
      ψ.I b pos + (F.g (fun o : Option A => o.elim q pos) - F.g pos) :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_28 ψ hG hF b pos q
set_option linter.unusedVariables false in
theorem sum_le_lem_890 (hG : 0 < G) {F : LogPlacedTensorCost P} (hF : ψ.SchemesCurvesNs66 F id id) (b : B) (pos pos' : A → P) :
    ψ.I b pos' ≤ ψ.I b pos + ∑ a, F.d (pos a) (pos' a) :=
  CoreArithmeticNs3704.sum_le_lem_890 ψ hF b pos pos'

theorem tendsto_eq_lem_416 {ι : Type} (hG : 0 < G) (𝒰 : Ultrafilter ι) (Ψ : ι → TensorLiouvilleExtNs P B G) :
    ∃ ψ : TensorLiouvilleExtNs P B G,
    ∀ {Z W V : Type} {X : V → Type} [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
    [∀ v, Fintype (X v)] (T : ConvexMeasureNs1988 B Z W V X)
      (y : V → P), Tendsto (fun i => (Ψ i).val T y) 𝒰 (𝓝 (ψ.val T y)) :=
  CoreArithmeticNs3704.tendsto_eq_lem_416 hG 𝒰 Ψ
end TensorLiouvilleExtNs

section ext
variable {Q P₀ : Type} (F : LogPlacedTensorCost Q) (ι : P₀ → Q) (h_ne_zero_hyp_1506 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g (ι ∘ y) ≤ G)
include h_ne_zero_hyp_1506 hG

theorem tensor_liouville_le_lem_130 [Nonempty V] {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B)
    (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, IsCoreArithmeticPropPred92 F (T.tensorPower n) (ι ∘ y) node (ι ∘ pos) (n * s) r) :
    ∃ ψ : TensorLiouvilleExtNs P₀ B G, ψ.SchemesCurvesNs66 F ι id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_130 h_ne_zero_hyp_1506 (F := F.tensorLiouvilleDef_10 ι) hG h0 y node pos s r fun n M _ MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem => by
    rw [LogPlacedTensorCost.tensor_liouville_eq_lem_760, Sum.comp_elim]; exact h n M MatrixLinearNs2340 u θ coeff_ne_zero_of_val_lem

theorem tensor_liouville_le_lem_224 {J : Type} [Fintype J] (p₀ : P₀) {T : ConvexMeasureNs1988 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → IsCoreArithmeticEqPred1020 y φ → coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ) ≠ 0 →
      F.val (core_arithmetic_eq_lem_4396 (coreArithmeticDef_2140 y φ ((T.tensorPower n).abelian_heights_le_lem u θ)) fun v => ι ((y v).elim id fun _ => p₀)) ≤
        n * s) :
    ∃ ψ : TensorLiouvilleExtNs (P₀ ⊕ J) B G, ψ.SchemesCurvesNs66 F ι Sum.inl ∧ ψ.val T y ≤ s :=
  CoreArithmeticNs3704.tensor_liouville_le_lem_224 h_ne_zero_hyp_1506 (F := F.tensorLiouvilleDef_10 ι) hG p₀ h0 y s h
end ext

end PlacedTensorLiouville.LiouvilleMeasureExtraction
