module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainSumEqPred36
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphEq

@[expose] public section

set_option linter.unusedSectionVars false

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
open Flat (PolynomialRingsNs1990)
variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]

abbrev CombinatoricsGraphNs422 (T : (∀ v, X v) → ℚ) : Type := {x // T x ≠ 0}

def wittSubspaceDef_20 (T : (∀ v, X v) → ℚ) (x : CombinatoricsGraphNs422 T) : ℚ := T x.1

def convex_measure_eq_lem_6218 (T : (∀ v, X v) → ℚ) (v : V) : Setoid (CombinatoricsGraphNs422 T) := Setoid.ker fun x => x.1 v

variable {T : (∀ v, X v) → ℚ}

theorem combinatorics_graph_eq_lem_5106 (hT : T ≠ 0) : Nonempty (CombinatoricsGraphNs422 T) :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; ⟨⟨x, hx⟩⟩

theorem combinatorics_graph_ne_zero_lem_112 (hT : T ≠ 0) : wittSubspaceDef_20 T ≠ 0 :=
  let ⟨x, hx⟩ := Function.ne_iff.1 hT; Function.ne_iff.2 ⟨⟨x, hx⟩, hx⟩

theorem combinatorics_graph_eq_lem_2760 {x x' : CombinatoricsGraphNs422 T} (h : ∀ v, convex_measure_eq_lem_6218 T v x x') : x = x' := Subtype.ext (funext h)

private theorem combinatorics_graph_eq_lem_6010 {P : Type} [Fintype P] (π : P → V) :
    (tensorLiouvilleDef_128 (wittSubspaceDef_20 T) fun p x => x.1 (π p)) = tensorLiouvilleDef_128 T fun p x => x (π p) := by
  classical
  funext z
  rw [tensorLiouvilleDef_128, tensorLiouvilleDef_128, ← sum_filter_of_ne (s := univ) (p := fun x => T x ≠ 0) fun x _ hx h0 => hx (by simp [h0])]
  rw [sum_subtype (p := fun x => T x ≠ 0) (F := inferInstance) _ fun x => by simp]
  rfl

variable (G : Flat)

theorem combinatorics_graph_eq_lem_5184 [Nonempty V] (y : V → EuclideanPlaneR2) : G.val (core_arithmetic_eq_lem_4396 T y) = coreArithmeticDef_842 G (wittSubspaceDef_20 T) y (convex_measure_eq_lem_6218 T) := by
  have h : (tensorLiouvilleDef_128 T fun v x => x v) = T := funext fun z => by
    rw [tensorLiouvilleDef_128, sum_eq_single z (fun x _ hx => ite_eq_right fun hz => hx (funext hz).symm) (by simp)]
    simp
  conv_lhs => rw [← h, ← combinatorics_graph_eq_lem_6010 fun v => v, core_arithmetic_eq_lem_20970]
  rfl

theorem combinatorics_graph_eq_lem_5746 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] (y : V × A → EuclideanPlaneR2) :
    G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) y) = coreArithmeticDef_842 G (wittSubspaceDef_20 T) y fun p => convex_measure_eq_lem_6218 T p.1 := by
  have h : IsSumEqPred36 T A = tensorLiouvilleDef_128 T fun p x => x p.1 := funext fun z => sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 Iff.rfl
  rw [h, ← combinatorics_graph_eq_lem_6010 Prod.fst, core_arithmetic_eq_lem_20970]
  rfl

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ}
  {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ] {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem card_eq_lem_630 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) : IsLogAbsExistsPred10 T v = core_arithmetic_prop_lem_58 (convex_measure_eq_lem_6218 T v) := by
  classical
  rw [IsLogAbsExistsPred10, core_arithmetic_prop_lem_58, convex_measure_eq_lem_6218, Nat.card_congr (Setoid.quotientKerEquivRange _), ← Fintype.card_subtype,
    ← Nat.card_eq_fintype_card]
  congr 2
  exact Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)

@[reducible] def combinatoricsGraphDef_300 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) : MulAction Γ (CombinatoricsGraphNs422 T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x := Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem combinatorics_graph_le_lem_2330 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (e : E) : convex_measure_eq_lem_6218 T (.inl false) ≤ convex_measure_eq_lem_6218 T (.inr e) :=
  fun x x' hx => h.core_arithmetic_prop_lem_212 x.1 x'.1 x.2 x'.2 hx e

theorem combinatorics_graph_le_lem_920 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') : convex_measure_eq_lem_6218 T (.inr e) ≤ convex_measure_eq_lem_6218 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem matrix_ne_zero_lem_66 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (g : Γ) (x : CombinatoricsGraphNs422 T) :
    letI := combinatoricsGraphDef_300 h; wittSubspaceDef_20 T (g • x) = wittSubspaceDef_20 T x := h.inv g x.1

theorem combinatorics_graph_eq_lem_4460 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := combinatoricsGraphDef_300 h; CombinatoricsGraphNs352 Γ (convex_measure_eq_lem_6218 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem combinatorics_graph_eq_lem_6192 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (v : Bool ⊕ E) : letI := combinatoricsGraphDef_300 h; CombinatoricsGraphNs28 Γ (convex_measure_eq_lem_6218 T v) := by
  let := combinatoricsGraphDef_300 h
  have end' : ∀ s, CombinatoricsGraphNs28 Γ (convex_measure_eq_lem_6218 T (.inl s)) := fun s x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [end' s, (end' false).mono (combinatorics_graph_le_lem_2330 h e)]

end chain

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
