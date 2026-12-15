module

public import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiChainSumEqPred36
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs36CombinatoricsGraphEqPart2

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
  let ⟨x, hx⟩ := Function.ne_iff.mp hT; ⟨⟨x, hx⟩⟩

theorem combinatorics_graph_ne_zero_lem_112 (hT : T ≠ 0) : wittSubspaceDef_20 T ≠ 0 :=
  fun h => (combinatorics_graph_eq_lem_5106 hT).elim fun x => x.2 (congrFun h x)

theorem combinatorics_graph_eq_lem_2760 {x x' : CombinatoricsGraphNs422 T} (h : ∀ v, convex_measure_eq_lem_6218 T v x x') : x = x' := Subtype.ext (funext h)

private theorem combinatorics_graph_eq_lem_6010 {P : Type} [Fintype P] (π : P → V) :
    (tensorLiouvilleDef_128 (wittSubspaceDef_20 T) fun p x => x.1 (π p)) = tensorLiouvilleDef_128 T fun p x => x (π p) := by
  funext z
  unfold tensorLiouvilleDef_128 wittSubspaceDef_20
  rw [← sum_filter_of_ne (p := (T · ≠ 0)) fun x _ => mt fun h => by simp [h],
    ← sum_subtype_eq_sum_filter, subtype_univ]

open Classical in
private theorem combinatorics_graph_eq_lem_1698 : tensorLiouvilleDef_128 T (fun v (x : ∀ v, X v) => x v) = T := by
  funext z
  refine (Fintype.sum_eq_single z fun x hx => ?_).trans (by simp)
  exact if_neg fun h => hx (funext h).symm

variable (G : Flat)

theorem combinatorics_graph_eq_lem_5184 [Nonempty V] (y : V → EuclideanPlaneR2) : G.val (core_arithmetic_eq_lem_4396 T y) = coreArithmeticDef_842 G (wittSubspaceDef_20 T) y (convex_measure_eq_lem_6218 T) := by
  have h := core_arithmetic_eq_lem_20970 G (wittSubspaceDef_20 T) (fun v x => x.1 v) y
  rwa [combinatorics_graph_eq_lem_6010, combinatorics_graph_eq_lem_1698] at h

theorem combinatorics_graph_eq_lem_5746 [Nonempty V] {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
    (y : V × A → EuclideanPlaneR2) :
    G.val (core_arithmetic_eq_lem_4396 (IsSumEqPred36 T A) y) = coreArithmeticDef_842 G (wittSubspaceDef_20 T) y fun p => convex_measure_eq_lem_6218 T p.1 := by
  have h : IsSumEqPred36 T A = tensorLiouvilleDef_128 T fun (p : V × A) x => x p.1 :=
    funext fun z => sum_congr rfl fun x _ => core_arithmetic_eq_lem_6280 Iff.rfl
  rw [h, ← combinatorics_graph_eq_lem_6010 Prod.fst]
  apply core_arithmetic_eq_lem_20970

section chain
variable {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)]
  {T : (∀ v, X v) → ℚ} {ξ : E → ℝ} {Y : ℝ} {Γ : Type} [Group Γ]
  {ρ : ∀ v, Γ →* Equiv.Perm (X v)}

theorem card_eq_lem_630 (T : (∀ v, X v) → ℚ) (v : Bool ⊕ E) :
    IsLogAbsExistsPred10 T v = core_arithmetic_prop_lem_58 (convex_measure_eq_lem_6218 T v) := by
  unfold IsLogAbsExistsPred10 core_arithmetic_prop_lem_58
  congr 2
  rw [← Nat.card_eq_finsetCard]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => by simp)).trans
    (Nat.card_congr (Setoid.quotientKerEquivRange fun x : CombinatoricsGraphNs422 T => x.1 v)).symm

@[reducible] def combinatoricsGraphDef_300 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) : MulAction Γ (CombinatoricsGraphNs422 T) where
  smul g x := ⟨fun v => ρ v g (x.1 v), (h.inv g x.1).trans_ne x.2⟩
  one_smul x := Subtype.ext (funext fun v => by change ρ v 1 _ = _; rw [map_one]; rfl)
  mul_smul g g' x :=
    Subtype.ext (funext fun v => by change ρ v (g * g') _ = _; rw [map_mul]; rfl)

theorem combinatorics_graph_le_lem_2330 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (e : E) :
    convex_measure_eq_lem_6218 T (.inl false) ≤ convex_measure_eq_lem_6218 T (.inr e) :=
  fun x x' hx => h.core_arithmetic_prop_lem_212 x.1 x'.1 x.2 x'.2 hx e

theorem combinatorics_graph_le_lem_920 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) {e e' : E} (he : ξ e ≤ ξ e') :
    convex_measure_eq_lem_6218 T (.inr e) ≤ convex_measure_eq_lem_6218 T (.inr e') :=
  fun x x' hx => h.chain x.1 x'.1 x.2 x'.2 e e' he hx

theorem matrix_ne_zero_lem_66 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (g : Γ) (x : CombinatoricsGraphNs422 T) :
    letI := combinatoricsGraphDef_300 h; wittSubspaceDef_20 T (g • x) = wittSubspaceDef_20 T x :=
  h.inv g x.1

theorem combinatorics_graph_eq_lem_4460 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := combinatoricsGraphDef_300 h; CombinatoricsGraphNs352 Γ (convex_measure_eq_lem_6218 T v) :=
  fun g _ _ hx => congrArg (ρ v g) hx

theorem combinatorics_graph_eq_lem_6192 (h : CombinatoricsGraphChainNs2 T ξ Y Γ ρ) (v : Bool ⊕ E) :
    letI := combinatoricsGraphDef_300 h; CombinatoricsGraphNs28 Γ (convex_measure_eq_lem_6218 T v) := by
  letI := combinatoricsGraphDef_300 h
  have ho (s : Bool) : CombinatoricsGraphNs28 Γ (convex_measure_eq_lem_6218 T (.inl s)) := fun x x' => h.trans s x.1 x'.1 x.2 x'.2
  rcases v with s | e
  exacts [ho s, (ho false).mono (combinatorics_graph_le_lem_2330 h e)]

end chain

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CombinatoricsGraphNs36
