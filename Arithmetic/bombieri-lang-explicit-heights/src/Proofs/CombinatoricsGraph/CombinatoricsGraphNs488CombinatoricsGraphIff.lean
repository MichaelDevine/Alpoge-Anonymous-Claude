module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs488AbelianHeightsNs16
public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs3844

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

lemma combinatorics_graph_iff_lem_292 {α β : Type} [LT α] [LT β] (a a' : α) (b b' : β) :
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := Prod.Lex.toLex_lt_toLex

lemma combinatorics_graph_eq_lem_4872 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : AbelianHeightsNs16 f σ) (b i) (c : Fin n)
    (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j)) (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  obtain rfl | l := i.le_last.eq_or_lt
  · rfl
  refine ((H _ _ ((combinatorics_graph_iff_lem_292 ..).2 (.inr ⟨rfl, l⟩))).resolve_left fun o => ?_).1
  have place : ∀ j, ∃ u, σ (toLex (b, u)) = toLex (c, j) ∧ u ≠ .last β := fun j => by
    obtain ⟨⟨a, u⟩, e⟩ := σ.surjective (toLex (c, j))
    change σ (toLex (a, u)) = _ at e
    have a1 := H (toLex (a, u)) (toLex (b, i))
    have a2 := H (toLex (b, .last β)) (toLex (a, u))
    rw [e, h2, combinatorics_graph_iff_lem_292] at a1 a2
    have := (h1 j).not_gt
    obtain rfl : a = b := by grind
    exact ⟨u, e, fun r => o.ne (by rw [← r, e, h2])⟩
  choose π p1 p2 using place
  obtain ⟨j, e⟩ := Finite.surjective_of_injective (f := π) (fun j j' e =>
    congrArg Prod.snd ((p1 j).symm.trans (e ▸ p1 j') : (c, j) = (c, j'))) (.last β)
  exact p2 j e

variable {G B β L h : ℕ} {Kv : Type}

abbrev CombinatoricsGraphNs544 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev CoreArithmeticNs226 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev AbelianHeightsNs314 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev MatrixLinearNs1568 (G B β : ℕ) := AbelianHeightsNs314 G B ×ₗ Fin (β + 1)

def IsCombinatoricsGraphIffPred (r : Fin L) (v : CombinatoricsGraphNs544 L h Kv → F) : ℕ := matrixDef_726 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → CombinatoricsGraphNs544 L h Kv → F} {Y : I' → CombinatoricsGraphNs544 L h Kv → F} {src : I' → I}

lemma combinatorics_graph_iff_lem_220 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) : CoreArithmeticNs3844 Y ↔ CoreArithmeticNs3844 X := by
  refine ⟨fun H p q => ?_, fun H p q a b => ?_⟩
  · obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    rw [e, e']
    exact H p' q'
  · have := H (src p) (src q)
    rw [← h1 p a, ← h1 q b] at this
    exact this a b

lemma combinatorics_graph_le_lem_1044 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      IsCombinatoricsGraphIffPred r (Y p) ≤ IsCombinatoricsGraphIffPred r (Y q) ∧ (IsCombinatoricsGraphIffPred r (Y p) = IsCombinatoricsGraphIffPred r (Y q) → src p < src q))
    (c : MatrixLinearNs42 (r.1 + 1 ≤ ·.1.1) X) : MatrixLinearNs42 (r.1 ≤ ·.1.1) Y := by
  intro p q u l1 sqrtNormIntegralDef a1 a2 a3 polynomial_rings_le_lem_1128 ⟨t, j⟩ ht
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := h2 p q l1 a1 a2
  obtain ⟨polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := h2 q u sqrtNormIntegralDef a2 a3
  have e : IsCombinatoricsGraphIffPred r (Y p) = IsCombinatoricsGraphIffPred r (Y u) := congrArg matrixDef_726 (funext fun b => polynomial_rings_le_lem_1128 (r, b) le_rfl)
  obtain e' | ht := ht.eq_or_lt
  · obtain rfl : r = t := Fin.ext e'
    exact congrFun (inj_eq_lem_192 (mvpoly_poly_eq_lem_1986.antisymm (e ▸ polynomial_rings_eq_lem_3516))) j
  have := c _ _ _ (polynomial_rings_eq_lem_4406 (by omega)) (polynomial_rings_exists_lem_690 (by omega))
  rw [← h1 p a1, ← h1 q a2, ← h1 u a3] at this
  exact this a1 a2 a3 (fun t o => polynomial_rings_le_lem_1128 t (Nat.le_of_succ_le o)) _ ht
end

lemma combinatorics_graph_le_lem_1846 : B + 1 ≤ 2 ^ h + B + 1 := by simp

def ext (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g : Fin (G + 1)) (y : CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => normDef_18 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma combinatorics_graph_eq_lem_3602 (g : Fin (G + 1)) (y : CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv) : LinearRecurrenceNs152 (ext · g y) :=
  LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const _

lemma combinatorics_graph_eq_lem_4490 (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE combinatorics_graph_le_lem_1846 b, i), t) = x (toLex (toLex (g, b), i), t) := dite_eq_left b.2

lemma combinatorics_graph_eq_lem_4684 (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => normDef_18 h (b.1 - (B + 1)) t.2) 0 := dite_eq_right (not_lt.2 o)

structure bitonicNetworkValid (r : Fin L) (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (σ : Fin (G + 1) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β))
    (a : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → CombinatoricsGraphNs544 L h Kv → F) (ρ : Equiv.Perm (AbelianHeightsNs314 G (2 ^ h + B))) : Prop where
  hσ : ∀ g, AbelianHeightsNs16 (fun p => IsCombinatoricsGraphIffPred r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : AbelianHeightsNs16 (fun u => IsCombinatoricsGraphIffPred r (a u (.last β))) ρ

namespace bitonicNetworkValid
variable {r : Fin L} {x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F} {σ : Fin (G + 1) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β)}
  {a : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → CombinatoricsGraphNs544 L h Kv → F} {ρ : Equiv.Perm (AbelianHeightsNs314 G (2 ^ h + B))}
  (P : bitonicNetworkValid r x σ a ρ)
include P

lemma core_arithmetic_eq_lem_15082 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE combinatorics_graph_le_lem_1846 c, j) := by
  rw [P.ha] at o
  generalize σ _ _ = y at o ⊢
  exact ⟨⟨y.1, not_le.1 fun q => zero_ne_one ((combinatorics_graph_eq_lem_4684 _ _ _ _ _ q).symm.trans o)⟩, y.2, rfl⟩

lemma combinatorics_graph_eq_lem_872 {u i} (o : a u i (.inr none) = 1) : IsCombinatoricsGraphIffPred r (a u i) = IsCombinatoricsGraphIffPred r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := toLex.surjective u
  obtain ⟨c, j, e⟩ := P.core_arithmetic_eq_lem_15082 o
  have lt : IsCombinatoricsGraphIffPred r (a (toLex (g, b)) i) < 2 ^ h := sum_lt_lem_102 _
  rw [P.ha, P.ha]
  refine combinatorics_graph_eq_lem_4872 (P.hσ g) b i ⟨IsCombinatoricsGraphIffPred r (a (toLex (g, b)) i) + (B + 1), by omega⟩
    (fun k => e.trans_lt ((combinatorics_graph_iff_lem_292 ..).2 (.inl (Nat.lt_add_left _ c.2)))) fun k => ?_
  rw [← P.ha]
  refine (congrArg matrixDef_726 (funext fun t => (combinatorics_graph_eq_lem_4684 _ _ _ _ _ (by simp; omega)).trans ?_)).trans (abs_le_lem_134 lt)
  simp only [Sum.elim_inl, Nat.add_sub_cancel]

lemma order {p q : MatrixLinearNs1568 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : IsCombinatoricsGraphIffPred r (a (ρ p.1) p.2) < IsCombinatoricsGraphIffPred r (a (ρ q.1) q.2) ∨
      IsCombinatoricsGraphIffPred r (a (ρ p.1) p.2) = IsCombinatoricsGraphIffPred r (a (ρ q.1) q.2) ∧ toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  rw [P.combinatorics_graph_eq_lem_872 a1, P.combinatorics_graph_eq_lem_872 a2, combinatorics_graph_iff_lem_292]
  rcases (combinatorics_graph_iff_lem_292 p.1 q.1 p.2 q.2).1 l with o | o
  · exact (P.hρ _ _ o).imp id (.imp id .inl)
  · exact .inr ⟨o.1 ▸ rfl, .inr ⟨o.1 ▸ rfl, o.2⟩⟩

lemma combinatorics_graph_lt_lem_2 : ∃ src : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → MatrixLinearNs1568 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → IsCombinatoricsGraphIffPred r (a u i) = IsCombinatoricsGraphIffPred r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! artin_galois_le_lem_2234 sum_eq_lem_636 k using fun g b i => P.core_arithmetic_eq_lem_15082 (g := g) (b := b) (i := i)
  refine ⟨fun u i => toLex (toLex (u.1, artin_galois_le_lem_2234 u.1 u.2 i), sum_eq_lem_636 u.1 u.2 i), fun u i o => ?_, fun u i v j a1 a2 e l => ?_⟩
  · exact (P.ha ..).trans ((congrArg _ (k _ _ _ o)).trans (funext fun t => combinatorics_graph_eq_lem_4490 ..))
  obtain ⟨⟨γ, u⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨γ', v⟩, rfl⟩ := toLex.surjective v
  simp only [combinatorics_graph_iff_lem_292, toLex_inj, Prod.mk.injEq] at l ⊢
  by_cases q : γ < γ'
  · exact .inl (.inl q)
  obtain rfl : γ = γ' := by tauto
  rw [P.ha, P.ha] at e
  have := ((P.hσ γ (toLex (u, i)) (toLex (v, j)) ((combinatorics_graph_iff_lem_292 ..).2 (by tauto))).resolve_left e.not_lt).2
  rw [k _ _ _ a1, k _ _ _ a2, combinatorics_graph_iff_lem_292] at this
  exact this.imp (fun o => .inr ⟨rfl, o⟩) fun o => ⟨⟨rfl, Fin.castLE_injective _ o.1⟩, o.2⟩

lemma combinatorics_graph_eq_lem_462 (p : MatrixLinearNs1568 G B β) : ∃ u : MatrixLinearNs1568 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨y, e⟩ := (σ p.1.1).surjective (toLex (Fin.castLE combinatorics_graph_le_lem_1846 p.1.2, p.2))
  obtain ⟨g, e'⟩ := ρ.surjective (toLex (p.1.1, y.1))
  exact ⟨(g, y.2), (e' ▸ (P.ha ..).trans ((congrArg _ e).trans (funext fun t => combinatorics_graph_eq_lem_4490 ..))).symm⟩

theorem spec : (CoreArithmeticNs3844 (fun p : MatrixLinearNs1568 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ CoreArithmeticNs3844 x.curry) ∧
    (MatrixLinearNs42 (r.1 + 1 ≤ ·.1.1) x.curry → MatrixLinearNs42 (r.1 ≤ ·.1.1) fun p : MatrixLinearNs1568 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, s1, s2⟩ := P.combinatorics_graph_lt_lem_2
  refine ⟨combinatorics_graph_iff_lem_220 (fun p => s1 _ _) P.combinatorics_graph_eq_lem_462, combinatorics_graph_le_lem_1044 r (fun p => s1 _ _) fun p q l a1 a2 => ?_⟩
  have o := P.order l a1 a2
  exact ⟨o.elim (·.le) (·.1.le), fun e => s2 _ _ _ _ a1 a2 e (o.resolve_left e.not_lt).2⟩
end bitonicNetworkValid

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
