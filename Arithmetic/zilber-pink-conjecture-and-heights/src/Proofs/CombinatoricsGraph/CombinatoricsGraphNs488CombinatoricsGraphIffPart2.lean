module

public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs488AbelianHeightsNs16Part2
public import Proofs.CoreArithmetic.CombinatoricsGraphNs488CoreArithmeticNs3844Part2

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
    toLex (a, b) < toLex (a', b') ↔ a < a' ∨ a = a' ∧ b < b' := by
  exact Prod.Lex.toLex_lt_toLex

private lemma convexMeasureDef_36 {α : Type} (u : Lex α) : ∃ s, u = toLex s := ⟨_, (toLex_ofLex u).symm⟩

lemma combinatorics_graph_eq_lem_4872 {n β : ℕ} {f : Fin n ×ₗ Fin (β + 1) → ℕ} {σ : Equiv.Perm _} (H : AbelianHeightsNs16 f σ) (b i)
    (c : Fin n) (h1 : ∀ j, σ (toLex (b, i)) < toLex (c, j))
    (h2 : ∀ j, f (toLex (c, j)) = f (σ (toLex (b, i)))) :
    f (σ (toLex (b, i))) = f (σ (toLex (b, .last β))) := by
  by_contra coeff_ne_zero_of_val_lem
  have hl := (H (toLex (b, i)) (toLex (b, .last β)) ((combinatorics_graph_iff_lem_292 _ _ _ _).2
    (.inr ⟨rfl, (Fin.le_last i).lt_of_ne fun e => coeff_ne_zero_of_val_lem (e ▸ rfl)⟩))).resolve_right (coeff_ne_zero_of_val_lem ·.1)
  have key : ∀ j, ∃ u : Fin (β + 1), u ≠ .last β ∧ σ (toLex (b, u)) = toLex (c, j) := by
    intro j
    obtain ⟨⟨p, u⟩, hp⟩ := convexMeasureDef_36 (σ.symm (toLex (c, j)))
    rw [Equiv.symm_apply_eq, eq_comm] at hp
    have e := hp ▸ h2 j
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, i)) with l | l | l
    · rcases H _ _ l with d | d
      · omega
      · exact absurd (hp ▸ d.2) (h1 j).not_gt
    · exact absurd (hp ▸ l ▸ h1 j) (lt_irrefl _)
    rcases lt_trichotomy (toLex (p, u)) (toLex (b, .last β)) with m | m | m
    · rw [combinatorics_graph_iff_lem_292] at l m
      obtain rfl : p = b := by grind
      exact ⟨u, by grind, hp⟩
    · rw [m] at e; omega
    · have := H _ _ m; omega
  choose u hu hσ using key
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (f := u) (fun j j' e =>
    congrArg Prod.snd (toLex.injective ((hσ j).symm.trans (e ▸ hσ j')))) (.last β)
  exact hu j hj

variable {G B β L h : ℕ} {Kv : Type}

abbrev CombinatoricsGraphNs544 (L h : ℕ) (Kv : Type) := Fin L × Fin h ⊕ Option Kv
abbrev CoreArithmeticNs226 (B β : ℕ) := Fin (B + 1) ×ₗ Fin (β + 1)
abbrev AbelianHeightsNs314 (G B : ℕ) := Fin (G + 1) ×ₗ Fin (B + 1)
abbrev MatrixLinearNs1568 (G B β : ℕ) := AbelianHeightsNs314 G B ×ₗ Fin (β + 1)

def IsCombinatoricsGraphIffPred (r : Fin L) (v : CombinatoricsGraphNs544 L h Kv → F) : ℕ := matrixDef_726 fun b => v (.inl (r, b))

section
variable {I I' : Type} {X : I → CombinatoricsGraphNs544 L h Kv → F} {Y : I' → CombinatoricsGraphNs544 L h Kv → F} {src : I' → I}

lemma combinatorics_graph_iff_lem_220 (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p)) (h2 : ∀ p, ∃ q, X p = Y q) :
    CoreArithmeticNs3844 Y ↔ CoreArithmeticNs3844 X := by
  constructor
  · intro c p q hp hq ht
    obtain ⟨p', e⟩ := h2 p
    obtain ⟨q', e'⟩ := h2 q
    simp only [e, e'] at hp hq ht ⊢
    exact c p' q' hp hq ht
  · intro c p q hp hq ht
    have e := h1 p hp
    have e' := h1 q hq
    simp only [e, e'] at hp hq ht ⊢
    exact c _ _ hp hq ht

lemma combinatorics_graph_le_lem_1044 [LT I] [LT I'] (r : Fin L) (h1 : ∀ p, Y p (.inr none) = 1 → Y p = X (src p))
    (h2 : ∀ p q, p < q → Y p (.inr none) = 1 → Y q (.inr none) = 1 →
      IsCombinatoricsGraphIffPred r (Y p) ≤ IsCombinatoricsGraphIffPred r (Y q) ∧ (IsCombinatoricsGraphIffPred r (Y p) = IsCombinatoricsGraphIffPred r (Y q) → src p < src q))
    (c : MatrixLinearNs42 (r.1 + 1 ≤ ·.1.1) X) : MatrixLinearNs42 (r.1 ≤ ·.1.1) Y := by
  intro p q u polynomialRingsDef_1072 artin_galois_le_lem_2710 hp hq hu e ⟨t, b⟩ ht
  have h_step_hyp_28506 : IsCombinatoricsGraphIffPred r (Y p) = IsCombinatoricsGraphIffPred r (Y u) := congrArg matrixDef_726 (funext fun b => e _ le_rfl)
  obtain ⟨d1, s1⟩ := h2 p q polynomialRingsDef_1072 hp hq
  obtain ⟨d2, s2⟩ := h2 q u artin_galois_le_lem_2710 hq hu
  have dpq : IsCombinatoricsGraphIffPred r (Y p) = IsCombinatoricsGraphIffPred r (Y q) := by omega
  rcases Nat.eq_or_lt_of_le ht with h | h
  · obtain rfl : t = r := Fin.ext h.symm
    exact congrFun (inj_eq_lem_192 dpq) b
  · have a1 := s1 dpq
    have a2 := s2 (by omega)
    simp only [h1 p hp, h1 q hq, h1 u hu] at hp hq hu e ⊢
    exact c _ _ _ a1 a2 hp hq hu (fun t ht => e t (Nat.le_of_succ_le ht)) (t, b) h
end

lemma combinatorics_graph_le_lem_1846 : B + 1 ≤ 2 ^ h + B + 1 :=
  Nat.succ_le_succ (Nat.le_add_left _ _)

def ext (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g : Fin (G + 1)) (y : CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv) : F :=
  if o : (ofLex y.1).1.1 < B + 1 then x (toLex (toLex (g, ⟨_, o⟩), (ofLex y.1).2), y.2)
  else y.2.elim (fun t => normDef_18 h ((ofLex y.1).1.1 - (B + 1)) t.2) 0

lemma combinatorics_graph_eq_lem_3602 (g : Fin (G + 1)) (y : CoreArithmeticNs226 (2 ^ h + B) β × CombinatoricsGraphNs544 L h Kv) : LinearRecurrenceNs152 (ext · g y) := by
  unfold ext; exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.const _

lemma combinatorics_graph_eq_lem_4490 (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g) (b : Fin (B + 1)) (i t) :
    ext x g (toLex (Fin.castLE combinatorics_graph_le_lem_1846 b, i), t) = x (toLex (toLex (g, b), i), t) := by
  simp [ext, b.isLt]

lemma combinatorics_graph_eq_lem_4684 (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g b i t) (o : B < b.1) :
    ext x g (toLex (b, i), t) = t.elim (fun t => normDef_18 h (b.1 - (B + 1)) t.2) 0 := by
  simp [ext, show ¬ (b : ℕ) < B + 1 by omega]

private lemma combinatorics_graph_eq_lem_5854 (r : Fin L) (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F) (g) (b : Fin (2 ^ h + B + 1))
    (j) (o : B < b.1) (hb : b.1 - (B + 1) < 2 ^ h) :
    IsCombinatoricsGraphIffPred r ((ext x g).curry (toLex (b, j))) = b.1 - (B + 1) := by
  unfold IsCombinatoricsGraphIffPred
  simp only [Function.curry, combinatorics_graph_eq_lem_4684 x g b j _ o, Sum.elim_inl]
  exact abs_le_lem_134 hb

structure bitonicNetworkValid (r : Fin L) (x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F)
    (σ : Fin (G + 1) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β))
    (a : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → CombinatoricsGraphNs544 L h Kv → F) (ρ : Equiv.Perm (AbelianHeightsNs314 G (2 ^ h + B))) :
    Prop where
  hσ : ∀ g, AbelianHeightsNs16 (fun p => IsCombinatoricsGraphIffPred r ((ext x g).curry p)) (σ g)
  ha : ∀ g b i, a (toLex (g, b)) i = (ext x g).curry (σ g (toLex (b, i)))
  hρ : AbelianHeightsNs16 (fun u => IsCombinatoricsGraphIffPred r (a u (.last β))) ρ

namespace bitonicNetworkValid
variable {r : Fin L} {x : MatrixLinearNs1568 G B β × CombinatoricsGraphNs544 L h Kv → F}
  {σ : Fin (G + 1) → Equiv.Perm (CoreArithmeticNs226 (2 ^ h + B) β)}
  {a : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → CombinatoricsGraphNs544 L h Kv → F} {ρ : Equiv.Perm (AbelianHeightsNs314 G (2 ^ h + B))}
  (P : bitonicNetworkValid r x σ a ρ)
include P

lemma core_arithmetic_eq_lem_15082 {g b i} (o : a (toLex (g, b)) i (.inr none) = 1) :
    ∃ (c : Fin (B + 1)) (j : Fin (β + 1)), σ g (toLex (b, i)) = toLex (Fin.castLE combinatorics_graph_le_lem_1846 c, j) := by
  rw [P.ha] at o
  obtain ⟨⟨b', j⟩, hs⟩ : ∃ q, σ g (toLex (b, i)) = toLex q := ⟨_, (toLex_ofLex _).symm⟩
  by_cases hb : b'.1 < B + 1
  · exact ⟨⟨b'.1, hb⟩, j, hs⟩
  · simp [Function.curry, hs, combinatorics_graph_eq_lem_4684 x g b' j _ (show B < b'.1 by omega)] at o

lemma combinatorics_graph_eq_lem_872 {u i} (o : a u i (.inr none) = 1) : IsCombinatoricsGraphIffPred r (a u i) = IsCombinatoricsGraphIffPred r (a u (.last β)) := by
  obtain ⟨⟨g, b⟩, rfl⟩ := convexMeasureDef_36 u
  obtain ⟨c, j, hc⟩ := P.core_arithmetic_eq_lem_15082 o
  have hd : IsCombinatoricsGraphIffPred r (a (toLex (g, b)) i) < 2 ^ h := sum_lt_lem_102 _
  rw [P.ha, P.ha]
  rw [P.ha] at hd
  refine combinatorics_graph_eq_lem_4872 (P.hσ g) b i ⟨B + 1 + IsCombinatoricsGraphIffPred r ((ext x g).curry (σ g (toLex (b, i)))), by omega⟩
    (fun j' => ?_) fun j' => ?_
  · have := c.2
    refine lt_of_eq_of_lt hc ((combinatorics_graph_iff_lem_292 _ _ _ _).2 (.inl ?_))
    simp only [Fin.lt_iff_val_lt_val, Fin.coe_castLE]
    omega
  · refine (combinatorics_graph_eq_lem_5854 r x g _ j' (Nat.lt_add_right _ (Nat.lt_succ_self B))
      (by simpa using hd)).trans ?_
    simp

lemma order {p q : MatrixLinearNs1568 G (2 ^ h + B) β} (l : p < q) (a1 : a (ρ p.1) p.2 (.inr none) = 1)
    (a2 : a (ρ q.1) q.2 (.inr none) = 1) : IsCombinatoricsGraphIffPred r (a (ρ p.1) p.2) < IsCombinatoricsGraphIffPred r (a (ρ q.1) q.2) ∨
      IsCombinatoricsGraphIffPred r (a (ρ p.1) p.2) = IsCombinatoricsGraphIffPred r (a (ρ q.1) q.2) ∧
        toLex (ρ p.1, p.2) < toLex (ρ q.1, q.2) := by
  obtain ⟨⟨u, i⟩, rfl⟩ := convexMeasureDef_36 p
  obtain ⟨⟨v, j⟩, rfl⟩ := convexMeasureDef_36 q
  rw [P.combinatorics_graph_eq_lem_872 a1, P.combinatorics_graph_eq_lem_872 a2]
  rcases (combinatorics_graph_iff_lem_292 u v i j).1 l with l | ⟨rfl, m⟩
  · rcases P.hρ u v l with h | ⟨h, h'⟩
    · exact .inl h
    · exact .inr ⟨h, (combinatorics_graph_iff_lem_292 _ _ _ _).2 (.inl h')⟩
  · exact .inr ⟨rfl, (combinatorics_graph_iff_lem_292 _ _ _ _).2 (.inr ⟨rfl, m⟩)⟩

lemma combinatorics_graph_lt_lem_2 : ∃ src : AbelianHeightsNs314 G (2 ^ h + B) → Fin (β + 1) → MatrixLinearNs1568 G B β,
    (∀ u i, a u i (.inr none) = 1 → a u i = x.curry (src u i)) ∧
    ∀ u i v j, a u i (.inr none) = 1 → a v j (.inr none) = 1 → IsCombinatoricsGraphIffPred r (a u i) = IsCombinatoricsGraphIffPred r (a v j) →
      toLex (u, i) < toLex (v, j) → src u i < src v j := by
  choose! c k hcj using fun g b i (o : a (toLex (g, b)) i (.inr none) = 1) => P.core_arithmetic_eq_lem_15082 o
  refine ⟨fun u i => toLex (toLex ((ofLex u).1, c (ofLex u).1 (ofLex u).2 i),
      k (ofLex u).1 (ofLex u).2 i),
    fun u i o => ?_, fun u i v j ou matrix_linear_eventually_lem_124 hd l => ?_⟩
  · obtain ⟨⟨g, b⟩, rfl⟩ := convexMeasureDef_36 u
    funext t
    simp only [P.ha, Function.curry, hcj g b i o, combinatorics_graph_eq_lem_4490]
    rfl
  obtain ⟨⟨g, b⟩, rfl⟩ := convexMeasureDef_36 u
  obtain ⟨⟨g', b'⟩, rfl⟩ := convexMeasureDef_36 v
  show toLex (toLex (g, c g b i), k g b i) < toLex (toLex (g', c g' b' j), k g' b' j)
  simp only [combinatorics_graph_iff_lem_292, toLex_inj, Prod.mk.injEq] at l ⊢
  rcases l with (m | ⟨rfl, m⟩) | ⟨⟨rfl, m0⟩, m⟩
  · exact .inl (.inl m)
  all_goals
    have hs := P.hσ g (toLex (b, i)) (toLex (b', j))
      ((combinatorics_graph_iff_lem_292 _ _ _ _).2 (by first | exact .inl m | exact .inr ⟨m0, m⟩))
    rw [P.ha, P.ha, hcj _ _ _ ou, hcj _ _ _ matrix_linear_eventually_lem_124] at hd
    rw [hcj _ _ _ ou, hcj _ _ _ matrix_linear_eventually_lem_124] at hs
    beta_reduce at hs
    rcases hs with hs | ⟨-, hs⟩
    · omega
    rcases (combinatorics_graph_iff_lem_292 _ _ _ _).1 hs with hs | ⟨hs, hs'⟩
    · exact .inl (.inr ⟨rfl, hs⟩)
    · exact .inr ⟨⟨rfl, Fin.ext (by simpa using congrArg Fin.val hs)⟩, hs'⟩

lemma combinatorics_graph_eq_lem_462 (p : MatrixLinearNs1568 G B β) : ∃ u : MatrixLinearNs1568 G (2 ^ h + B) β, x.curry p = a (ρ u.1) u.2 := by
  obtain ⟨⟨q, i⟩, rfl⟩ := convexMeasureDef_36 p
  obtain ⟨⟨g, b⟩, rfl⟩ := convexMeasureDef_36 q
  obtain ⟨⟨b', i'⟩, e⟩ := convexMeasureDef_36 ((σ g).symm (toLex (Fin.castLE combinatorics_graph_le_lem_1846 b, i)))
  rw [Equiv.symm_apply_eq, eq_comm] at e
  refine ⟨toLex (ρ.symm (toLex (g, b')), i'), funext fun t => ?_⟩
  show _ = a (ρ (ρ.symm (toLex (g, b')))) i' t
  simp only [Equiv.apply_symm_apply, P.ha, Function.curry, e, combinatorics_graph_eq_lem_4490]

theorem spec : (CoreArithmeticNs3844 (fun p : MatrixLinearNs1568 G (2 ^ h + B) β => a (ρ p.1) p.2) ↔ CoreArithmeticNs3844 x.curry) ∧
    (MatrixLinearNs42 (r.1 + 1 ≤ ·.1.1) x.curry →
      MatrixLinearNs42 (r.1 ≤ ·.1.1) fun p : MatrixLinearNs1568 G (2 ^ h + B) β => a (ρ p.1) p.2) := by
  obtain ⟨src, h1, h2⟩ := P.combinatorics_graph_lt_lem_2
  refine ⟨combinatorics_graph_iff_lem_220 (fun p o => h1 _ _ o) P.combinatorics_graph_eq_lem_462,
    combinatorics_graph_le_lem_1044 r (fun p o => h1 _ _ o) fun p q l matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 => ?_⟩
  rcases P.order l matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 with d | ⟨d, d'⟩
  · exact ⟨d.le, fun e => absurd e d.ne⟩
  · exact ⟨d.le, fun _ => h2 _ _ _ _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 d d'⟩
end bitonicNetworkValid

end
end PlacedTensorLiouville.PlaquetteModels.CombinatoricsGraphNs488
