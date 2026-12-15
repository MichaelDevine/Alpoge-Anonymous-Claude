module

public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcard
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExists

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

namespace CombinatoricsGraphNs214
section
variable {J : Type} (E : J → J → Prop) (g : Equiv.Perm J) (A B : J → F)

def core_arithmetic_le_of_exp_norm_lem (a : J) : Prop := A a = 1 ∧ B (g a) = 1 ∧ E a (g a)
def combinatoricsGraphDef_208 (a : J) : F := A a + propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B a)
def IsAbsIffPred40 (s : J) : F := B s + propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s))
def IsAbsIffPred28 : List (Equiv.Perm J) → (J → F) → (J → F) → J → Option J
  | [], _, _, _ => none
  | g :: subsetLogPrice, A, B, a => if core_arithmetic_le_of_exp_norm_lem E g A B a then some (g a) else IsAbsIffPred28 subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a

variable {E g A B} {subsetLogPrice : List (Equiv.Perm J)} {a a' s : J}

lemma combinatorics_graph_iff_lem_72 : combinatoricsGraphDef_208 E g A B a = 1 ↔ A a = 1 ∧ ¬ core_arithmetic_le_of_exp_norm_lem E g A B a := by
  by_cases h : core_arithmetic_le_of_exp_norm_lem E g A B a
  · simp [combinatoricsGraphDef_208, h, h.1]
  · simp [combinatoricsGraphDef_208, h]

lemma combinatorics_graph_iff_lem_354 : IsAbsIffPred40 E g A B s = 1 ↔ B s = 1 ∧ ¬ core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s) := by
  by_cases h : core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s)
  · have : B s = 1 := by simpa using h.2.1
    simp [IsAbsIffPred40, h, this]
  · simp [IsAbsIffPred40, h]

lemma combinatorics_graph_eq_lem_5158 (h : core_arithmetic_le_of_exp_norm_lem E g A B a) : IsAbsIffPred28 E (g :: subsetLogPrice) A B a = some (g a) := by simp [IsAbsIffPred28, h]
lemma combinatorics_graph_eq_lem_4124 (h : ¬ core_arithmetic_le_of_exp_norm_lem E g A B a) : IsAbsIffPred28 E (g :: subsetLogPrice) A B a = IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a := by
  simp [IsAbsIffPred28, h]

lemma abs_eq_lem_538 (h : IsAbsIffPred28 E subsetLogPrice A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction subsetLogPrice generalizing A B with
  | nil => exact absurd h nofun
  | cons g subsetLogPrice ih =>
    by_cases c : core_arithmetic_le_of_exp_norm_lem E g A B a
    · obtain rfl := Option.some.inj ((combinatorics_graph_eq_lem_5158 c).symm.trans h)
      exact c
    · obtain ⟨h1, h2, h3⟩ := ih ((combinatorics_graph_eq_lem_4124 c).symm.trans h)
      exact ⟨(combinatorics_graph_iff_lem_72.1 h1).1, (combinatorics_graph_iff_lem_354.1 h2).1, h3⟩

lemma combinatorics_graph_eq_lem_4070 (h : core_arithmetic_le_of_exp_norm_lem E g A B a) : IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a = none :=
  Option.eq_none_iff_forall_ne_some.2 fun _ e => (combinatorics_graph_iff_lem_72.1 (abs_eq_lem_538 e).1).2 h

lemma abs_ne_lem_6 (h : IsAbsIffPred28 E subsetLogPrice A B a = some s) (h' : IsAbsIffPred28 E subsetLogPrice A B a' = some s) : a = a' := by
  induction subsetLogPrice generalizing A B with
  | nil => exact absurd h nofun
  | cons g subsetLogPrice ih =>
    have absDef_574 : ∀ {a a'}, core_arithmetic_le_of_exp_norm_lem E g A B a → ¬ core_arithmetic_le_of_exp_norm_lem E g A B a' → IsAbsIffPred28 E (g :: subsetLogPrice) A B a = some s →
        IsAbsIffPred28 E (g :: subsetLogPrice) A B a' ≠ some s := fun c c' h h' => by
      obtain rfl := Option.some.inj ((combinatorics_graph_eq_lem_5158 c).symm.trans h)
      exact (combinatorics_graph_iff_lem_354.1 (abs_eq_lem_538 ((combinatorics_graph_eq_lem_4124 c').symm.trans h')).2.1).2 (by simpa using c)
    by_cases c : core_arithmetic_le_of_exp_norm_lem E g A B a <;> by_cases c' : core_arithmetic_le_of_exp_norm_lem E g A B a'
    · rw [combinatorics_graph_eq_lem_5158 c] at h
      rw [combinatorics_graph_eq_lem_5158 c', ← h] at h'
      exact (g.injective (Option.some.inj h')).symm
    · exact absurd h' (absDef_574 c c' h)
    · exact absurd h (absDef_574 c' c h')
    · exact ih ((combinatorics_graph_eq_lem_4124 c).symm.trans h) ((combinatorics_graph_eq_lem_4124 c').symm.trans h')

lemma combinatorics_graph_ne_lem_10 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : IsAbsIffPred28 E subsetLogPrice A B a = none)
    (h' : ∀ a', IsAbsIffPred28 E subsetLogPrice A B a' ≠ some s) : ∀ g ∈ subsetLogPrice, g a ≠ s := by
  induction subsetLogPrice generalizing A B with
  | nil => exact nofun
  | cons g subsetLogPrice ih =>
    have c : ¬ core_arithmetic_le_of_exp_norm_lem E g A B a := fun c => absurd ((combinatorics_graph_eq_lem_5158 c).symm.trans h) nofun
    have c' : ¬ core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s) := fun c => h' _ ((combinatorics_graph_eq_lem_5158 c).trans (by simp))
    refine List.forall_mem_cons.2 ⟨fun n => c ⟨ha, n ▸ hs, n ▸ e⟩, ih (combinatorics_graph_iff_lem_72.2 ⟨ha, c⟩)
      (combinatorics_graph_iff_lem_354.2 ⟨hs, c'⟩) ((combinatorics_graph_eq_lem_4124 c).symm.trans h) fun a' n => h' a' ?_⟩
    exact (combinatorics_graph_eq_lem_4124 (combinatorics_graph_iff_lem_72.1 (abs_eq_lem_538 n).1).2).trans n

lemma combinatorics_graph_ne_lem_22 : (propIndicator (IsAbsIffPred28 E (g :: subsetLogPrice) A B a ≠ none) : F) =
    propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B a) + propIndicator (IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a ≠ none) := by
  by_cases c : core_arithmetic_le_of_exp_norm_lem E g A B a
  · simp [combinatorics_graph_eq_lem_5158 c, combinatorics_graph_eq_lem_4070 c, c]
  · simp [combinatorics_graph_eq_lem_4124 c, c]

lemma combinatorics_graph_eq_lem_2532 [Fintype J] (u : J → F) : IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 E (g :: subsetLogPrice) A B) u (some s) =
    propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s)) * u (g.symm s) +
      IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B)) u (some s) := by
  rw [← sum_exists_lem_338 (g.symm s) fun a => propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B a) * u a, IsSumEqZeroPred6, IsSumEqZeroPred6, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases c : core_arithmetic_le_of_exp_norm_lem E g A B a
  · simp [combinatorics_graph_eq_lem_5158 c, combinatorics_graph_eq_lem_4070 c, c, Equiv.eq_symm_apply]
  · simp [combinatorics_graph_eq_lem_4124 c, c]
end

lemma combinatorics_graph_eq_lem_4808 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → ConvexMeasureNs1494}
    (h : ∀ k, TensorLiouvilleNs122 s fun x : ι ⊕ κ → F => propIndicator (x (.inr k) = G (fun i => x (.inl i)) k)) (h' : TensorLiouvilleNs122 s' Φ) :
    TensorLiouvilleNs122 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) :=
  CoreArithmeticNs2252.use (tensor_liouville_eq_lem_960 (card_eq_lem_458 h) fun _ => core_arithmetic_eq_lem_7614 funext_iff) h'

lemma CombinatoricsGraphStruct26 {absSumDef_12 : Type} (L : Finset absSumDef_12) : ∀ {ι : Type} {o a b : (ι → F) → F} {f f' : (ι → F) → absSumDef_12 → F},
    LinearRecurrenceNs152 o → LinearRecurrenceNs152 a → LinearRecurrenceNs152 b → (∀ t, LinearRecurrenceNs152 (f · t)) → (∀ t, LinearRecurrenceNs152 (f' · t)) →
    TensorLiouvilleNs122 (129 * #L + 1) fun x => propIndicator (o x = propIndicator (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    exact fun ho ha hb _ _ => tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_718 ho ha hb fun o a b => o = propIndicator (a = 1 ∧ b = 1)) fun x => by simp
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    have before := ih (ι := ι ⊕ Unit) (.polynomialRingsDef_42 (.inr ())) (ha.core_arithmetic_eq_lem_22754 .inl) (hb.core_arithmetic_eq_lem_22754 .inl) (fun t => (hf t).core_arithmetic_eq_lem_22754 .inl)
      fun t => (hf' t).core_arithmetic_eq_lem_22754 .inl
    have step := core_arithmetic_eq_lem_21330 (ι := ι ⊕ Unit) (ho.core_arithmetic_eq_lem_22754 .inl) (.polynomialRingsDef_42 (.inr ())) ((hf t).core_arithmetic_eq_lem_22754 .inl) ((hf' t).core_arithmetic_eq_lem_22754 .inl)
      fun o w c c' => o = w * propIndicator (c = c')
    refine (combinatorics_graph_eq_lem_4808 (G := fun x _ => propIndicator (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) (fun _ => before) step).mono
      (by simp [ht]; omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, tensor_liouville_eq_zero_lem_10, forall_mem_insert]
    exact congrArg (fun p => propIndicator (o x = propIndicator p)) (propext (by tauto))

variable {J absSumDef_12 Kv : Type} [Fintype J] [Fintype absSumDef_12] [Fintype Kv]

lemma CombinatoricsGraphStruct18 (subsetLogPrice : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F} {f f' : (ι → F) → J → absSumDef_12 → F}
    {u o : (ι → F) → J → Kv → F}, (∀ a, LinearRecurrenceNs152 (A · a)) → (∀ s, LinearRecurrenceNs152 (B · s)) → (∀ a, LinearRecurrenceNs152 (m · a)) →
    (∀ a t, LinearRecurrenceNs152 (f · a t)) → (∀ s t, LinearRecurrenceNs152 (f' · s t)) → (∀ a v, LinearRecurrenceNs152 (u · a v)) → (∀ s v, LinearRecurrenceNs152 (o · s v)) →
    TensorLiouvilleNs122 ((400 * subsetLogPrice.length + 1) * (card J * (card absSumDef_12 + card Kv + 1))) fun x =>
      propIndicator ((∀ a, m x a = propIndicator (IsAbsIffPred28 (fun a s => ∀ t, f x a t = f' x s t) subsetLogPrice (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v = IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 (fun a s => ∀ t, f x a t = f' x s t) subsetLogPrice (A x) (B x))
          (u x · v) (some s)) := by
  induction subsetLogPrice with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    refine (tensor_liouville_eq_lem_780 (card_eq_lem_458 fun a => tensor_liouville_eq_lem_718 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (card_eq_lem_458 fun p : J × Kv => tensor_liouville_eq_lem_718 (ho p.1 p.2) (ho p.1 p.2) (ho p.1 p.2) fun c _ _ => c = 0)).mono ?_ fun x => ?_
    · simp only [Fintype.card_prod, List.length_nil]
      nlinarith [Nat.zero_le (card J * card absSumDef_12)]
    · simp [IsAbsIffPred28, IsSumEqZeroPred6]
  | cons g subsetLogPrice ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have core_arithmetic_eq_lem_15082 : ∀ {φ : (ι → F) → F}, LinearRecurrenceNs152 φ →
        LinearRecurrenceNs152 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => φ fun i => x (.inl (.inl i)) :=
      fun h => h.core_arithmetic_eq_lem_22754 fun i => Sum.inl (Sum.inl i)
    have hh : ∀ a, LinearRecurrenceNs152 fun x : (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv → F => x (.inl (.inr a)) := fun _ => .polynomialRingsDef_42 _
    have supp_mem_fld := ih (ι := (ι ⊕ J) ⊕ (J ⊕ J) ⊕ J ⊕ J × Kv) (A := fun x a => x (.inr (.inl (.inl a))))
      (B := fun x s => x (.inr (.inl (.inr s)))) (m := fun x a => x (.inr (.inr (.inl a))))
      (o := fun x s v => x (.inr (.inr (.inr (s, v))))) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _)
      (fun a t => core_arithmetic_eq_lem_15082 (hf a t)) (fun s t => core_arithmetic_eq_lem_15082 (hf' s t)) (fun a v => core_arithmetic_eq_lem_15082 (hu a v)) fun _ _ => .polynomialRingsDef_42 _
    have update := combinatorics_graph_eq_lem_4808 (s := 128) (G := fun x : ι ⊕ J → F => Sum.elim
      (Sum.elim (fun a => A (fun i => x (.inl i)) a + x (.inr a)) fun s =>
        B (fun i => x (.inl i)) s + x (.inr (g.symm s)))
      (Sum.elim (fun a => m (fun i => x (.inl i)) a + x (.inr a)) fun p =>
        o (fun i => x (.inl i)) p.1 p.2 + x (.inr (g.symm p.1)) * u (fun i => x (.inl i)) (g.symm p.1) p.2)) (by
        rintro ((a | s) | a | ⟨s, v⟩)
        · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_15082 (hA a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_15082 (hB s)) (hh (g.symm s)) fun w c h => w = c + h) (by omega)
        · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_15082 (hm a)) (hh a) fun w c h => w = c + h) (by omega)
        · exact core_arithmetic_eq_lem_21330 (.polynomialRingsDef_42 _) (core_arithmetic_eq_lem_15082 (ho s v)) (hh (g.symm s)) (core_arithmetic_eq_lem_15082 (hu (g.symm s) v)) fun w c h y => w = c + h * y) supp_mem_fld
    have round := combinatorics_graph_eq_lem_4808 (G := fun x a => propIndicator (core_arithmetic_le_of_exp_norm_lem (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => tensor_liouville_eq_lem_960 (CombinatoricsGraphStruct26 univ (.polynomialRingsDef_42 (.inr a)) ((hA a).core_arithmetic_eq_lem_22754 .inl) ((hB (g a)).core_arithmetic_eq_lem_22754 .inl)
        (fun t => (hf a t).core_arithmetic_eq_lem_22754 .inl) fun t => (hf' (g a) t).core_arithmetic_eq_lem_22754 .inl) fun x => by simp [core_arithmetic_le_of_exp_norm_lem]) update
    refine round.mono ?_ fun x => core_arithmetic_eq_lem_7614 ?_
    · simp only [Fintype.card_sum, Fintype.card_prod, List.length_cons, card_univ]
      nlinarith [Nat.zero_le (card J * card absSumDef_12), Nat.zero_le (card J * card Kv)]
    have flip : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    simp only [Sum.elim_inl, Sum.elim_inr, combinatorics_graph_ne_lem_22, combinatorics_graph_eq_lem_2532, flip]
    rfl

end CombinatoricsGraphNs214

open CombinatoricsGraphNs214 in
theorem abs_le_lem_1828 : ∃ c, ∀ (J absSumDef_12 Kv : Type) [Fintype J] [Fintype absSumDef_12] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option absSumDef_12 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : absSumDef_12 → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      TensorLiouvilleNs122 (c * q ^ 2 * card J * (card absSumDef_12 + card Kv + 1)) fun x : Bool × J × Option absSumDef_12 ⊕ J ⊕ Bool × J × Kv → F =>
        propIndicator ((∀ a, x (.inr (.inl a)) = propIndicator (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = IsSumEqZeroPred6 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J absSumDef_12 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := combinatorics_graph_exists_lem_392 (J := J) q
  refine ⟨fun k => IsAbsIffPred28 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) fun s => k (true, s, none), fun k a b s => abs_ne_lem_6, fun k a s => abs_eq_lem_538,
    fun k γ => ?_, ?_⟩
  · by_contra matrix_linear_mem_of_mvpoly_poly_lem_134
    rw [not_or, not_le, not_le] at matrix_linear_mem_of_mvpoly_poly_lem_134
    obtain ⟨r, a, ha, hs⟩ := hg _ _ matrix_linear_mem_of_mvpoly_poly_lem_134.1 matrix_linear_mem_of_mvpoly_poly_lem_134.2
    obtain ⟨-, a1, a2, a3⟩ := mem_filter.1 ha
    obtain ⟨-, s1, s2, witt_subspace_eq_lem_2272⟩ := mem_filter.1 hs
    refine combinatorics_graph_ne_lem_10 ?_ ?_ ?_ a3 witt_subspace_eq_lem_2272 (g r) (List.mem_ofFn.2 ⟨r, rfl⟩) rfl
    exacts [a1, s1, fun t => (a2 t).trans (s2 t).symm]
  · refine tensor_liouville_eq_lem_548 (CombinatoricsGraphStruct18 (List.ofFn g) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) (fun _ _ => .polynomialRingsDef_42 _)
      (fun _ _ => .polynomialRingsDef_42 _) (fun _ _ => .polynomialRingsDef_42 _) fun _ _ => .polynomialRingsDef_42 _) ?_
    rw [List.length_ofFn, mul_assoc (801 * q ^ 2)]
    exact Nat.mul_le_mul_right _ (by nlinarith)

end
end PlacedTensorLiouville.PlaquetteModels
