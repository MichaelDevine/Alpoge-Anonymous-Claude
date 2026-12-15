module

public import Proofs.CoreArithmetic.PlaquetteModelsTendstoCardNcardPart2
public import Proofs.CombinatoricsGraph.PlaquetteModelsArtinGaloisExistsPart2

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
  | g :: subsetLogPrice, A, B, a =>
    if core_arithmetic_le_of_exp_norm_lem E g A B a then some (g a) else IsAbsIffPred28 subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a

variable {E g A B} {subsetLogPrice : List (Equiv.Perm J)} {a a' s : J}

lemma combinatorics_graph_iff_lem_72 : combinatoricsGraphDef_208 E g A B a = 1 ↔ A a = 1 ∧ ¬ core_arithmetic_le_of_exp_norm_lem E g A B a := by
  by_cases h : core_arithmetic_le_of_exp_norm_lem E g A B a <;> simp [combinatoricsGraphDef_208, h]
  all_goals simp [h.1]

lemma combinatorics_graph_iff_lem_354 : IsAbsIffPred40 E g A B s = 1 ↔ B s = 1 ∧ ¬ core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s) := by
  by_cases h : core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s) <;> simp [IsAbsIffPred40, h]
  all_goals simp [(by simpa using h.2.1 : B s = 1)]

lemma combinatorics_graph_eq_lem_5158 (h : core_arithmetic_le_of_exp_norm_lem E g A B a) : IsAbsIffPred28 E (g :: subsetLogPrice) A B a = some (g a) := by simp [IsAbsIffPred28, h]
lemma combinatorics_graph_eq_lem_4124 (h : ¬ core_arithmetic_le_of_exp_norm_lem E g A B a) :
    IsAbsIffPred28 E (g :: subsetLogPrice) A B a = IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a := by simp [IsAbsIffPred28, h]

lemma abs_eq_lem_538 (h : IsAbsIffPred28 E subsetLogPrice A B a = some s) : A a = 1 ∧ B s = 1 ∧ E a s := by
  induction subsetLogPrice generalizing A B with
  | nil => simp [IsAbsIffPred28] at h
  | cons g subsetLogPrice ih =>
    by_cases hh : core_arithmetic_le_of_exp_norm_lem E g A B a
    · rw [combinatorics_graph_eq_lem_5158 hh] at h; cases h; exact hh
    · rw [combinatorics_graph_eq_lem_4124 hh] at h
      obtain ⟨h1, h2, h3⟩ := ih (A := _) (B := _) h
      exact ⟨(combinatorics_graph_iff_lem_72.1 h1).1, (combinatorics_graph_iff_lem_354.1 h2).1, h3⟩

lemma combinatorics_graph_eq_lem_4070 (h : core_arithmetic_le_of_exp_norm_lem E g A B a) : IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a = none := by
  rcases e : IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a with _ | s
  · rfl
  · exact ((combinatorics_graph_iff_lem_72.1 (abs_eq_lem_538 e).1).2 h).elim

lemma abs_ne_lem_6 (h : IsAbsIffPred28 E subsetLogPrice A B a = some s) (h' : IsAbsIffPred28 E subsetLogPrice A B a' = some s) : a = a' := by
  induction subsetLogPrice generalizing A B with
  | nil => simp [IsAbsIffPred28] at h
  | cons g subsetLogPrice ih =>
    by_cases ha : core_arithmetic_le_of_exp_norm_lem E g A B a <;> by_cases ha' : core_arithmetic_le_of_exp_norm_lem E g A B a'
    · rw [combinatorics_graph_eq_lem_5158 ha] at h; rw [combinatorics_graph_eq_lem_5158 ha'] at h'
      exact g.injective (Option.some_injective _ (h.trans h'.symm))
    · rw [combinatorics_graph_eq_lem_5158 ha] at h; cases h; rw [combinatorics_graph_eq_lem_4124 ha'] at h'
      exact ((combinatorics_graph_iff_lem_354.1 (abs_eq_lem_538 h').2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [combinatorics_graph_eq_lem_5158 ha'] at h'; cases h'; rw [combinatorics_graph_eq_lem_4124 ha] at h
      exact ((combinatorics_graph_iff_lem_354.1 (abs_eq_lem_538 h).2.1).2 (by rwa [Equiv.symm_apply_apply])).elim
    · rw [combinatorics_graph_eq_lem_4124 ha] at h; rw [combinatorics_graph_eq_lem_4124 ha'] at h'
      exact ih (A := _) (B := _) h h'

lemma combinatorics_graph_ne_lem_10 (ha : A a = 1) (hs : B s = 1) (e : E a s) (h : IsAbsIffPred28 E subsetLogPrice A B a = none)
    (h' : ∀ a', IsAbsIffPred28 E subsetLogPrice A B a' ≠ some s) : ∀ g ∈ subsetLogPrice, g a ≠ s := by
  induction subsetLogPrice generalizing A B with
  | nil => simp
  | cons g subsetLogPrice ih =>
    have hn : ¬ core_arithmetic_le_of_exp_norm_lem E g A B a := fun hh => by rw [combinatorics_graph_eq_lem_5158 hh] at h; cases h
    rw [combinatorics_graph_eq_lem_4124 hn] at h
    have hs' : ¬ core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s) := fun hh =>
      h' (g.symm s) (by rw [combinatorics_graph_eq_lem_5158 hh, Equiv.apply_symm_apply])
    rintro g' (_ | ⟨_, hg'⟩)
    · intro q; subst q; exact hn (by unfold core_arithmetic_le_of_exp_norm_lem; exact ⟨ha, hs, e⟩)
    · refine ih (A := combinatoricsGraphDef_208 E g A B) (B := IsAbsIffPred40 E g A B) (combinatorics_graph_iff_lem_72.2 ⟨ha, hn⟩)
        (combinatorics_graph_iff_lem_354.2 ⟨hs, hs'⟩) h (fun a' q => ?_) g' hg'
      by_cases ha' : core_arithmetic_le_of_exp_norm_lem E g A B a'
      · rw [combinatorics_graph_eq_lem_4070 ha'] at q; cases q
      · exact h' a' (by rw [combinatorics_graph_eq_lem_4124 ha']; exact q)

lemma combinatorics_graph_ne_lem_22 : (propIndicator (IsAbsIffPred28 E (g :: subsetLogPrice) A B a ≠ none) : F) =
    propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B a) + propIndicator (IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B) a ≠ none) := by
  by_cases hh : core_arithmetic_le_of_exp_norm_lem E g A B a <;> simp [combinatorics_graph_eq_lem_5158, combinatorics_graph_eq_lem_4124, combinatorics_graph_eq_lem_4070, hh]

lemma combinatorics_graph_eq_lem_2532 [Fintype J] (u : J → F) : IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 E (g :: subsetLogPrice) A B) u (some s) =
    propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B (g.symm s)) * u (g.symm s) +
      IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 E subsetLogPrice (combinatoricsGraphDef_208 E g A B) (IsAbsIffPred40 E g A B)) u (some s) := by
  simp only [IsSumEqZeroPred6]
  rw [← sum_exists_lem_338 (g.symm s) fun j => (propIndicator (core_arithmetic_le_of_exp_norm_lem E g A B j) : F) * u j, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hh : core_arithmetic_le_of_exp_norm_lem E g A B j <;> simp [combinatorics_graph_eq_lem_5158, combinatorics_graph_eq_lem_4124, combinatorics_graph_eq_lem_4070, hh, Equiv.eq_symm_apply]
end

lemma combinatorics_graph_eq_lem_4808 {ι κ : Type} [Fintype κ] {s s' : ℕ} {G : (ι → F) → κ → F} {Φ : (ι ⊕ κ → F) → ConvexMeasureNs1494}
    (h : ∀ k, TensorLiouvilleNs122 s fun x : ι ⊕ κ → F => propIndicator (x (.inr k) = G (fun i => x (.inl i)) k))
    (h' : TensorLiouvilleNs122 s' Φ) : TensorLiouvilleNs122 (card κ + (card κ * s + s')) fun x => Φ (Sum.elim x (G x)) := by
  exact CoreArithmeticNs2252.use (g := G) (tensor_liouville_eq_lem_960 (card_eq_lem_458 h) fun _ => core_arithmetic_eq_lem_7614 funext_iff) h'

lemma CombinatoricsGraphStruct26 {absSumDef_12 : Type} (L : Finset absSumDef_12) : ∀ {ι : Type} {o a b : (ι → F) → F}
    {f f' : (ι → F) → absSumDef_12 → F}, LinearRecurrenceNs152 o → LinearRecurrenceNs152 a → LinearRecurrenceNs152 b → (∀ t, LinearRecurrenceNs152 (f · t)) → (∀ t, LinearRecurrenceNs152 (f' · t)) →
    TensorLiouvilleNs122 (129 * #L + 1) fun x => propIndicator (o x = propIndicator (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι o a b f f' ho ha hb _ _
    exact (tensor_liouville_eq_lem_718 ho ha hb fun o a b => o = propIndicator (a = 1 ∧ b = 1)).mono (by simp)
      fun x => core_arithmetic_eq_lem_7614 (by simp)
  | insert t L ht ih =>
    intro ι o a b f f' ho ha hb hf hf'
    refine (combinatorics_graph_eq_lem_4808 (κ := Unit) (G := fun x _ => propIndicator (a x = 1 ∧ b x = 1 ∧ ∀ t ∈ L, f x t = f' x t))
      (fun _ => ih (LinearRecurrenceNs152.polynomialRingsDef_42 _) (ha.core_arithmetic_eq_lem_22754 Sum.inl) (hb.core_arithmetic_eq_lem_22754 Sum.inl) (fun t => (hf t).core_arithmetic_eq_lem_22754 Sum.inl)
        fun t => (hf' t).core_arithmetic_eq_lem_22754 Sum.inl)
      (core_arithmetic_eq_lem_21330 (ho.core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) ((hf t).core_arithmetic_eq_lem_22754 Sum.inl) ((hf' t).core_arithmetic_eq_lem_22754 Sum.inl)
        fun o w c c' => o = w * propIndicator (c = c'))).mono
      (by simp [card_insert_of_notMem ht] <;> omega) fun x => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, tensor_liouville_eq_zero_lem_10]
    congr 2
    exact core_arithmetic_eq_lem_7614 (by rw [forall_mem_insert]; tauto)

variable {J absSumDef_12 Kv : Type} [Fintype J] [Fintype absSumDef_12] [Fintype Kv]

lemma CombinatoricsGraphStruct18 (subsetLogPrice : List (Equiv.Perm J)) : ∀ {ι : Type} {A B m : (ι → F) → J → F}
    {f f' : (ι → F) → J → absSumDef_12 → F} {u o : (ι → F) → J → Kv → F}, (∀ a, LinearRecurrenceNs152 (A · a)) →
    (∀ s, LinearRecurrenceNs152 (B · s)) → (∀ a, LinearRecurrenceNs152 (m · a)) → (∀ a t, LinearRecurrenceNs152 (f · a t)) → (∀ s t, LinearRecurrenceNs152 (f' · s t)) →
    (∀ a v, LinearRecurrenceNs152 (u · a v)) → (∀ s v, LinearRecurrenceNs152 (o · s v)) →
    TensorLiouvilleNs122 ((400 * subsetLogPrice.length + 1) * (card J * (card absSumDef_12 + card Kv + 1))) fun x =>
      propIndicator ((∀ a, m x a = propIndicator (IsAbsIffPred28 (fun a s => ∀ t, f x a t = f' x s t) subsetLogPrice (A x) (B x) a ≠ none)) ∧
        ∀ s v, o x s v =
          IsSumEqZeroPred6 (fun _ => 1) (IsAbsIffPred28 (fun a s => ∀ t, f x a t = f' x s t) subsetLogPrice (A x) (B x)) (u x · v)
            (some s)) := by
  induction subsetLogPrice with
  | nil =>
    intro ι A B m f f' u o _ _ hm _ _ _ ho
    exact (tensor_liouville_eq_lem_780 (card_eq_lem_458 fun a => tensor_liouville_eq_lem_718 (hm a) (hm a) (hm a) fun c _ _ => c = 0)
      (card_eq_lem_458 fun s => card_eq_lem_458 fun v => tensor_liouville_eq_lem_718 (ho s v) (ho s v) (ho s v) fun c _ _ => c = 0)).mono
      (by simp only [List.length_nil]; nlinarith [Nat.zero_le (card J * card absSumDef_12)])
      fun x => by simp [IsAbsIffPred28, IsSumEqZeroPred6]
  | cons g subsetLogPrice ih =>
    intro ι A B m f f' u o hA hB hm hf hf' hu ho
    have key : ∀ c h w : F, c + h = w ↔ c = h + w := by decide
    refine (combinatorics_graph_eq_lem_4808 (κ := J)
      (G := fun x a => propIndicator (core_arithmetic_le_of_exp_norm_lem (fun a s => ∀ t, f x a t = f' x s t) g (A x) (B x) a))
      (fun a => tensor_liouville_eq_lem_960 (CombinatoricsGraphStruct26 univ (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr a))
        ((hA a).core_arithmetic_eq_lem_22754 Sum.inl) ((hB (g a)).core_arithmetic_eq_lem_22754 Sum.inl) (fun t => (hf a t).core_arithmetic_eq_lem_22754 Sum.inl)
        fun t => (hf' (g a) t).core_arithmetic_eq_lem_22754 Sum.inl) fun x => by simp [core_arithmetic_le_of_exp_norm_lem])
      (combinatorics_graph_eq_lem_4808 (s := 128) (G := fun (y : ι ⊕ J → F) => let x := fun i => y (.inl i)
          Sum.elim (Sum.elim (fun a => A x a + y (.inr a)) fun s => B x s + y (.inr (g.symm s)))
            (Sum.elim (fun a => m x a + y (.inr a)) fun p : J × Kv =>
              o x p.1 p.2 + y (.inr (g.symm p.1)) * u x (g.symm p.1) p.2))
        (fun k => ?_) (ih (fun a => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl (.inl a))))
          (fun s => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl (.inr s))))
          (fun a => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (.inl a)))) (fun a t => ((hf a t).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl)
          (fun s t => ((hf' s t).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl)
          (fun a v => ((hu a v).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl)
          fun s v => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (.inr (s, v))))))).mono ?_ fun x => ?_
    · rcases k with (a | s) | a | ⟨s, v⟩
      · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (((hA a).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
          fun c a h => c = a + h) (by norm_num)
      · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (((hB s).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
          fun c b h => c = b + h) (by norm_num)
      · exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (((hm a).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
          fun c a h => c = a + h) (by norm_num)
      · exact core_arithmetic_eq_lem_21330 (LinearRecurrenceNs152.polynomialRingsDef_42 _) (((ho s v).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.polynomialRingsDef_42 _)
          (((hu (g.symm s) v).core_arithmetic_eq_lem_22754 Sum.inl).core_arithmetic_eq_lem_22754 Sum.inl) fun c o h w => c = o + h * w
    · simp only [List.length_cons, Fintype.card_sum, Fintype.card_prod, card_univ]
      nlinarith [Nat.zero_le (card J * card absSumDef_12), Nat.zero_le (card J * card Kv)]
    · simp only [Sum.elim_inl, Sum.elim_inr]
      refine core_arithmetic_eq_lem_7614 (and_congr (forall_congr' fun a => ?_)
        (forall_congr' fun s => forall_congr' fun v => ?_))
      · rw [combinatorics_graph_ne_lem_22]; exact key _ _ _
      · rw [combinatorics_graph_eq_lem_2532]; exact key _ _ _

end CombinatoricsGraphNs214

open CombinatoricsGraphNs214 in
theorem abs_le_lem_1828 : ∃ c, ∀ (J absSumDef_12 Kv : Type) [Fintype J] [Fintype absSumDef_12] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option absSumDef_12 → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : absSumDef_12 → F),
        q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤
          card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤
          card J) ∧
      TensorLiouvilleNs122 (c * q ^ 2 * card J * (card absSumDef_12 + card Kv + 1))
        fun x : Bool × J × Option absSumDef_12 ⊕ J ⊕ Bool × J × Kv → F =>
        propIndicator ((∀ a, x (.inr (.inl a)) = propIndicator (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = IsSumEqZeroPred6 (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := by
  refine ⟨801, fun J absSumDef_12 Kv _ _ _ q hq => ?_⟩
  obtain ⟨g, hg⟩ := combinatorics_graph_exists_lem_392 (J := J) q
  refine ⟨fun k => IsAbsIffPred28 (fun a s => ∀ t, k (false, a, some t) = k (true, s, some t)) (List.ofFn g)
    (fun a => k (false, a, none)) (fun s => k (true, s, none)), fun k a b s h h' => abs_ne_lem_6 h h',
    fun k a s h => abs_eq_lem_538 h, fun k γ => ?_, ?_⟩
  · by_contra! hc
    obtain ⟨r, a, ha, hs⟩ := hg _ _ hc.1 hc.2
    simp only [mem_filter, mem_univ, true_and] at ha hs
    exact combinatorics_graph_ne_lem_10 (a := a) (s := g r a) ha.1
      hs.1 (fun t => (ha.2.1 t).trans (hs.2.1 t).symm) ha.2.2 hs.2.2 (g r) (by simp) rfl
  · have h2 := Nat.le_mul_of_pos_left (card J * (card absSumDef_12 + card Kv + 1)) (Nat.one_le_pow 2 q hq)
    refine (CombinatoricsGraphStruct18 (ι := Bool × J × Option absSumDef_12 ⊕ J ⊕ Bool × J × Kv) (List.ofFn g)
      (fun a => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (false, a, none))) (fun s => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (true, s, none)))
      (fun a => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inl a))) (fun a t => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (false, a, some t)))
      (fun s t => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (true, s, some t))) (fun a v => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (false, a, v))))
      fun s v => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (.inr (true, s, v)))).mono ?_ fun _ => rfl
    rw [List.length_ofFn]; nlinarith

end
end PlacedTensorLiouville.PlaquetteModels
