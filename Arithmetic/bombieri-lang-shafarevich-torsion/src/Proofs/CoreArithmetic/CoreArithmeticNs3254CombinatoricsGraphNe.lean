module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

section
variable {D i u m m' : ℕ} {p : TensorLiouvilleNs32} {X A CoreArithmeticNs2402 : Type} [Fintype A] [Fintype CoreArithmeticNs2402] {f : X → ConvexMeasureNs1494} {f' : X → A → ConvexMeasureNs1494}
  {n : X → A → Bool → ℕ}
lemma combinatorics_graph_ne_lem_68 (h : ∀ x, ConvexMeasureNs88 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) : ConvexMeasureNs88 D i p u m f f' n :=
  fun x => h x ()
lemma core_arithmetic_eq_lem_24936 (h : ConvexMeasureNs88 D i p u m f f' n) (x : X) :
    ConvexMeasureNs88 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x := fun _ => h x
lemma core_arithmetic_eq_lem_254 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : ConvexMeasureNs88 D i p u m f f' n :=
  ((ConvexMeasureNs88.const (f := fun _ : X => 0) (m := m) (fun _ => WittSubspaceNs1200.mvpoly_poly_eq_lem_20) fun _ => by simp).mono u.zero_le le_rfl).congr h
    fun x k => by simp [h']
lemma core_arithmetic_eq_lem_124 (h : ConvexMeasureNs88 D i p u m f f' n) (M : X → ConvexMeasureNs1494) (he : ∀ x, WittSubspaceNs1200 0 i (M x)) (hn : ∀ x, norm_integral_eq_of_measurable_lem D (M x) ≤ 2 ^ m') :
    ConvexMeasureNs88 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.sum_eq_lem_44 (B := Unit) (fun x _ => M x) (fun x _ => x) (fun x _ => he x) fun x => by simpa using hn x).congr
    (fun x => by simp) fun x k => by simp [Fintype.sum_prod_type]
lemma core_arithmetic_prop_lem_2638 (h : ConvexMeasureNs88 D i p u m f f' n) {n' : X → A → Bool → ℕ} (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    ConvexMeasureNs88 D i p u m f f' n' := h.congr (fun _ => rfl) fun x k => sum_congr rfl fun a _ => by
  by_cases z : f' x a = 0
  exacts [by simp [z], by rw [e x a z]]
lemma core_arithmetic_eq_lem_8792 {f' : X → (A → F) → ConvexMeasureNs1494} {g : X → (A → F) → Bool × CoreArithmeticNs2402 → F}
    (h : ConvexMeasureNs88 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    ConvexMeasureNs88 D i p u m f (fun x (a : A ⊕ Bool × CoreArithmeticNs2402 → F) =>
      propIndicator ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := h.congr (fun _ => rfl) fun x k => by
  rw [sum_eq_lem_2646]
  refine sum_congr rfl fun a _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr, mul_left_comm _ (propIndicator (_ = g x _))]
  exact sum_exists_lem_338 (g x a) fun b => propIndicator ((fun c => wt fun j => b (c, j)) = k) * f' x a
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma core_arithmetic_eq_of_sum_prod_lem (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → ConvexMeasureNs1494) (f : J → V → ConvexMeasureNs1494) :
    ∑ u : J → V, G (fun j => u j) * (propIndicator (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V, G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  refine (sum_of_injOn (fun (v : {j // R j} → V) j => if c : R j then v ⟨j, c⟩ else v ⟨π j, by grind⟩)
    (fun v _ v' _ e => funext fun j => by simpa [j.2] using congrFun e j) (by simp) (fun u _ n => ?_)
    fun v _ => ?_).symm
  · exact mul_eq_zero_of_right _ (mul_eq_zero_of_left
      (core_arithmetic_eq_zero_lem_742 fun e => n ⟨fun j => u j, by simp, funext fun j => by grind⟩) _)
  · rw [prod_pair h, core_arithmetic_eq_lem_7614 (iff_true_intro (by grind)), core_arithmetic_eq_zero_lem_910, one_mul]
    congr 1
    · exact congrArg G (funext fun j => by simp [j.2])
    · exact prod_congr rfl fun j _ => by grind
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sum_eq_lem_726 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := card_filter ..
lemma sum_eq_lem_1000 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sum_eq_lem_726, Fintype.sum_sum_type]
lemma sum_eq_lem_694 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sum_eq_lem_726, Fintype.sum_prod_type]
lemma sum_eq_zero_lem_268 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sum_eq_lem_726]; exact sum_comm
lemma mvpoly_poly_eq_zero_lem_176 : wt (fun _ : I => (0 : F)) = 0 := by simp [wt]
lemma core_arithmetic_le_lem_4040 (a : I → F) : wt a ≤ card I := card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (det_le_lem_16 : J → K)
def IsInjProdExistsPred (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => propIndicator (κ = det_le_lem_16 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma core_arithmetic_eq_of_inj_prod_lem {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, det_le_lem_16 (ν κ i) = κ) (hi : ∀ κ, (ν κ).Injective)
    (hs : ∀ j, ∃ i, ν (det_le_lem_16 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    CoreArithmeticInjNs2 (IsInjProdExistsPred e det_le_lem_16 y) = ∏ κ, CoreArithmeticInjNs2 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  have tg : ∀ i j, (∀ k, IsInjProdExistsPred e det_le_lem_16 y (i, .inl (.inr k)) = IsInjProdExistsPred e det_le_lem_16 y (j, .inl (.inr k))) ↔
      (∀ κ, (propIndicator (κ = det_le_lem_16 i) : F) = propIndicator (κ = det_le_lem_16 j)) ∧ ∀ t, y (i, .inl (.inr t)) = y (j, .inl (.inr t)) := fun i j =>
    (cont_le_lem_6 e (Sum.elim (fun κ => propIndicator (κ = det_le_lem_16 i)) fun t => y (i, .inl (.inr t)))
      (Sum.elim (fun κ => propIndicator (κ = det_le_lem_16 j)) fun t => y (j, .inl (.inr t)))).trans Sum.forall
  refine core_arithmetic_prop_lem_2592 _ _ ν (fun j m => ?_) fun κ i _ => ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_,
    fun j _ => ⟨fun o => hi κ o, ?_⟩⟩
  · obtain ⟨i, hi⟩ := hs j
    exact ⟨_, i, by rw [hi]; exact m, hi⟩
  · have := ((tg _ _).1 m.2.2).1 κ
    simp only [hk, core_arithmetic_eq_zero_lem_910] at this
    exact core_arithmetic_iff_lem_890.1 this.symm
  · simp [tg, hk]
lemma core_arithmetic_eq_lem_16948 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F} (h : ∀ p, LinearRecurrenceNs152 (y · p)) (p) :
    LinearRecurrenceNs152 fun z => IsInjProdExistsPred e det_le_lem_16 (y z) p := by
  rcases p with ⟨j, (b | t) | v⟩
  · exact h _
  · simp only [IsInjProdExistsPred, Sum.elim_inl, Sum.elim_inr, Function.extend_def]
    refine LinearRecurrenceNs152.linear_recurrence_prop_lem (fun q => ?_) fun _ => .const _
    generalize Classical.choose q = a
    rcases a with a | a
    exacts [LinearRecurrenceNs152.const (ι := ι) (propIndicator (a = det_le_lem_16 j)), h _]
  · exact h _
end

lemma core_arithmetic_eq_of_prod_lem_4 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) : CoreArithmeticInjNs2 (IsInjProdExistsPred e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, CoreArithmeticInjNs2 fun p : I × _ => y (.inl (κ, p.1), p.2)) * ∏ κ, CoreArithmeticInjNs2 fun p : I' × _ => y (.inr (κ, p.1), p.2) := by
  rw [core_arithmetic_eq_of_inj_prod_lem e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (Sum.rec (fun κ i => .inl (κ, i)) fun κ i => .inr (κ, i)) (by rintro (_ | _) _ <;> rfl)
    (by rintro (_ | _) a b h <;> exact congrArg Prod.snd (by simpa using h))
    (by rintro (j | j) <;> exact ⟨j.2, rfl⟩), Fintype.prod_sum_type]
  rfl

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
