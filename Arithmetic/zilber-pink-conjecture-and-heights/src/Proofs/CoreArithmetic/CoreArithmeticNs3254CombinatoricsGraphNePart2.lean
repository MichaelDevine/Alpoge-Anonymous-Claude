module

public import Proofs.CombinatoricsGraph.PlaquetteModelsCombinatoricsGraph322Part2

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
variable {D i u m m' : ℕ} {p : TensorLiouvilleNs32} {X A CoreArithmeticNs2402 : Type} [Fintype A] [Fintype CoreArithmeticNs2402] {f : X → ConvexMeasureNs1494}
  {f' : X → A → ConvexMeasureNs1494} {n : X → A → Bool → ℕ}
lemma combinatorics_graph_ne_lem_68 (h : ∀ x, ConvexMeasureNs88 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x) :
    ConvexMeasureNs88 D i p u m f f' n :=
  fun x => h x ()
lemma core_arithmetic_eq_lem_24936 (h : ConvexMeasureNs88 D i p u m f f' n) (x : X) :
    ConvexMeasureNs88 D i p u m (fun _ : Unit => f x) (fun _ => f' x) fun _ => n x :=
  fun _ => h x
lemma core_arithmetic_eq_lem_254 (h : ∀ x, f x = 0) (h' : ∀ x a, f' x a = 0) : ConvexMeasureNs88 D i p u m f f' n :=
  ((ConvexMeasureNs88.const (f := fun _ : X => (0 : ConvexMeasureNs1494)) (m := 0) (fun _ => WittSubspaceNs1200.mvpoly_poly_eq_lem_20) fun _ => by simp).mono
    (Nat.zero_le _) (Nat.zero_le _)).congr h fun _ _ => by simp [h']
lemma core_arithmetic_eq_lem_124 (h : ConvexMeasureNs88 D i p u m f f' n) (M : X → ConvexMeasureNs1494) (he : ∀ x, WittSubspaceNs1200 0 i (M x))
    (hn : ∀ x, norm_integral_eq_of_measurable_lem D (M x) ≤ 2 ^ m') :
    ConvexMeasureNs88 D i p u (m' + m) (fun x => M x * f x) (fun x a => M x * f' x a) n :=
  (h.sum_eq_lem_44 (fun x (_ : Unit) => M x) (fun x _ => x) (fun x _ => he x) fun x => by
    simpa using hn x).congr (fun _ => by simp) fun _ _ => by simp [Fintype.sum_prod_type]
lemma core_arithmetic_prop_lem_2638 (h : ConvexMeasureNs88 D i p u m f f' n) {n' : X → A → Bool → ℕ}
    (e : ∀ x a, f' x a ≠ 0 → n' x a = n x a) :
    ConvexMeasureNs88 D i p u m f f' n' :=
  h.congr (fun _ => rfl) fun x _ => sum_congr rfl fun a _ => by
    by_cases z : f' x a = 0 <;> simp [z, e]
lemma core_arithmetic_eq_lem_8792 {f' : X → (A → F) → ConvexMeasureNs1494} {g : X → (A → F) → Bool × CoreArithmeticNs2402 → F}
    (h : ConvexMeasureNs88 D i p u m f f' fun x a c => wt fun j => g x a (c, j)) :
    ConvexMeasureNs88 D i p u m f (fun x (a : A ⊕ Bool × CoreArithmeticNs2402 → F) =>
      propIndicator ((fun q => a (.inr q)) = g x fun k => a (.inl k)) * f' x fun k => a (.inl k))
      fun _ a c => wt fun j => a (.inr (c, j)) := by
  refine h.congr (fun _ => rfl) fun x k => ?_
  rw [sum_eq_lem_2646]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g x a) fun b hb => by simp [hb]]
  simp
end

section
variable {J V : Type} [Fintype J] [Fintype V] {π : J → J} {R : J → Prop}
lemma core_arithmetic_eq_of_sum_prod_lem (h : ∀ j, π (π j) = j ∧ (π j = j → R j) ∧ (π j ≠ j → (R (π j) ↔ ¬ R j)))
    (G : ({j // R j} → V) → ConvexMeasureNs1494) (f : J → V → ConvexMeasureNs1494) :
    ∑ u : J → V, G (fun j => u j) * (propIndicator (∀ j, u j = u (π j)) * ∏ j, f j (u j)) =
      ∑ v : {j // R j} → V,
        G v * ∏ j : {j // R j}, (f j (v j) * if π j = j then 1 else f (π j) (v j)) := by
  have hπ : ∀ j, ¬ R j → R (π j) := by grind
  let φ : ({j // R j} → V) → J → V := fun v j => if c : R j then v ⟨j, c⟩ else v ⟨π j, hπ j c⟩
  have hR : ∀ v (j : {j // R j}), φ v j = v j := fun v j => by simp [φ, j.2]
  have hP : ∀ v j, φ v (π j) = φ v j := fun v j => by simp only [φ]; split_ifs <;> grind
  symm
  refine sum_of_injOn φ (fun v _ w _ e => funext fun j => by simpa only [hR] using congrFun e j)
    (by simp) (fun u _ hu => ?_) fun v _ => ?_
  · rw [core_arithmetic_eq_zero_lem_742, zero_mul, mul_zero]
    refine fun hc => hu ⟨fun j => u j, by simp, funext fun j => ?_⟩
    by_cases c : R j <;> simp [φ, c, hc j]
  · rw [core_arithmetic_eq_zero_lem_194 fun j => (hP v j).symm, one_mul, prod_pair h]
    simp only [hR, hP]
end

section
variable {I I' : Type} [Fintype I] [Fintype I']
lemma sum_eq_lem_726 (a : I → F) : wt a = ∑ j, if a j = 1 then 1 else 0 := by
  simp [wt]
lemma sum_eq_lem_1000 (a : I ⊕ I' → F) : wt a = wt (fun j => a (.inl j)) + wt fun j => a (.inr j) := by
  simp only [sum_eq_lem_726, Fintype.sum_sum_type]
lemma sum_eq_lem_694 (a : I × I' → F) : wt a = ∑ i, wt fun j => a (i, j) := by
  simp only [sum_eq_lem_726, Fintype.sum_prod_type]
lemma sum_eq_zero_lem_268 (a : I → I' → F) : ∑ i, wt (a i) = ∑ j, wt fun i => a i j := by
  simp only [sum_eq_lem_726]
  exact sum_comm
lemma mvpoly_poly_eq_zero_lem_176 : wt (fun _ : I => (0 : F)) = 0 := by
  simp [wt]
lemma core_arithmetic_le_lem_4040 (a : I → F) : wt a ≤ card I :=
  card_le_univ _
end

section
variable {K J T T' V : Type} [Fintype K] (e : K ⊕ T ↪ T') (det_le_lem_16 : J → K)
def IsInjProdExistsPred (y : J × ((Bool ⊕ T) ⊕ V) → F) (p : J × ((Bool ⊕ T') ⊕ V)) : F :=
  p.2.elim (Sum.elim (fun b => y (p.1, .inl (.inl b)))
    (Function.extend e (Sum.elim (fun κ => propIndicator (κ = det_le_lem_16 p.1)) fun t => y (p.1, .inl (.inr t))) 0))
    fun v => y (p.1, .inr v)
lemma core_arithmetic_eq_of_inj_prod_lem {I : K → Type} (ν : ∀ κ, I κ → J) (hk : ∀ κ i, det_le_lem_16 (ν κ i) = κ)
    (hi : ∀ κ, (ν κ).Injective) (hs : ∀ j, ∃ i, ν (det_le_lem_16 j) i = j) (y : J × ((Bool ⊕ T) ⊕ V) → F) :
    CoreArithmeticInjNs2 (IsInjProdExistsPred e det_le_lem_16 y) = ∏ κ, CoreArithmeticInjNs2 fun p : I κ × _ => y (ν κ p.1, p.2) := by
  refine core_arithmetic_prop_lem_2592 (fun κ p => y (ν κ p.1, p.2)) _ ν (fun j hj => ?_) fun κ i _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun κ' j m => ?_, fun j _ => ⟨fun q => hi κ q, ?_⟩⟩
  · obtain ⟨i, q⟩ := hs j
    exact ⟨det_le_lem_16 j, i, by rw [q]; exact hj, q⟩
  · have q := m.2.2 (e (.inl κ))
    simp only [IsInjProdExistsPred, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply, hk] at q
    exact core_arithmetic_iff_lem_890.1 (q.symm.trans (core_arithmetic_eq_zero_lem_194 trivial))
  · simp only [IsInjProdExistsPred, Sum.elim_inl, Sum.elim_inr]
    rw [cont_le_lem_6]
    simp [Sum.forall, hk]
lemma core_arithmetic_eq_lem_16948 {ι : Type} [Nonempty ι] {y : (ι → F) → J × ((Bool ⊕ T) ⊕ V) → F}
    (h : ∀ p, LinearRecurrenceNs152 (y · p)) (p) :
    LinearRecurrenceNs152 fun z => IsInjProdExistsPred e det_le_lem_16 (y z) p := by
  obtain ⟨j, (b | t) | v⟩ := p
  · exact h (j, .inl (.inl b))
  · by_cases q : ∃ a, e a = t
    · obtain ⟨a | t, rfl⟩ := q <;>
        simp only [IsInjProdExistsPred, Sum.elim_inl, Sum.elim_inr, e.injective.extend_apply]
      exacts [LinearRecurrenceNs152.const _, h (j, .inl (.inr t))]
    · simp only [IsInjProdExistsPred, Sum.elim_inl, Sum.elim_inr, Function.extend_apply' _ _ _ q, Pi.zero_apply]
      exact LinearRecurrenceNs152.const _
  · exact h (j, .inr v)
end

lemma core_arithmetic_eq_of_prod_lem_4 {K K' I I' T T' V : Type} [Fintype K] [Fintype K'] (e : (K ⊕ K') ⊕ T ↪ T')
    (y : (K × I ⊕ K' × I') × ((Bool ⊕ T) ⊕ V) → F) :
    CoreArithmeticInjNs2 (IsInjProdExistsPred e (Sum.map Prod.fst Prod.fst) y) =
      (∏ κ, CoreArithmeticInjNs2 fun p : I × _ => y (.inl (κ, p.1), p.2)) *
        ∏ κ, CoreArithmeticInjNs2 fun p : I' × _ => y (.inr (κ, p.1), p.2) :=
  (core_arithmetic_eq_of_inj_prod_lem e _ (I := Sum.elim (fun _ => I) fun _ => I')
    (fun | .inl κ => fun i => .inl (κ, i) | .inr κ => fun i => .inr (κ, i))
    (by rintro (κ | κ) i <;> rfl) (by rintro (κ | κ) a b ⟨⟩ <;> rfl)
    (by rintro (⟨κ, i⟩ | ⟨κ, i⟩) <;> exact ⟨i, rfl⟩) y).trans (Fintype.prod_sum_type _)

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs3254
