module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

def sumDef_272 {l : ℕ} (L : Finset (Fin l)) (s : BitHypercube l) : BitHypercube l := ∑ i ∈ L, Pi.single i (s i)

private lemma combinatorics_graph_eq_lem_4444 {ι B : Type} {f : (ι → F) → F} (h : LinearRecurrenceNs152 f) : LinearRecurrenceNs152 fun y : ι ⊕ B → F => f fun j => y (.inl j) := by
  obtain ⟨i, φ, hφ⟩ := h
  exact ⟨.inl i, φ, fun y => hφ _⟩

private lemma combinatorics_graph_eq_lem_3858 {ι : Type} (i : ι) : LinearRecurrenceNs152 fun x : ι → F => x i := ⟨i, id, fun _ => rfl⟩

lemma CoreArithmeticStruct284 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BitHypercube l} {u : (ι → F) → BitHypercube l × Q → F} {v : (ι → F) → K → F},
      (∀ i, LinearRecurrenceNs152 (s · i)) → (∀ p, LinearRecurrenceNs152 (u · p)) → (∀ k, LinearRecurrenceNs152 (v · k)) →
      TensorLiouvilleNs122 (129 * #L * card (BitHypercube l × Q) + card K) fun x =>
        propIndicator (∀ k, v x k = u x ((r k).1 + sumDef_272 L (s x), (r k).2)) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v hs hu core_arithmetic_eq_lem_15176
    refine (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (core_arithmetic_eq_lem_15176 k) (hu (r k)) (core_arithmetic_eq_lem_15176 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [sumDef_272]
  | @insert i L hi ih =>
    intro ι s u v hs hu core_arithmetic_eq_lem_15176
    have tensor_liouville_eq_lem_910 : TensorLiouvilleNs122 (card (BitHypercube l × Q) * 128) fun y : ι ⊕ (BitHypercube l × Q) → F =>
        propIndicator (∀ p : BitHypercube l × Q, y (.inr p) = if s (fun j => y (.inl j)) i = 1
          then u (fun j => y (.inl j)) (p.1 + Pi.single i 1, p.2) else u (fun j => y (.inl j)) p) :=
      card_eq_lem_458 fun p => core_arithmetic_eq_lem_21330 (combinatorics_graph_eq_lem_3858 (Sum.inr p : ι ⊕ (BitHypercube l × Q))) (combinatorics_graph_eq_lem_4444 (hs i)) (combinatorics_graph_eq_lem_4444 (hu p)) (combinatorics_graph_eq_lem_4444 (hu _))
        fun a b c e => a = if b = 1 then e else c
    have h := tensor_liouville_eq_lem_780 tensor_liouville_eq_lem_910 (ih (ι := ι ⊕ (BitHypercube l × Q)) (s := fun y => s fun j => y (.inl j))
      (u := fun y p => y (.inr p)) (v := fun y => v fun j => y (.inl j)) (fun j => combinatorics_graph_eq_lem_4444 (hs j))
      (fun p => combinatorics_graph_eq_lem_3858 (Sum.inr p : ι ⊕ (BitHypercube l × Q))) (fun k => combinatorics_graph_eq_lem_4444 (core_arithmetic_eq_lem_15176 k)))
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (q := fun x => ∀ k, v x k = u x ((r k).1 + sumDef_272 (insert i L) (s x), (r k).2)) h
      (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x b => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr]
      have hsum : sumDef_272 (insert i L) (s x) = sumDef_272 L (s x) + Pi.single i (s x i) := by
        rw [sumDef_272, sumDef_272, Finset.sum_insert hi, add_comm]
      constructor
      · rintro ⟨h1, h2⟩
        have hb : b = fun p => u x (p.1 + Pi.single i (s x i), p.2) := by
          funext p
          rcases core_arithmetic_eq_zero_lem_560 (s x i) with h | h <;> simp [h, h1 p]
        refine ⟨hb, fun k => ?_⟩
        rw [h2 k, hb, hsum]
        simp only [add_assoc]
      · rintro ⟨rfl, h⟩
        refine ⟨fun p => ?_, fun k => ?_⟩
        · rcases core_arithmetic_eq_zero_lem_560 (s x i) with h | h <;> simp [h]
        · rw [h k, hsum]
          simp only [add_assoc]
    · rw [Finset.card_insert_of_notMem hi]
      apply le_of_eq
      ring

lemma core_arithmetic_eq_lem_20690 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) {s : (ι → F) → BitHypercube l}
    {u : (ι → F) → BitHypercube l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, LinearRecurrenceNs152 (s · i)) (hu : ∀ p, LinearRecurrenceNs152 (u · p))
    (core_arithmetic_eq_lem_15176 : ∀ k, LinearRecurrenceNs152 (v · k)) :
    TensorLiouvilleNs122 (129 * l * card (BitHypercube l × Q) + card K) fun x => propIndicator (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa [sumDef_272, Finset.univ_sum_single] using CoreArithmeticStruct284 r Finset.univ hs hu core_arithmetic_eq_lem_15176

lemma core_arithmetic_eq_lem_21052 {l T : ℕ} (τ : BitHypercube l → BitHypercube T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) :
    TensorLiouvilleNs180 (card (BitHypercube l × Q) + ((129 * l * card (BitHypercube l × Q) + card (BitHypercube l × Q)) +
      (129 * l * card (BitHypercube l × Q) + card K))) fun z : BitHypercube T → Fin l ⊕ BitHypercube l × Q ⊕ K → F =>
      propIndicator (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  classical
  have h1 := core_arithmetic_eq_lem_20690 (ι := BitHypercube T × ((Fin l ⊕ BitHypercube l × Q ⊕ K) ⊕ BitHypercube l × Q)) (K := BitHypercube l × Q) id
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (0, .inl (.inr (.inl p))))
    (v := fun x p => x (0, .inr p)) (fun _ => combinatorics_graph_eq_lem_3858 _) (fun _ => combinatorics_graph_eq_lem_3858 _) (fun _ => combinatorics_graph_eq_lem_3858 _)
  have h2 := core_arithmetic_eq_lem_20690 (ι := BitHypercube T × ((Fin l ⊕ BitHypercube l × Q ⊕ K) ⊕ BitHypercube l × Q)) r
    (s := fun x i => x (0, .inl (.inl i))) (u := fun x p => x (τ p.1, .inr p))
    (v := fun x k => x (0, .inl (.inr (.inr k)))) (fun _ => combinatorics_graph_eq_lem_3858 _) (fun _ => combinatorics_graph_eq_lem_3858 _) (fun _ => combinatorics_graph_eq_lem_3858 _)
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (B := BitHypercube l × Q) (prod_eq_lem_326 (T := T) (tensor_liouville_eq_lem_780 h1 h2))) le_rfl fun z => ?_
  simp only [← sum_prod_iff_lem_12]
  symm
  refine TensorLiouvilleNs80.sum_eq_lem_2570 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun b => ?_
  simp only [add_zero, Sum.elim_inl, Sum.elim_inr, id]
  constructor
  · intro H
    have hb : b = fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2))) :=
      funext fun g => funext fun p => (H g).1 p
    refine ⟨hb, fun g k d hd => ?_⟩
    subst hd
    rw [(H g).2 k, hb]
  · rintro ⟨rfl, H⟩
    exact fun g => ⟨fun p => rfl, fun k => H g k _ rfl⟩

theorem core_arithmetic_eq_lem_17916 {T' l T : ℕ} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Q : Type) [Fintype Q] (S : BitHypercube l → Prop) :
    IsTensorLiouvilleEqPred28 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BitHypercube T → BitHypercube l × Q ⊕ Q × {j // S j} → F =>
      propIndicator (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  classical
  have two : ∀ a : BitHypercube l, a + a = 0 := fun a => funext fun i => by
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize a i = x
    revert x
    decide
  have hε : ∀ g' (a d : BitHypercube l), ε (g', a) + ε (0, d) = ε (g', a + d) := fun g' a d => by
    rw [← map_add, Prod.mk_add_mk, add_zero]
  have hl : l ≤ T := by
    have h := Fintype.card_congr ε.toEquiv
    simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add] at h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  have h := core_arithmetic_eq_lem_21052 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)
  refine ⟨Fin l, inferInstance, _, fun _ g i => (ε.symm g).2 i, by simpa using hl, tensor_liouville_eq_lem_310 h ?_ fun _ => rfl, ?_⟩
  · have hK : card (Q × {j // S j}) ≤ 2 ^ l * card Q := by
      rw [Fintype.card_prod, mul_comm]
      exact Nat.mul_le_mul_right _ ((Fintype.card_subtype_le _).trans (by simp))
    have hB : card (BitHypercube l × Q) = 2 ^ l * card Q := by simp
    rw [hB]
    calc _ ≤ 1000 * (l + 1) * (2 ^ l * card Q) := by nlinarith [Nat.zero_le (l * (2 ^ l * card Q))]
      _ = _ := by ring
  · intro _ x
    show propIndicator _ = propIndicator _
    congr 1
    apply propext
    simp only [Sum.elim_inl, Sum.elim_inr]
    constructor
    · intro H g' a q j
      have := H (ε (g', a)) (q, j) (j.1 + a) (by simp)
      rw [hε, add_comm a, add_assoc, two, add_zero] at this
      simpa [add_comm j.1 a, add_assoc, two] using this
    · intro H g k d hd
      obtain ⟨⟨g', a⟩, rfl⟩ := ε.surjective g
      obtain ⟨q, j⟩ := k
      simp only [AddEquiv.symm_apply_apply] at hd
      subst hd
      rw [hε, add_comm _ a, ← add_assoc, two, zero_add]
      simpa [add_comm j.1 a, add_assoc, two] using H g' a q j

end
end PlacedTensorLiouville.PlaquetteModels
