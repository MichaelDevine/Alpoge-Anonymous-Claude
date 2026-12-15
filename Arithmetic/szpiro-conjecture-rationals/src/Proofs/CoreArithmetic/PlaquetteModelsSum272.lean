module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562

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

lemma core_arithmetic_eq_lem_22588 {l : ℕ} (s : BitHypercube l) : sumDef_272 univ s = s := univ_sum_single s

lemma CoreArithmeticStruct284 {l : ℕ} {Q K : Type} [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) (L : Finset (Fin l)) :
    ∀ {ι : Type} {s : (ι → F) → BitHypercube l} {u : (ι → F) → BitHypercube l × Q → F} {v : (ι → F) → K → F},
      (∀ i, LinearRecurrenceNs152 (s · i)) → (∀ p, LinearRecurrenceNs152 (u · p)) → (∀ k, LinearRecurrenceNs152 (v · k)) →
      TensorLiouvilleNs122 (129 * #L * card (BitHypercube l × Q) + card K) fun x =>
        propIndicator (∀ k, v x k = u x ((r k).1 + sumDef_272 L (s x), (r k).2)) := by
  induction L using Finset.induction_on with
  | empty =>
    intro ι s u v _ hu core_arithmetic_eq_lem_15176
    refine (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (core_arithmetic_eq_lem_15176 k) (hu (r k)) (core_arithmetic_eq_lem_15176 k) fun a b _ => a = b).mono (by simp) fun x => ?_
    simp [sumDef_272]
  | insert i L hi ih =>
    intro ι s u v hs hu core_arithmetic_eq_lem_15176
    have card_le_lem_910 : TensorLiouvilleNs122 (card (BitHypercube l × Q) * 128) fun x : ι ⊕ BitHypercube l × Q → F => propIndicator (∀ p : BitHypercube l × Q, x (.inr p) =
        u (fun j => x (.inl j)) (p.1 + Pi.single i (s (fun j => x (.inl j)) i), p.2)) := by
      refine tensor_liouville_eq_lem_960 (card_eq_lem_458 fun p : BitHypercube l × Q => core_arithmetic_eq_lem_21330 (.polynomialRingsDef_42 (.inr p)) ((hs i).core_arithmetic_eq_lem_22754 .inl) ((hu p).core_arithmetic_eq_lem_22754 .inl)
        ((hu (p.1 + Pi.single i 1, p.2)).core_arithmetic_eq_lem_22754 .inl) fun w c a b => w = if c = 1 then b else a) fun x => ?_
      rcases core_arithmetic_eq_zero_lem_560 (s (fun j => x (.inl j)) i) with c | c <;> simp [c]
    have IsCombinatoricsGraphLtPred14 := ih (ι := ι ⊕ BitHypercube l × Q) (u := fun x p => x (.inr p)) (fun i => (hs i).core_arithmetic_eq_lem_22754 .inl) (fun _ => .polynomialRingsDef_42 _)
      fun k => (core_arithmetic_eq_lem_15176 k).core_arithmetic_eq_lem_22754 .inl
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 card_le_lem_910 IsCombinatoricsGraphLtPred14) (fun x p => u x (p.1 + Pi.single i (s x i), p.2)) fun x w => ?_) ?_
    · simp only [Sum.elim_inl, Sum.elim_inr, ← funext_iff (f := w)]
      refine and_congr_right fun e => ?_
      simp only [e, sumDef_272, sum_insert hi, add_comm (Pi.single i (s x i) : BitHypercube l), add_assoc]
    · rw [card_insert_of_notMem hi]
      exact le_of_eq (by ring)

lemma core_arithmetic_eq_lem_20690 {l : ℕ} {Q K ι : Type} [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) {s : (ι → F) → BitHypercube l}
    {u : (ι → F) → BitHypercube l × Q → F} {v : (ι → F) → K → F} (hs : ∀ i, LinearRecurrenceNs152 (s · i)) (hu : ∀ p, LinearRecurrenceNs152 (u · p))
    (core_arithmetic_eq_lem_15176 : ∀ k, LinearRecurrenceNs152 (v · k)) :
    TensorLiouvilleNs122 (129 * l * card (BitHypercube l × Q) + card K) fun x => propIndicator (∀ k, v x k = u x ((r k).1 + s x, (r k).2)) := by
  simpa only [core_arithmetic_eq_lem_22588, card_univ, Fintype.card_fin] using CoreArithmeticStruct284 r univ hs hu core_arithmetic_eq_lem_15176

lemma core_arithmetic_eq_lem_21052 {l T : ℕ} (τ : BitHypercube l → BitHypercube T) (Q K : Type) [Fintype Q] [Fintype K] (r : K → BitHypercube l × Q) :
    TensorLiouvilleNs180 (card (BitHypercube l × Q) + ((129 * l * card (BitHypercube l × Q) + card (BitHypercube l × Q)) +
      (129 * l * card (BitHypercube l × Q) + card K))) fun z : BitHypercube T → Fin l ⊕ BitHypercube l × Q ⊕ K → F =>
      propIndicator (∀ g k, ∀ d, d = (r k).1 + (fun i => z g (.inl i)) →
        z g (.inr (.inr k)) = z (g + τ d) (.inr (.inl (d + fun i => z (g + τ d) (.inl i), (r k).2)))) := by
  have h_eq_hyp_1354 := core_arithmetic_eq_lem_20690 (ι := BitHypercube T × ((Fin l ⊕ BitHypercube l × Q ⊕ K) ⊕ BitHypercube l × Q)) id
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (0, .inl (.inr (.inl p))))
    (v := fun w p => w (0, .inr p)) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _
  have h_eq_hyp_5774 := core_arithmetic_eq_lem_20690 (ι := BitHypercube T × ((Fin l ⊕ BitHypercube l × Q ⊕ K) ⊕ BitHypercube l × Q)) r
    (s := fun w i => w (0, .inl (.inl i))) (u := fun w p => w (τ p.1, .inr p))
    (v := fun w k => w (0, .inl (.inr (.inr k)))) (fun _ => .polynomialRingsDef_42 _) (fun _ => .polynomialRingsDef_42 _) fun _ => .polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_310 (tensor_liouville_eq_of_sum_lem_2 (prod_eq_lem_326 (tensor_liouville_eq_lem_780 h_eq_hyp_1354 h_eq_hyp_5774))) le_rfl fun z => ?_
  simp only [prod_eq_lem_438, add_zero, Sum.elim_inl, Sum.elim_inr, id, forall_and, forall_eq]
  refine (PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 (fun g p => z g (.inr (.inl (p.1 + fun i => z g (.inl i), p.2)))) fun y => ?_).symm
  rw [funext_iff]
  simp only [funext_iff]
  exact and_congr_right fun e => by simp only [e]

theorem core_arithmetic_eq_lem_17916 {T' l T : ℕ} (ε : BitHypercube T' × BitHypercube l ≃+ BitHypercube T) (Q : Type) [Fintype Q] (S : BitHypercube l → Prop) :
    IsTensorLiouvilleEqPred28 (1000 * (l + 1) * 2 ^ l * card Q) T fun x : BitHypercube T → BitHypercube l × Q ⊕ Q × {j // S j} → F =>
      propIndicator (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := by
  have hl : l ≤ T := by
    have h : 2 ^ (T' + l) = 2 ^ T := by simpa [pow_add] using Fintype.card_congr ε.toEquiv
    have := Nat.pow_right_injective le_rfl h
    omega
  have hK : card (Q × {j // S j}) ≤ card (BitHypercube l × Q) := by
    rw [Fintype.card_prod, Fintype.card_prod, mul_comm]
    exact Nat.mul_le_mul_right _ (Fintype.card_subtype_le _)
  refine ⟨Fin l, inferInstance, _, fun _ g => (ε.symm g).2, by simpa using hl,
    tensor_liouville_eq_lem_310 (core_arithmetic_eq_lem_21052 (fun d => ε (0, d)) Q (Q × {j // S j}) fun k => (k.2.1, k.1)) ?_ fun _ => rfl,
    fun _ x => core_arithmetic_eq_lem_7614 ?_⟩
  · rw [mul_assoc (1000 * (l + 1)), show 2 ^ l * card Q = card (BitHypercube l × Q) by simp]
    nlinarith [Nat.zero_le (l * card (BitHypercube l × Q))]
  have two : ∀ a b : BitHypercube l, a + (b + a) = b := fun a b => funext fun i => by
    have : ∀ c e : F, c + (e + c) = e := by decide
    exact this _ _
  have core_arithmetic_eq_lem_9458 : ∀ a b : BitHypercube l, b + a + b = a := fun a b => by rw [add_comm, add_comm b a, two]
  rw [ε.surjective.forall]
  simp only [Sum.elim_inl, Sum.elim_inr, forall_eq, Prod.forall, ← map_add, AddEquiv.symm_apply_apply,
    Prod.mk_add_mk, add_zero, two, core_arithmetic_eq_lem_9458, Subtype.forall]

end
end PlacedTensorLiouville.PlaquetteModels
