module

public import Proofs.CoreArithmetic.CoreArithmeticNs70CoreArithmeticNs170

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι X J : Type} [Fintype X] [Fintype J]

def nat_deg_exists_lem_2 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma core_arithmetic_le_lem_4280 (f : X → ℕ) (x : X) : nat_deg_exists_lem_2 f x ≤ card X := card_le_univ _

lemma inj_card_exists_lem_2 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : nat_deg_exists_lem_2 f x = q x := by
  rw [nat_deg_exists_lem_2, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma core_arithmetic_eq_of_inj_lem_94 {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma abs_iff_lem_22 {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma inj_eq_lem_364 {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := abs_iff_lem_22 (a := k x) (b := k y) (hW x) (hW y)
  have b := abs_iff_lem_22 (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma core_arithmetic_eq_of_inj_lem_80 {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, LinearRecurrenceNs152 (k · z i))
    (hp : ∀ z i, LinearRecurrenceNs152 (p · z i)) : IsTensorLiouvilleEqPred58 (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      propIndicator (∀ z, matrixDef_726 (p x z) = nat_deg_exists_lem_2 (fun z => matrixDef_726 (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => core_arithmetic_eq_of_inj_lem_94 (inj_eq_lem_364 (k := fun z => matrixDef_726 (k x z)) he hw) hn
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have polynomial_rings_lt_lem_158 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, polynomial_rings_lt_lem_158⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (normDef_18 w (e z))
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_780
    (card_eq_lem_458 fun z => PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 w (fun i => (hp z i).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => .const (normDef_18 w (n + 1) i)) (.const 0)
      (.const 1))
    (card_eq_lem_458 fun i : Fin n => TensorLiouvilleNs122.tensor_liouville_lt_lem (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (tensor_liouville_eq_lem_876 _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => normDef_18 w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).core_arithmetic_eq_lem_22754 Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).core_arithmetic_eq_lem_22754 Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have h_step_hyp_11630 : ∀ i : Fin (n + 1), matrixDef_726 (normDef_18 w i) = i := fun i => abs_le_lem_134 (by omega)
  have mvpolyPolyIdealDef_138 : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => matrixDef_726 (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, nat_deg_exists_lem_2 (fun z => matrixDef_726 (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => inj_card_exists_lem_2 q' a z
  have IsIdealIffPred14 : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← abs_le_lem_134 (hw z), ← abs_le_lem_134 (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    abs_le_lem_134 (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (core_arithmetic_eq_lem_9354 rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => IsIdealIffPred14 z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => matrixDef_726 (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, abs_le_lem_134 (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((mvpolyPolyIdealDef_138 q' mono z).symm.trans (mvpolyPolyIdealDef_138 _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (mvpolyPolyIdealDef_138 _ mono z).symm⟩
  · subst h1
    simp only [mvpolyPolyIdealDef_138 _ (hq x)] at h2
    have hp' : ∀ z, p x z = normDef_18 w (q x z) := fun z => core_arithmetic_eq_lem_9354 (h2 z)
    have inj : ∀ i j : Fin (n + 1), normDef_18 w i = normDef_18 w j → i = j := fun i j a => Fin.ext (by rw [← h_step_hyp_11630, a, h_step_hyp_11630])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, abs_le_lem_134 (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma core_arithmetic_iff_of_inj_lem_6 (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) x / 2 = nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) y / 2 ∧
      nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) x % 2 ≠ nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := core_arithmetic_eq_of_inj_lem_94 (inj_eq_lem_364 (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← abs_iff_lem_22 (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : nat_deg_exists_lem_2 (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, abs_iff_lem_22 (hW z) (hW y)]
        omega)
    rw [inj_card_exists_lem_2 q hq, card_product, card_univ, Fintype.card_bool] at this
    omega
  let σ : J × Bool → J × Bool := fun x => q.symm ⟨if (q x : ℕ) % 2 = 0 then q x + 1 else q x - 1, by
    have := (q x).2; split_ifs <;> omega⟩
  have hσ : ∀ x, (q (σ x) : ℕ) = if (q x : ℕ) % 2 = 0 then (q x : ℕ) + 1 else q x - 1 := fun x => by simp [σ]
  have key : ∀ x, k (σ x).1 = k x.1 := fun x => by
    have := hσ x
    split_ifs at this with c
    exacts [even _ _ this c, (even _ _ (by omega) (by omega)).symm]
  refine ⟨σ, fun x y => ?_, key, fun i j a b c => ?_⟩
  · have := hσ x
    rw [inj_card_exists_lem_2 q hq, inj_card_exists_lem_2 q hq, ← q.injective.eq_iff, Fin.ext_iff]
    split_ifs at this <;> omega
  · have up : ∀ i j, k i = k j → (σ (j, false)).2 = true → (q (i, false) : ℕ) < q (σ (j, false)) := fun i j a b => by
      refine (lt _ _).2 (.inr ⟨a.trans (key (j, false)).symm, ?_⟩)
      rw [show σ (j, false) = ((σ (j, false)).1, true) from Prod.ext rfl b]
      exact hb _ _
    have := up i j a c; have := up j i a.symm b; have := up i i rfl b; have := up j j rfl c
    have h1 := hσ (i, false); have h2 := hσ (j, false)
    refine congrArg Prod.fst (q.injective (Fin.ext ?_) : (i, false) = (j, false))
    split_ifs at h1 h2 <;> omega

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
