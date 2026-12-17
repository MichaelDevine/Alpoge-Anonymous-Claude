module

public import Proofs.Finset.FinsetCardOption5

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs135
open Finset aux_sym_10366 Classical
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
attribute [local instance] Val.aux_sym_209

variable {ι X J : Type} [Fintype X] [Fintype J]

def aux_sym_233 (f : X → ℕ) (x : X) : ℕ := #{y | f y < f x}

lemma aux_le_lem_6615 (f : X → ℕ) (x : X) : aux_sym_233 f x ≤ card X := card_le_univ _

lemma aux_eq_lem_5661 {f : X → ℕ} {m : ℕ} (q : X ≃ Fin m) (h : StrictMono fun i => f (q.symm i)) (x : X) : aux_sym_233 f x = q x := by
  rw [aux_sym_233, ← Fin.card_Iio, ← card_map q.toEmbedding]
  refine congrArg _ (Finset.ext fun i => ?_)
  simp only [mem_map_equiv, mem_filter, mem_univ, true_and, mem_Iio, ← h.lt_iff_lt, Equiv.symm_apply_apply]

lemma exists_of_card_lem_9 {f : X → ℕ} (hf : f.Injective) {m : ℕ} (hm : card X = m) :
    ∃ q : X ≃ Fin m, StrictMono fun i => f (q.symm i) := by
  let e := (Fintype.equivFinOfCardEq hm).symm
  exact ⟨((Tuple.sort (f ∘ e)).trans e).symm, (Tuple.monotone_sort (f ∘ e)).strictMono_of_injective
    ((hf.comp e.injective).comp (Equiv.injective _))⟩

lemma aux_lem_2803 {a b e e' W : ℕ} (h : e < W) (h' : e' < W) : a * W + e < b * W + e' ↔ a < b ∨ a = b ∧ e < e' := by
  rcases lt_trichotomy a b with l | l | l
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega
  · simp [l]
  · have := Nat.mul_le_mul_right W (Nat.succ_le_of_lt l)
    rw [Nat.succ_mul] at this; omega

omit [Fintype X] in
lemma aux_injective_lem_271 {k e : X → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ x, e x < W) :
    Function.Injective fun x => k x * W + e x := fun x y h => by
  have a := aux_lem_2803 (a := k x) (b := k y) (hW x) (hW y)
  have b := aux_lem_2803 (a := k y) (b := k x) (hW y) (hW x)
  exact he (by simp only at h; omega)

lemma card_eq_lem_122 {h w : ℕ} (hX : card X < 2 ^ w) {e : X → ℕ} (he : e.Injective) (hw : ∀ z, e z < 2 ^ w)
    {k : (ι → F) → X → Fin h → F} {p : (ι → F) → X → Fin w → F} (hk : ∀ z i, aux_sym_9419 (k · z i))
    (hp : ∀ z i, aux_sym_9419 (p · z i)) : auxDef_9346 (3000 * card X * (h + 2 * w + 1) * (w + 2) ^ 2) fun x =>
      aux_sym_294 (∀ z, aux_sym_8261 (p x z) = aux_sym_233 (fun z => aux_sym_8261 (k x z) * 2 ^ w + e z) z) := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact aux_lem_33111 aux_lem_2250 fun x => by simp
  obtain ⟨n, hn⟩ : ∃ n, card X = n + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  choose q hq using fun x => exists_of_card_lem_9 (aux_injective_lem_271 (k := fun z => aux_sym_8261 (k x z)) he hw) hn
  have v : ∀ t, aux_sym_9419 fun x : ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w) → F => x (.inr t) := fun t => aux_sym_9419.aux_sym_353 _
  have aux_sym_6643 : 0 < w := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have : Nonempty (ι ⊕ Fin (n + 1) × (Fin h ⊕ Fin w)) := ⟨.inr (0, .inr ⟨0, aux_sym_6643⟩)⟩
  let val : (ι → F) → X → Fin h ⊕ Fin w → F := fun x z => Sum.elim (k x z) (aux_sym_7789 w (e z))
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (aux_lem_26413
    (card_lem_107 fun z => AuxNs385.ZmodFinsetNs5.aux_iff_lem_1013 w (fun i => (hp z i).aux_sym_9758 Sum.inl) (fun i => .const (aux_sym_7789 w (n + 1) i)) (.const 0)
      (.const 1))
    (card_lem_107 fun i : Fin n => aux_sym_5976.aux_lem_453 (fun b => v (i.castSucc, .inl b)) (fun b => v (i.succ, .inl b))
      (fun b => v (i.castSucc, .inr b)) fun b => v (i.succ, .inr b)))
    (aux_lem_30474 _ (X ⊕ Fin (n + 1)) (Fin w) (Fin h ⊕ Fin w) (w + 1)
      (fun x => Sum.elim (p fun i => x (.inl i)) fun i => aux_sym_7789 w i)
      (fun x => Sum.elim (val fun i => x (.inl i)) fun i t => x (.inr (i, t)))
      (by simp [pow_succ]; omega) ?_ ?_))
    (fun x t => val x ((q x).symm t.1) t.2) fun x A => ?_) ?_
  · rintro (z | i) t
    exacts [(hp z t).aux_sym_9758 Sum.inl, .const _]
  · rintro (z | i) t
    · rcases t with t | t
      exacts [(hk z t).aux_sym_9758 Sum.inl, .const _]
    · exact v _
  swap
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hn]
    have a : (n + 1) * (h + 2 * w + 1) * 1 ≤ (n + 1) * (h + 2 * w + 1) * (w + 2) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * h), Nat.zero_le (n * w)]
  have h_step_10223 : ∀ i : Fin (n + 1), aux_sym_8261 (aux_sym_7789 w i) = i := fun i => aux_sym_845 (by omega)
  have aux_sym_6886 : ∀ q' : X ≃ Fin (n + 1), (StrictMono fun i => aux_sym_8261 (k x (q'.symm i)) * 2 ^ w + e (q'.symm i)) →
      ∀ z, aux_sym_233 (fun z => aux_sym_8261 (k x z) * 2 ^ w + e z) z = q' z := fun q' a z => aux_eq_lem_5661 q' a z
  have aux_sym_6371 : ∀ z z', val x z = val x z' → z = z' := fun z z' a => he (by
    rw [← aux_sym_845 (hw z), ← aux_sym_845 (hw z'), (Sum.elim_eq_iff.1 a).2])
  simp only [Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, true_iff, Sum.forall,
    aux_sym_845 (show n + 1 < 2 ^ w by omega)]
  refine ⟨fun ⟨⟨h1, h2⟩, h3, _⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hA : ∀ z, val x z = fun t => A (⟨_, h1 z⟩, t) := fun z => (h3 z).2 _ (aux_sym_4108 rfl)
    let q' : X ≃ Fin (n + 1) := .ofBijective (fun z => ⟨_, h1 z⟩) ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun z z' a => aux_sym_6371 z z' (by rw [hA, hA, show (⟨_, h1 z⟩ : Fin _) = _ from a]), by simp [hn]⟩)
    have hA' : ∀ i t, A (i, t) = val x (q'.symm i) t := fun i t => by
      rw [hA]; exact congrArg (fun i => A (i, t)) (q'.apply_symm_apply i).symm
    have mono : StrictMono fun i => aux_sym_8261 (k x (q'.symm i)) * 2 ^ w + e (q'.symm i) :=
      Fin.strictMono_iff_lt_succ.2 fun i => by
        simpa only [hA', val, Sum.elim_inl, Sum.elim_inr, aux_sym_845 (hw _)] using h2 i
    have qq : q' = q x := Equiv.ext fun z => Fin.ext ((aux_sym_6886 q' mono z).symm.trans (aux_sym_6886 _ (hq x) z))
    exact ⟨funext fun t => qq ▸ hA' _ _, fun z => (aux_sym_6886 _ mono z).symm⟩
  · subst h1
    simp only [aux_sym_6886 _ (hq x)] at h2
    have hp' : ∀ z, p x z = aux_sym_7789 w (q x z) := fun z => aux_sym_4108 (h2 z)
    have inj : ∀ i j : Fin (n + 1), aux_sym_7789 w i = aux_sym_7789 w j → i = j := fun i j a => Fin.ext (by rw [← h_step_10223, a, h_step_10223])
    refine ⟨⟨fun z => h2 z ▸ (q x z).2, fun i => ?_⟩, fun z => ⟨fun z' a => ?_, fun i a => ?_⟩,
      fun i => ⟨fun z a => ?_, fun j a => by rw [inj i j a]⟩⟩
    · simpa only [val, Sum.elim_inl, Sum.elim_inr, aux_sym_845 (hw _)] using hq x i.castSucc_lt_succ
    · rw [(q x).injective (inj _ _ ((hp' z).symm.trans (a.trans (hp' z'))))]
    · rw [← inj _ _ ((hp' z).symm.trans a)]; simp only [Equiv.symm_apply_apply]
    · rw [inj _ _ (a.trans (hp' z))]; simp only [Equiv.symm_apply_apply]

lemma aux_lem_12883 (k : J → ℕ) {e : J × Bool → ℕ} {W : ℕ} (he : e.Injective) (hW : ∀ z, e z < W)
    (hb : ∀ i j, e (i, false) < e (j, true)) : ∃ σ : J × Bool → J × Bool,
    (∀ x y, aux_sym_233 (fun z => k z.1 * W + e z) x / 2 = aux_sym_233 (fun z => k z.1 * W + e z) y / 2 ∧
      aux_sym_233 (fun z => k z.1 * W + e z) x % 2 ≠ aux_sym_233 (fun z => k z.1 * W + e z) y % 2 ↔ y = σ x) ∧
    (∀ x, k (σ x).1 = k x.1) ∧
    ∀ i j, k i = k j → (σ (i, false)).2 = true → (σ (j, false)).2 = true → i = j := by
  obtain ⟨q, hq⟩ := exists_of_card_lem_9 (aux_injective_lem_271 (k := fun z => k z.1) he hW) (m := card J * 2) (by simp)
  have lt : ∀ x y, (q x : ℕ) < q y ↔ k x.1 < k y.1 ∨ k x.1 = k y.1 ∧ e x < e y := fun x y => by
    rw [← aux_lem_2803 (hW x) (hW y), ← Fin.lt_def, ← hq.lt_iff_lt, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have even : ∀ x y, (q y : ℕ) = q x + 1 → (q x : ℕ) % 2 = 0 → k y.1 = k x.1 := fun x y a b => by
    by_contra c
    have : aux_sym_233 (fun z => k z.1 * W + e z) y = #(({j | k j ≤ k x.1} : Finset J) ×ˢ (univ : Finset Bool)) :=
      congrArg _ (Finset.ext fun z => by
        have := lt x y; have := lt z y; have := lt x z
        simp only [mem_filter, mem_univ, true_and, mem_product, and_true, aux_lem_2803 (hW z) (hW y)]
        omega)
    rw [aux_eq_lem_5661 q hq, card_product, card_univ, Fintype.card_bool] at this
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
    rw [aux_eq_lem_5661 q hq, aux_eq_lem_5661 q hq, ← q.injective.eq_iff, Fin.ext_iff]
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
end aux_sym_4249.AuxNs385.AuxNs135
