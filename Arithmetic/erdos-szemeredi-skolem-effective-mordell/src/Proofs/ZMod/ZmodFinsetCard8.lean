module

public import Proofs.Finset.FinsetCardSumLe7

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs5826
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
noncomputable section
variable [Val]
variable {ι : Type} {T s s' : ℕ}

lemma card_lem_167 {B : Type} [Fintype B] {p : (zmodDef T → ι ⊕ B → F) → Prop} {q : (zmodDef T → ι → F) → Prop}
    (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (f : (zmodDef T → ι → F) → zmodDef T → B → F)
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : AuxNs5964 (card B + s) fun x => aux_sym_294 (q x) :=
  aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (AuxNs385.ZmodFinsetNs5.sum_eq_lem_914 _ (e x)).symm

lemma aux_lem_33436 {p q : (zmodDef T → ι → F) → Prop} (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (h' : AuxNs5964 s' fun x => aux_sym_294 (q x)) :
    AuxNs5964 (s + s') fun x => aux_sym_294 (p x ∧ q x) :=
  aux_lem_11290 (aux_lem_7235 h h') le_rfl fun _ => aux_eq_lem_15625 _ _

lemma card_prod_lem_2 {J : Type} [Fintype J] {Θ : J → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, AuxNs5964 s (Θ j)) :
    AuxNs5964 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, AuxNs5964 (#S * s) fun x => ∏ j ∈ S, Θ j x := fun S => by
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_267.loc (aux_lem_2250 (s := 0))) (by simp) fun _ => by simp
    | insert j S hj ih =>
      exact aux_lem_11290 (aux_lem_7235 (h j) ih) (by rw [card_insert_of_notMem hj]; linarith) fun _ => prod_insert hj
  exact key univ

lemma card_lem_131 {J : Type} [Fintype J] {p : J → (zmodDef T → ι → F) → Prop} (h : ∀ j, AuxNs5964 s fun x => aux_sym_294 (p j x)) :
    AuxNs5964 (card J * s) fun x => aux_sym_294 (∀ j, p j x) :=
  aux_lem_11290 (card_prod_lem_2 h) le_rfl fun _ => prod_eq_lem_133 _

lemma aux_lem_30929 {p : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) :
    AuxNs5964 s fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, p (x g)) :=
  aux_lem_11290 (aux_sym_267.loc h) le_rfl fun _ => prod_eq_lem_133 _

lemma aux_lem_13951 {p : (zmodDef T × ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) :
    AuxNs5964 s fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, p fun q => x (g + q.1) q.2) :=
  aux_lem_11290 (aux_lem_20457 h) le_rfl fun _ => prod_eq_lem_133 _

def finsetSumDef_81 (f : zmodDef T → ℕ) (S : Finset (Fin T)) (g : zmodDef T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma aux_eq_lem_6498 (f : zmodDef T → ℕ) (g : zmodDef T) : finsetSumDef_81 f ∅ g = f g := by simp [finsetSumDef_81]

omit [Val] in
lemma eq_of_finset_lem_169 (f : zmodDef T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : zmodDef T) :
    finsetSumDef_81 f (insert i S) g = finsetSumDef_81 f S g + finsetSumDef_81 f S (g + Pi.single i 1) := by
  rw [finsetSumDef_81, sum_powerset_insert hi]
  refine congrArg _ (sum_congr rfl fun U hU => ?_)
  rw [sum_insert fun h => hi (mem_powerset.1 hU h), add_assoc]

omit [Val] in
lemma sum_eq_lem_767 (f : zmodDef T → ℕ) (g : zmodDef T) : finsetSumDef_81 f univ g = ∑ g', f g' := by
  have val : ∀ (U : Finset (Fin T)) (k : Fin T), (∑ i ∈ U, Pi.single i 1 : zmodDef T) k = if k ∈ U then 1 else 0 :=
    fun U k => by simp [Finset.sum_apply, Pi.single_apply]
  have inj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, Pi.single i 1 := fun U U' h => by
    ext k
    have := congrFun (add_left_cancel h) k
    rw [val, val] at this
    by_cases h1 : k ∈ U <;> by_cases h2 : k ∈ U' <;> simp_all
  rw [finsetSumDef_81, powerset_univ]
  exact ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj, by simp⟩).sum_comp f

lemma eq_of_finset_lem_70 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, aux_sym_9419 (a · i)) → (∀ i, aux_sym_9419 (o · i)) → AuxNs5964 (#S * (7 * w + 1) + w) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ g, aux_sym_8261 (o (x g)) = finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine aux_lem_11290 (aux_lem_30929 (card_eq_lem_35 ho ha)) (by simp) fun x => aux_eq_lem_4920 ?_
    simp only [aux_eq_lem_6498, aux_injective_lem_145.eq_iff]
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have add := aux_eq_lem_3576 w (ι := zmodDef T × (ι ⊕ Fin w)) (a := fun x k => x (0, .inr k))
      (b := fun x k => x (Pi.single i 1, .inr k)) (c := fun x => o fun j => x (0, .inl j))
      (fun _ => aux_sym_9419.aux_sym_353 _) (fun _ => aux_sym_9419.aux_sym_353 _) (fun k => (ho k).aux_sym_9758 fun j => ((0 : zmodDef T), Sum.inl j)) (aux_sym_9419.const 0)
    refine aux_lem_11290 (card_lem_167 (aux_lem_33436 (ih (a := fun x => a fun j => x (.inl j)) (o := fun x k => x (.inr k))
      (fun k => (ha k).aux_sym_9758 Sum.inl) fun _ => aux_sym_9419.aux_sym_353 _) (aux_lem_13951 add))
      (fun x g => aux_sym_7789 w (finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g)) fun x b => ?_) ?_ fun _ => rfl
    · simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero, eq_of_finset_lem_169 _ hi]
      refine ⟨fun h => ⟨funext fun g => aux_sym_4108 (h.1 g), fun g => by rw [h.2, h.1, h.1]⟩, fun h => ?_⟩
      have hb : ∀ g, aux_sym_8261 (b g) = finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g := fun g => by
        have := aux_lt_lem_699 (o (x g))
        rw [h.1]; exact aux_sym_845 (by rw [h.2] at this; omega)
      exact ⟨hb, fun g => by rw [h.2, ← hb, ← hb]⟩
    · rw [card_insert_of_notMem hi, Fintype.card_fin]; linarith

lemma sum_eq_lem_101 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    AuxNs5964 (T * (7 * w + 1) + w) fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, aux_sym_8261 (o (x g)) = ∑ g', aux_sym_8261 (a (x g'))) :=
  aux_lem_11290 (eq_of_finset_lem_70 univ ha ho) (by simp) fun x => by simp only [sum_eq_lem_767]

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_le_lem_133 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter (· ≤ j)) (g := vr) (by simp),
    sum_subtype (p := (· ≤ j)) _ (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) _).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma card_sum_eq_lem_12 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) : aux_sym_5976 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      aux_sym_294 (∀ k, aux_sym_8261 (o x k) = ∑ c : {c // vr c = k}, aux_sym_8261 (y x c)) := by
  refine (aux_sym_5976.aux_sym_5300 fun k => card_sum_eq_lem_19 (J := {c // vr c = k}) (fun c => hy c.1) (ho k)).mono (le_of_eq ?_)
    fun x => prod_eq_lem_128 _
  have : ∑ k, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma]; exact Fintype.card_congr (Equiv.sigmaFiberEquiv vr)
  simp only [add_assoc, ← mul_sum, sum_add_distrib, ← sum_mul, this]
  simp [mul_add]

lemma card_sum_le_lem_54 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) :
    aux_sym_5976 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      aux_sym_294 (∀ j, aux_sym_8261 (o x j) = ∑ c with vr c ≤ j, aux_sym_8261 (y x c)) := by
  have tree := fun j : Fin r => aux_lem_18852 (s' := 1000 * (r * (w + 1) + w + 1))
    (card_sum_eq_lem_19 (ι := ι ⊕ Fin r × Fin w) (J := {k // k ≤ j}) (a := fun x k i => x (.inr (k.1, i)))
      (fun _ _ => aux_sym_9419.aux_sym_353 _) fun i => (ho j i).aux_sym_9758 Sum.inl) (by
        gcongr; exact (Fintype.card_subtype_le _).trans (by simp))
  refine aux_lem_18852 (card_lem_40 (aux_lem_26413 (card_sum_eq_lem_12 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
    (fun c i => (hy c i).aux_sym_9758 Sum.inl) fun _ _ => aux_sym_9419.aux_sym_353 _) (card_lem_107 tree))
    (fun x p => aux_sym_7789 w (∑ c : {c // vr c = p.1}, aux_sym_8261 (y x c)) p.2) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr, ← sum_le_lem_133]
    refine ⟨fun h => ⟨funext fun p => congrFun (aux_sym_4108 (h.1 p.1)) p.2, fun j => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ k, aux_sym_8261 (fun i => b (k, i)) = ∑ c : {c // vr c = k}, aux_sym_8261 (y x c) := fun k => by
      rw [h.1]
      refine aux_sym_845 (k := ∑ c : {c // vr c = k}, aux_sym_8261 (y x c)) (lt_of_le_of_lt ?_ (aux_lt_lem_699 (o x k)))
      rw [h.2]
      exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, aux_sym_8261 (y x c))
        (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
    exact ⟨hb, fun j => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w)]

lemma card_sum_le_lem_41 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) :
    AuxNs5964 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ j g, aux_sym_8261 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, aux_sym_8261 (y (x g') c)) := by
  refine aux_lem_11290 (card_lem_167 (aux_lem_33436
    (aux_lem_30929 (card_sum_le_lem_54 vr (ι := ι ⊕ Fin r × Fin w) (o := fun x k i => x (.inr (k, i)))
      (fun c i => (hy c i).aux_sym_9758 Sum.inl) fun _ _ => aux_sym_9419.aux_sym_353 _))
    (card_lem_131 fun j : Fin r => sum_eq_lem_101 (ι := ι ⊕ Fin r × Fin w) (a := fun x i => x (.inr (j, i)))
      (fun _ => aux_sym_9419.aux_sym_353 _) fun i => (ho j i).aux_sym_9758 Sum.inl))
    (fun x g p => aux_sym_7789 w (∑ c with vr c ≤ p.1, aux_sym_8261 (y (x g) c)) p.2) fun x b => ?_) ?_ fun _ => rfl
  · simp only [Sum.elim_inl, Sum.elim_inr]
    refine ⟨fun h => ⟨funext₂ fun g p => congrFun (aux_sym_4108 (h.1 g p.1)) p.2, fun j g => by simp only [h.2, h.1]⟩,
      fun h => ?_⟩
    have hb : ∀ g j, aux_sym_8261 (fun i => b g (j, i)) = ∑ c with vr c ≤ j, aux_sym_8261 (y (x g) c) := fun g j => by
      rw [h.1]
      refine aux_sym_845 (k := ∑ c with vr c ≤ j, aux_sym_8261 (y (x g) c)) (lt_of_le_of_lt ?_ (aux_lt_lem_699 (o (x g) j)))
      rw [h.2]
      exact single_le_sum (f := fun g' => ∑ c with vr c ≤ j, aux_sym_8261 (y (x g') c)) (fun _ _ => Nat.zero_le _)
        (mem_univ g)
    exact ⟨hb, fun j g => by simp only [h.2, hb]⟩
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (r * w), Nat.zero_le (r * T), Nat.zero_le (r * T * w)]

end
end aux_sym_4249.AuxNs385.AuxNs5826
