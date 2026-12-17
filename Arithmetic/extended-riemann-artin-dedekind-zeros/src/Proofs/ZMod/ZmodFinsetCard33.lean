module
public import Proofs.ZMod.ZmodFinsetCardLe13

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
    (e : ∀ x b, p (fun g => Sum.elim (x g) (b g)) ↔ b = f x ∧ q x) : AuxNs5964 (card B + s) fun x => aux_sym_294 (q x) := by
  exact aux_lem_11290 (sum_lem_71 h) le_rfl fun x => (ZmodFinsetNs5.sum_eq_lem_914 (f x) (e x)).symm

lemma aux_lem_33436 {p q : (zmodDef T → ι → F) → Prop} (h : AuxNs5964 s fun x => aux_sym_294 (p x)) (h' : AuxNs5964 s' fun x => aux_sym_294 (q x)) :
    AuxNs5964 (s + s') fun x => aux_sym_294 (p x ∧ q x) := by
  exact aux_lem_11290 (aux_lem_7235 h h') le_rfl fun x => aux_eq_lem_15625 _ _

lemma card_prod_lem_2 {J : Type} [Fintype J] {Θ : J → (zmodDef T → ι → F) → aux_sym_7418} (h : ∀ j, AuxNs5964 s (Θ j)) :
    AuxNs5964 (card J * s) fun x => ∏ j, Θ j x := by
  have key : ∀ S : Finset J, AuxNs5964 (#S * s) fun x => ∏ j ∈ S, Θ j x := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact aux_lem_11290 (aux_sym_267.loc (aux_lem_2250 (ι := ι) (s := 0))) (by simp) fun x => by simp
    | insert j S hj ih =>
      exact aux_lem_11290 (aux_lem_7235 (h j) ih) (by rw [card_insert_of_notMem hj]; nlinarith)
        fun x => prod_insert hj
  simpa using key univ

lemma card_lem_131 {J : Type} [Fintype J] {p : J → (zmodDef T → ι → F) → Prop} (h : ∀ j, AuxNs5964 s fun x => aux_sym_294 (p j x)) :
    AuxNs5964 (card J * s) fun x => aux_sym_294 (∀ j, p j x) := by
  exact aux_lem_11290 (card_prod_lem_2 h) le_rfl fun x => prod_eq_lem_133 _

lemma aux_lem_30929 {p : (ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) :
    AuxNs5964 s fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, p (x g)) := by
  exact aux_lem_11290 (aux_sym_267.loc h) le_rfl fun x => prod_eq_lem_133 _

lemma aux_lem_13951 {p : (zmodDef T × ι → F) → Prop} (h : aux_sym_5976 s fun x => aux_sym_294 (p x)) :
    AuxNs5964 s fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, p fun q => x (g + q.1) q.2) := by
  exact aux_lem_11290 (aux_lem_20457 h) le_rfl fun x => prod_eq_lem_133 _

def finsetSumDef_81 (f : zmodDef T → ℕ) (S : Finset (Fin T)) (g : zmodDef T) : ℕ :=
  ∑ U ∈ S.powerset, f (g + ∑ i ∈ U, Pi.single i 1)

omit [Val] in
lemma aux_eq_lem_6498 (f : zmodDef T → ℕ) (g : zmodDef T) : finsetSumDef_81 f ∅ g = f g := by
  simp [finsetSumDef_81]

omit [Val] in
lemma eq_of_finset_lem_169 (f : zmodDef T → ℕ) {S : Finset (Fin T)} {i : Fin T} (hi : i ∉ S) (g : zmodDef T) :
    finsetSumDef_81 f (insert i S) g = finsetSumDef_81 f S g + finsetSumDef_81 f S (g + Pi.single i 1) := by
  unfold finsetSumDef_81
  rw [sum_powerset_insert hi]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  have : i ∉ U := fun h => hi (mem_powerset.1 hU h)
  rw [sum_insert this, add_assoc]

omit [Val] in
lemma sum_eq_lem_767 (f : zmodDef T → ℕ) (g : zmodDef T) : finsetSumDef_81 f univ g = ∑ g', f g' := by
  unfold finsetSumDef_81
  rw [powerset_univ]
  have hinj : Function.Injective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : zmodDef T) := by
    intro U U' hU
    have h2 := add_left_cancel hU
    ext j
    have := congrFun h2 j
    simp only [Finset.sum_apply, Pi.single_apply, sum_ite_eq', eq_comm (a := j)] at this
    by_cases a : j ∈ U <;> by_cases b : j ∈ U' <;> simp_all
  have hbij : Function.Bijective fun U : Finset (Fin T) => g + ∑ i ∈ U, (Pi.single i 1 : zmodDef T) :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  exact Fintype.sum_bijective _ hbij _ _ fun _ => rfl

lemma eq_of_finset_lem_70 {w : ℕ} (S : Finset (Fin T)) : ∀ {ι : Type} [Nonempty ι] {a o : (ι → F) → Fin w → F},
    (∀ i, aux_sym_9419 (a · i)) → (∀ i, aux_sym_9419 (o · i)) → AuxNs5964 (#S * (7 * w + 1) + w) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ g, aux_sym_8261 (o (x g)) = finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g) := by
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine aux_lem_11290 (aux_lem_30929 (card_eq_lem_35 ho ha)) (by simp) fun x => aux_eq_lem_4920 ?_
    simp only [aux_eq_lem_6498]
    exact forall_congr' fun g => aux_injective_lem_145.eq_iff
  | insert i S hi ih =>
    intro ι _ a o ha ho
    have h1 := ih (ι := ι ⊕ Fin w) (a := fun y => a fun j => y (.inl j)) (o := fun y k => y (.inr k))
      (fun k => (ha k).aux_sym_9758 _) (fun k => aux_sym_9419.aux_sym_353 _)
    have h2 := aux_lem_13951 (T := T) (aux_eq_lem_3576 w (ι := zmodDef T × (ι ⊕ Fin w))
      (a := fun y k => y (0, .inr k)) (b := fun y k => y (Pi.single i 1, .inr k))
      (c := fun y k => o (fun j => y (0, .inl j)) k) (ci := fun _ => 0)
      (fun k => aux_sym_9419.aux_sym_353 _) (fun k => aux_sym_9419.aux_sym_353 _) (fun k => (ho k).aux_sym_9758 _) (aux_sym_9419.const 0))
    refine aux_lem_11290 (card_lem_167 (q := fun x => ∀ g, aux_sym_8261 (o (x g)) = finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) (insert i S) g)
      (aux_lem_33436 h1 h2) (fun x g => aux_sym_7789 w (finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g)) ?_)
      (by rw [card_insert_of_notMem hi, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
    intro x b
    simp only [Sum.elim_inl, Sum.elim_inr, add_zero, ZMod.val_zero]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨funext fun g => aux_sym_4108 (h1 g), fun g => ?_⟩
      rw [h2 g, eq_of_finset_lem_169 _ hi, h1, h1]
    · rintro ⟨rfl, hq⟩
      have hlt : ∀ g, finsetSumDef_81 (fun g => aux_sym_8261 (a (x g))) S g < 2 ^ w := fun g => by
        have h3 := hq g
        rw [eq_of_finset_lem_169 _ hi] at h3
        have := aux_lt_lem_699 (o (x g))
        omega
      refine ⟨fun g => aux_sym_845 (hlt g), fun g => ?_⟩
      rw [aux_sym_845 (hlt _), aux_sym_845 (hlt _), ← eq_of_finset_lem_169 _ hi, hq]

lemma sum_eq_lem_101 [Nonempty ι] {w : ℕ} {a o : (ι → F) → Fin w → F} (ha : ∀ i, aux_sym_9419 (a · i)) (ho : ∀ i, aux_sym_9419 (o · i)) :
    AuxNs5964 (T * (7 * w + 1) + w) fun x : zmodDef T → ι → F => aux_sym_294 (∀ g, aux_sym_8261 (o (x g)) = ∑ g', aux_sym_8261 (a (x g'))) := by
  exact aux_lem_11290 (eq_of_finset_lem_70 univ ha ho) (by simp) fun x => aux_eq_lem_4920 (forall_congr' fun g => by rw [sum_eq_lem_767])

variable {C : Type} [Fintype C] {r v w : ℕ}

omit [Val] in
lemma sum_le_lem_133 (vr : C → Fin r) (n : C → ℕ) (j : Fin r) :
    ∑ k : {k // k ≤ j}, ∑ c : {c // vr c = k.1}, n c = ∑ c with vr c ≤ j, n c := by
  rw [← sum_fiberwise_of_maps_to (s := {c | vr c ≤ j}) (t := {k | k ≤ j}) (g := vr) (by simp)]
  rw [sum_subtype ({k | k ≤ j} : Finset (Fin r)) (p := fun k => k ≤ j) (by simp)]
  refine sum_congr rfl fun k _ => (sum_subtype _ (fun c => ?_) n).symm
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ k.2, h⟩⟩

lemma card_sum_eq_lem_12 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) : aux_sym_5976 (1000 * (card C * (v + 1) + r * (w + 1))) fun x =>
      aux_sym_294 (∀ k, aux_sym_8261 (o x k) = ∑ c : {c // vr c = k}, aux_sym_8261 (y x c)) := by
  have hk : ∀ k : Fin r, aux_sym_5976 (1000 * (card {c // vr c = k} * (v + 1) + w + 1))
      fun x => aux_sym_294 (aux_sym_8261 (o x k) = ∑ c : {c // vr c = k}, aux_sym_8261 (y x c)) := fun k =>
    card_sum_eq_lem_19 (J := {c // vr c = k}) (a := fun x c => y x c.1) (o := fun x => o x k) (fun c i => hy c i)
      (fun i => ho k i)
  have hC : ∑ k : Fin r, card {c // vr c = k} = card C := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv vr)]
  refine aux_sym_5976.mono (aux_sym_5976.aux_sym_5300 hk) ?_ fun x => (prod_eq_lem_133 _).symm
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← sum_mul, hC]
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf; omega

lemma card_sum_le_lem_54 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) :
    aux_sym_5976 (1000 * (card C * (v + 1) + r * (r + 3) * (w + 1))) fun x =>
      aux_sym_294 (∀ j, aux_sym_8261 (o x j) = ∑ c with vr c ≤ j, aux_sym_8261 (y x c)) := by
  have hf := card_sum_eq_lem_12 vr (ι := ι ⊕ (Fin r × Fin w)) (v := v) (w := w)
    (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : Fin r) (i : Fin w) => x (.inr (k, i))) (fun c i => (hy c i).aux_sym_9758 _) (fun k i => aux_sym_9419.aux_sym_353 _)
  have ht : ∀ j : Fin r, aux_sym_5976 (1000 * (r * (w + 1) + w + 1)) fun x : ι ⊕ (Fin r × Fin w) → F =>
      aux_sym_294 (aux_sym_8261 (fun i => o (fun l => x (.inl l)) j i) = ∑ k : {k // k ≤ j}, aux_sym_8261 fun i => x (.inr (k.1, i))) := fun j =>
    aux_lem_18852 (card_sum_eq_lem_19 (ι := ι ⊕ (Fin r × Fin w)) (J := {k // k ≤ j}) (v := w) (w := w)
      (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (k : {k // k ≤ j}) (i : Fin w) => x (.inr (k.1, i)))
      (o := fun (x : ι ⊕ (Fin r × Fin w) → F) i => o (fun l => x (.inl l)) j i) (fun k i => aux_sym_9419.aux_sym_353 _) (fun i => (ho j i).aux_sym_9758 _))
      (by have := Fintype.card_subtype_le (fun k : Fin r => k ≤ j); simp only [Fintype.card_fin] at this; nlinarith)
  refine aux_lem_18852 (card_lem_40 (q := fun x => ∀ j, aux_sym_8261 (o x j) = ∑ c with vr c ≤ j, aux_sym_8261 (y x c)) (aux_lem_26413 hf (card_lem_107 ht))
    (fun x p => aux_sym_7789 w (∑ c : {c // vr c = p.1}, aux_sym_8261 (y x c)) p.2) ?_) (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega)
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun p => congrFun (aux_sym_4108 (h1 p.1)) p.2, fun j => ?_⟩
    rw [h2 j, ← sum_le_lem_133 vr (fun c => aux_sym_8261 (y x c)) j]
    exact sum_congr rfl fun k _ => h1 k.1
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ k, ∑ c : {c // vr c = k}, aux_sym_8261 (y x c) < 2 ^ w := fun k => by
      have h3 : ∑ c : {c // vr c = k}, aux_sym_8261 (y x c) ≤ ∑ c with vr c ≤ k, aux_sym_8261 (y x c) := by
        rw [← sum_le_lem_133 vr (fun c => aux_sym_8261 (y x c)) k]
        exact single_le_sum (f := fun k' : {k' // k' ≤ k} => ∑ c : {c // vr c = k'.1}, aux_sym_8261 (y x c))
          (fun _ _ => Nat.zero_le _) (mem_univ ⟨k, le_rfl⟩)
      have := aux_lt_lem_699 (o x k)
      rw [hq k] at this
      omega
    refine ⟨fun k => aux_sym_845 (hlt k), fun j => ?_⟩
    rw [hq j, ← sum_le_lem_133 vr (fun c => aux_sym_8261 (y x c)) j]
    exact sum_congr rfl fun k _ => (aux_sym_845 (hlt k.1)).symm

lemma card_sum_le_lem_41 [Nonempty ι] (vr : C → Fin r) {y : (ι → F) → C → Fin v → F} {o : (ι → F) → Fin r → Fin w → F}
    (hy : ∀ c i, aux_sym_9419 (y · c i)) (ho : ∀ k i, aux_sym_9419 (o · k i)) :
    AuxNs5964 (1000 * (card C * (v + 1) + r * (T + r + 4) * (w + 1))) fun x : zmodDef T → ι → F =>
      aux_sym_294 (∀ j g, aux_sym_8261 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, aux_sym_8261 (y (x g') c)) := by
  have hl := aux_lem_30929 (T := T) (card_sum_le_lem_54 vr (ι := ι ⊕ (Fin r × Fin w))
    (v := v) (w := w) (y := fun (x : ι ⊕ (Fin r × Fin w) → F) c i => y (fun j => x (.inl j)) c i)
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (j : Fin r) (i : Fin w) => x (.inr (j, i)))
    (fun c i => (hy c i).aux_sym_9758 _) (fun k i => aux_sym_9419.aux_sym_353 _))
  have ht := card_lem_131 (T := T) fun j : Fin r => sum_eq_lem_101 (ι := ι ⊕ (Fin r × Fin w)) (T := T) (w := w)
    (a := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => x (.inr (j, i)))
    (o := fun (x : ι ⊕ (Fin r × Fin w) → F) (i : Fin w) => o (fun k => x (.inl k)) j i) (fun i => aux_sym_9419.aux_sym_353 _)
    (fun i => (ho j i).aux_sym_9758 _)
  refine aux_lem_11290 (card_lem_167 (q := fun x => ∀ j g, aux_sym_8261 (o (x g) j) = ∑ g', ∑ c with vr c ≤ j, aux_sym_8261 (y (x g') c))
    (aux_lem_33436 hl ht) (fun x g p => aux_sym_7789 w (∑ c with vr c ≤ p.1, aux_sym_8261 (y (x g) c)) p.2) ?_)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; ring_nf; omega) fun _ => rfl
  intro x b
  simp only [Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨funext fun g => funext fun p => congrFun (aux_sym_4108 (h1 g p.1)) p.2, fun j g => ?_⟩
    rw [h2 j g]
    exact sum_congr rfl fun g' _ => h1 g' j
  · rintro ⟨rfl, hq⟩
    have hlt : ∀ g j, ∑ c with vr c ≤ j, aux_sym_8261 (y (x g) c) < 2 ^ w := fun g j => by
      have h3 := single_le_sum (f := fun g' => ∑ c with vr c ≤ j, aux_sym_8261 (y (x g') c))
        (fun _ _ => Nat.zero_le _) (mem_univ g)
      have := aux_lt_lem_699 (o (x g) j)
      rw [hq j g] at this
      omega
    refine ⟨fun g j => aux_sym_845 (hlt g j), fun j g => ?_⟩
    rw [hq j g]
    exact sum_congr rfl fun g' _ => (aux_sym_845 (hlt g' j)).symm

end
end aux_sym_4249.AuxNs385.AuxNs5826
