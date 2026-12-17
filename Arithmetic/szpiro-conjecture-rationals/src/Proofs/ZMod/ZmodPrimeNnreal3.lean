module

public import Proofs.Finset.NnrealFinsetCard3
public import Proofs.Matrix.MatrixLinIndepLinearMap
public import Proofs.Measure.MeasureFilterDist10

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_4366
open aux_sym_10020 AuxNs355

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem aux_lem_24822 (f : Γ → Δ) (Z : aux_sym_1797 → Γ) : auxDef_10189 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') := fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem aux_lem_29502 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ} (hf : Function.Bijective f) : AuxNs2909 (f ∘ E) :=
  h.comp (aux_lem_18682 (Equiv.ofBijective f hf))
theorem aux_lem_18343 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : AuxNs234 f) (hf' : AuxNs234 f') : AuxNs2909 (aux_sym_352 (f ∘ E) (f' ∘ E')) :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 h
  aux_sym_3104.2 ⟨u.comp hf, u'.comp hf', ind.mono (aux_lem_24822 f E) (aux_lem_24822 f' E')⟩
theorem aux_lem_3356 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') :=
  let ⟨u, u', ind⟩ := aux_sym_3104.1 h
  let ⟨v, aux_sym_6283⟩ := ind.aux_sym_4519 u fun c => Equiv.addRight c
  aux_sym_3104.2 ⟨v, u', aux_sym_6283⟩
theorem aux_exists_lem_448 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : ∃ B : aux_sym_788, B.Is E :=
  let ⟨_, _, ind⟩ := aux_lem_9289 Unit h.1
  (h.aux_lem_17258 ind.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def aux_sym_7883 (s : Finset ℕ) {q : ℕ} (E : aux_sym_1797 → ZMod q) : aux_sym_1797 → s → ZMod p := fun ω i => aux_sym_1611 p i (E ω)

theorem aux_sym_8638 {x y : ZMod (p ^ j)} (h : ∀ i < j, aux_sym_1611 p i x = aux_sym_1611 p i y) : x = y :=
  (zmod_bijective_lem_5 j).1 (funext fun i => h i i.2)
theorem aux_sym_10264 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    aux_sym_27 p i x = aux_sym_27 p i y ↔ ∀ l < i, aux_sym_1611 p l x = aux_sym_1611 p l y :=
  ⟨fun e l hl => by rw [← eq_of_zmod_lem_174 hl hi, e, eq_of_zmod_lem_174 hl hi],
    fun e => aux_sym_8638 fun l hl => by rw [eq_of_zmod_lem_174 hl hi, eq_of_zmod_lem_174 hl hi, e l hl]⟩
theorem iff_of_zmod_lem_9 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → aux_sym_1611 p l x = aux_sym_1611 p l y := by
  have pos : ∀ n, 0 < p ^ n := fun n => pow_pos (Fact.out : p.Prime).pos n
  have high : ∀ (l : ℕ) (z : ZMod (p ^ j)), aux_sym_1611 p (i + l) z = ((z.val / p ^ i / p ^ l : ℕ) : ZMod p) := fun l z => by
    rw [aux_sym_1611, Nat.div_div_eq_div_mul, pow_add]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  have val : ∀ z : ZMod (p ^ (i + k)), ((z.val / p ^ i : ℕ) : ZMod (p ^ k)).val = z.val / p ^ i := fun z =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow_add p i k ▸ z.val_lt))
  refine ⟨fun e l hl _ => ?_, fun e => ?_⟩
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [high, high, e]
  · rw [← val x, ← val y]
    refine congrArg ZMod.val (aux_sym_8638 fun l hl => ?_)
    rw [aux_sym_1611, aux_sym_1611, val, val, ← high, ← high, e _ (Nat.le_add_right i l) (by omega)]
theorem eq_of_zmod_lem_232 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    aux_sym_27 p j (aux_sym_5456 p n x) = aux_sym_5456 p j (aux_sym_27 p (j + 1) x) := aux_sym_8638 fun i hi => by
  rw [eq_of_zmod_lem_174 hi h, aux_sym_10377, aux_sym_10377, eq_of_zmod_lem_174 (by omega) (by omega)]

variable {E : aux_sym_1797 → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem aux_iff_lem_352 {Γ : Type} {Z : aux_sym_1797 → Γ} : auxDef_10189 (aux_sym_7883 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, aux_sym_1611 p i (E ω) = aux_sym_1611 p i (E ω') :=
  forall₃_congr fun _ _ _ => funext_iff.trans Subtype.forall
omit [Fact p.Prime] in
theorem aux_lem_27010 {Γ : Type} {Z : aux_sym_1797 → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, aux_sym_1611 p i (E ω) = aux_sym_1611 p i (E ω')) → Z ω = Z ω') : auxDef_10189 Z (aux_sym_7883 p s E) :=
  fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem aux_lem_29278 (h : s ⊆ t) : auxDef_10189 (aux_sym_7883 p s E) (aux_sym_7883 p t E) :=
  aux_lem_27010 fun _ _ e => funext fun i => e i (h i.2)
omit [Fact p.Prime] in
theorem aux_lem_26105 {i : ℕ} (h : i ∈ s) : auxDef_10189 (aux_sym_1611 p i ∘ E) (aux_sym_7883 p s E) := aux_lem_27010 fun _ _ e => e i h

theorem aux_sym_8692 (hE : AuxNs2909 E) : AuxNs2909 fun ω (i : Fin j) => (aux_sym_1611 p i ∘ E) ω := aux_lem_29502 hE (zmod_bijective_lem_5 j)
theorem aux_sym_1928 (hE : AuxNs2909 E) {i : ℕ} (hi : i < j) : AuxNs2909 (aux_sym_1611 p i ∘ E) := hE.comp (zmod_lem_154 hi)
theorem finset_lem_33 (hE : AuxNs2909 E) (hs : s ⊆ Finset.range j) :
    AuxNs2909 (aux_sym_352 (aux_sym_7883 p s E) (aux_sym_7883 p (Finset.range j \ s) E)) := by
  refine aux_lem_29502 hE (f := fun x => (fun i : s => aux_sym_1611 p i x, fun i : ↥(Finset.range j \ s) => aux_sym_1611 p i x)) ?_
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => aux_sym_8638 fun i hi => ?_, ?_⟩
  · by_cases h : i ∈ s
    exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]
  · simp only [ZMod.card, Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
    rw [← pow_add, add_comm, Finset.card_sdiff_add_card_eq_card hs, Finset.card_range]
theorem of_finset_lem_42 (hE : AuxNs2909 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j) (hd : Disjoint s t) :
    Indep (aux_sym_7883 p s E) (aux_sym_7883 p t E) :=
  (aux_sym_3104.1 (finset_lem_33 hE hs)).2.2.mono (fun _ _ e => e) (aux_lem_29278 (Finset.subset_sdiff.2 ⟨ht, hd.symm⟩))
theorem aux_lem_14351 (hE : AuxNs2909 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) : Indep (aux_sym_1611 p i ∘ E) (aux_sym_1611 p l ∘ E) :=
  (of_finset_lem_42 hE (s := {i}) (t := {l}) (by simpa) (by simpa) (by simpa)).mono (aux_lem_26105 (by simp))
    (aux_lem_26105 (by simp))

variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem aux_sym_8835 {i : ℕ} (hi : i ≤ j) : aux_sym_9505 W (aux_sym_27 p i ∘ E) = aux_sym_9505 W (aux_sym_7883 p (Finset.range i) E) :=
  aux_eq_lem_12077 (aux_lem_27010 fun _ _ e => (aux_sym_10264 hi).2 (by simpa using e))
    (aux_iff_lem_352.2 fun _ _ e => by simpa using (aux_sym_10264 hi).1 e)
theorem finset_eq_lem_143 {i : ℕ} (hi : i ≤ j) :
    aux_sym_9505 W (fun ω => (E ω).val / p ^ i) = aux_sym_9505 W (aux_sym_7883 p (Finset.range j \ Finset.range i) E) :=
  aux_eq_lem_12077 (aux_lem_27010 fun _ _ e => (iff_of_zmod_lem_9 hi).2 fun l h h' => e l (by simp [h, h']))
    (aux_iff_lem_352.2 fun _ _ e l hl => (iff_of_zmod_lem_9 hi).1 e l (by simpa using (Finset.mem_sdiff.1 hl).2)
      (by simpa using (Finset.mem_sdiff.1 hl).1))
theorem eq_of_finset_lem_211 (hE : AuxNs2909 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    aux_sym_9505 W (aux_sym_7883 p (insert a s) E) = aux_sym_9505 W (aux_sym_1611 p a ∘ E) ⊞₂ aux_sym_9505 W (aux_sym_7883 p s E) := by
  obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
  have ind := (of_finset_lem_42 hE (s := {a}) (by simpa using ha') hs' (by simpa)).mono (aux_lem_26105 (i := a) (by simp))
    fun _ _ e => e
  rw [← (aux_sym_9780 ind).1]
  refine aux_eq_lem_12077 (aux_iff_lem_352.2 fun _ _ e i hi => ?_) (aux_lem_27010 fun _ _ e =>
    Prod.ext (e a (by simp)) (funext fun i => e i (by simp)))
  rcases Finset.mem_insert.1 hi with rfl | hi
  exacts [congrArg Prod.fst e, congrFun (congrArg Prod.snd e) ⟨i, hi⟩]
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1573 : aux_sym_9505 W (aux_sym_7883 p ∅ E) = 0 := by
  rw [← aux_eq_zero_lem_579 (W := W) ()]
  exact aux_eq_lem_12077 (aux_iff_lem_352.2 (by simp)) fun _ _ _ => rfl
theorem mem_of_finset_lem_115 (hE : AuxNs2909 E) {𝒦 : Set W.M.F} (h : AuxNs5943 𝒦) (hd : ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : aux_sym_9505 W (aux_sym_7883 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact aux_eq_zero_lem_1573 (W := W) (E := E) ▸ h.zero
  | insert a s ha ih =>
    obtain ⟨ha', hs'⟩ := Finset.insert_subset_iff.1 hs
    rw [eq_of_finset_lem_211 hE ha hs]
    exact h.box _ (hd a (by simpa using ha')) _ (ih hs')
theorem eq_of_finset_lem_42 (hE : AuxNs2909 E) {𝒦 : Set W.M.F} (h : AuxNs938 𝒦) (hd : ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : aux_sym_9505 W (aux_sym_7883 p s E) = aux_sym_4518 s fun i => aux_sym_9505 W (aux_sym_1611 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => exact aux_eq_zero_lem_1573.trans (aux_sym_8059 _).symm
  | insert a s ha ih =>
    rw [eq_of_finset_lem_211 hE ha hs, ih (Finset.insert_subset_iff.1 hs).2,
      eq_of_finset_lem_289 h ha fun i hi => hd i (by simpa using hs hi)]
theorem finset_eq_lem_169 : aux_sym_9505 W E = aux_sym_9505 W (aux_sym_7883 p (Finset.range j) E) := by
  rw [← aux_sym_8835 le_rfl]
  exact congrArg _ (funext fun ω => (eq_of_zmod_lem_193 _).symm)
theorem finset_exists_lem_4 (hE : AuxNs2909 E) {B : aux_sym_788} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.AuxStruct11 B₁ B₂ ∧ B₁.Is (aux_sym_7883 p s E) ∧ B₂.Is (aux_sym_7883 p (Finset.range j \ s) E) := by
  refine aux_sym_788.aux_lem_18055 ?_ (finset_lem_33 hE hs)
  rw [aux_sym_788.Is, ← hB]
  refine le_antisymm (aux_le_lem_491 fun _ _ e => aux_sym_8638 fun i hi => ?_) (aux_le_lem_491 fun _ _ e =>
    Prod.ext (funext fun i => congrArg (aux_sym_1611 p i) e) (funext fun i => congrArg (aux_sym_1611 p i) e))
  by_cases h : i ∈ s
  exacts [congrFun (congrArg Prod.fst e) ⟨i, h⟩, congrFun (congrArg Prod.snd e) ⟨i, by simp [h, hi]⟩]

variable [W.IsDense]
theorem aux_lt_lem_911 (hE : AuxNs2909 E) : ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦 :=
  let ⟨𝒦, flat, mem, _⟩ := aux_mem_lem_1470 (aux_iff_lem_1763.1 (aux_sym_8692 hE)).2 (x := fun i : Fin j => aux_sym_9505 W (aux_sym_1611 p i ∘ E))
    fun i => ⟨aux_lem_13361 (aux_sym_1928 hE i.2).1, aux_sym_9660 (aux_sym_1928 hE i.2).1⟩
  ⟨𝒦, flat, fun i hi => mem ⟨i, hi⟩⟩
theorem eq_zero_of_finset_lem_38 (hE : AuxNs2909 E) {B : aux_sym_788} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = aux_sym_9505 W (aux_sym_7883 p s E)) (hn' : n' = aux_sym_9505 W (aux_sym_7883 p (Finset.range j \ s) E) ⊞₂ B.aux_sym_191 W) :
    n ⊞₂ n' = 0 ∧ (AuxNs3846 n ∧ auxDef_10762 n) ∧ (AuxNs3846 n' ∧ auxDef_10762 n') ∧ (∀ i < j, ∀ y, aux_sym_34 (aux_sym_1611 p i ∘ E) y → aux_sym_5591 n n' y) ∧
      aux_sym_5591 n n' (B.aux_sym_191 W) ∧ ∀ y, B.aux_sym_10349 W y → aux_sym_5591 n n' y := by
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := finset_exists_lem_4 hE hB hs
  obtain ⟨-, neg, h_step_3836⟩ := split.aux_sym_1207 (W := W)
  rw [← h₁.top] at hn
  rw [← h₂.top, ← h_step_3836] at hn'
  subst hn hn'
  have h_step_6862 : ∀ y : W.M.F, B₁.aux_sym_7508 y → aux_sym_5591 (B₁.top W) (B₁.aux_sym_191 W) y := fun y hy =>
    (B₁.aux_sym_2786.aux_sym_6701 y).1 (aux_sym_788.aux_lem_21342 hy)
  have h_step_51668 : ∀ y : W.M.F, B₁.aux_sym_10349 W y → aux_sym_5591 (B₁.top W) (B₁.aux_sym_191 W) y := fun y hy =>
    (B₁.aux_sym_2786.aux_sym_6701 y).1 (aux_sym_788.aux_lem_1993 hy)
  refine ⟨B₁.aux_sym_2786, ⟨B₁.aux_sym_3123.1, B₁.aux_lem_7423.1.aux_sym_6757⟩, ⟨B₁.aux_sym_3123.2, B₁.aux_lem_7423.2.aux_sym_6757⟩, fun i hi y hy => ?_, ?_,
    fun y hy => h_step_51668 y (split.aux_sym_90 hy)⟩
  · by_cases h : i ∈ s
    · exact h_step_6862 y ((hy.mono (aux_lem_26105 h)).on h₁.ge)
    · exact h_step_51668 y (split.aux_lem_11668 ((hy.mono (aux_lem_26105 (by simp [h, hi]))).on h₂.ge))
  · rw [neg]
    exact aux_sym_5591.box B₁.aux_sym_2786 (h_step_6862 _ B₁.aux_lem_7423.2) (h_step_51668 _ (split.aux_lem_11668 B₂.aux_lem_7423.2))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ] {x y x' y' : (aux_sym_1797 → Γ) → W.M.F}
omit [W.IsDense] in
theorem aux_lem_33379 (h : Le x y) (hx : ∀ E, AuxNs2909 E → x E = x' E) (hy : ∀ E, AuxNs2909 E → y E = y' E) : Le x' y' :=
  fun E E' hE => by
    obtain ⟨u, u', -⟩ := aux_sym_3104.1 hE
    rw [← hx _ (aux_sym_3104.1 (aux_lem_3356 hE)).1, ← hx _ u, ← hy _ u', h E E' hE]
omit [W.IsDense] in
theorem aux_lem_6171 (h : Le x y) {f : Δ → Γ} (hf : AuxNs234 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun E E' hE => by
  have := h _ _ (aux_lem_18343 hE hf hf)
  simpa only [Function.comp_def, add] using this
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem aux_lem_20412 (h : AuxStruct273 x) {f : Δ → Γ} (hf : AuxNs234 f) : AuxStruct273 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.aux_sym_3123 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem aux_lem_31052 (h : Le x y) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) : AuxNs1023 0 x E id (y E) :=
  aux_iff_lem_910.1 (aux_sym_85.1 h) E hE
theorem aux_lem_17272 (hx : AuxStruct273 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  aux_sym_85.2 (aux_iff_lem_910.2 fun _ hE => (aux_lem_31052 h hE).box hx (hy.aux_sym_35 hE) (hy'.aux_sym_35 hE))
theorem aux_sym_4861 (hx : Eqv x) (h : Le x (aux_sym_9505 W)) {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Θ} (hE : AuxNs2909 E) (hi : Indep E Z) (κ : Θ → Γ) :
    aux_sym_9505 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = aux_sym_9505 W Z ⊞₂ x E := by
  have := eq_of_nnreal_lem_301 hx (ϱ := 1) (by simpa only [one_smul] using h) hE hi κ
  rwa [one_smul, aux_sym_7494, aux_sym_7494 (x E)] at this
end Order

end aux_sym_4249.aux_sym_1256.aux_sym_4366
