module

public import Proofs.Finset.NnrealFinsetCard19
public import Proofs.Matrix.MatrixLinIndepLinearMap4
public import Proofs.Measure.MeasureFilterDist28

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.aux_sym_4366
open aux_sym_10020 AuxNs355

section Var
variable {Γ Δ Γ' Δ' : Type}
theorem aux_lem_24822 (f : Γ → Δ) (Z : aux_sym_1797 → Γ) : auxDef_10189 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem aux_sym_10186 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z (aux_sym_352 Z Z') :=
  fun _ _ e => congrArg Prod.fst e
theorem aux_sym_2975 (Z : aux_sym_1797 → Γ) (Z' : aux_sym_1797 → Δ) : auxDef_10189 Z' (aux_sym_352 Z Z') :=
  fun _ _ e => congrArg Prod.snd e
variable [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
theorem aux_lem_29502 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) {f : Γ → Δ} (hf : Function.Bijective f) : AuxNs2909 (f ∘ E) :=
  h.comp (aux_lem_18682 (Equiv.ofBijective f hf))
theorem aux_lem_18343 {E : aux_sym_1797 → Γ} {E' : aux_sym_1797 → Δ} (h : AuxNs2909 (aux_sym_352 E E')) {f : Γ → Γ'} {f' : Δ → Δ'}
    (hf : AuxNs234 f) (hf' : AuxNs234 f') : AuxNs2909 (aux_sym_352 (f ∘ E) (f' ∘ E')) := by
  obtain ⟨u, u', i⟩ := aux_sym_3104.1 h
  exact aux_sym_3104.2 ⟨u.comp hf, u'.comp hf', i.mono (aux_lem_24822 f E) (aux_lem_24822 f' E')⟩
theorem aux_lem_3356 [AddCommGroup Γ] {E E' : aux_sym_1797 → Γ} (h : AuxNs2909 (aux_sym_352 E E')) :
    AuxNs2909 (aux_sym_352 (fun ω => E ω + E' ω) E') := aux_lem_29502 h (f := fun x => (x.1 + x.2, x.2))
    (Function.bijective_iff_has_inverse.2
      ⟨fun x => (x.1 - x.2, x.2), fun x => by simp, fun x => by simp⟩)
theorem aux_exists_lem_448 {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) : ∃ B : aux_sym_788, B.Is E :=
  (AuxNs2909.aux_lem_17258 h (aux_lem_9289 Unit h.1).choose_spec.2.symm).imp fun _ hB => hB.1
end Var

variable {p : ℕ} [Fact p.Prime] {j : ℕ}
variable (p) in
def aux_sym_7883 (s : Finset ℕ) {q : ℕ} (E : aux_sym_1797 → ZMod q) : aux_sym_1797 → s → ZMod p := fun ω i => aux_sym_1611 p i (E ω)
theorem aux_sym_8638 {x y : ZMod (p ^ j)} (h : ∀ i < j, aux_sym_1611 p i x = aux_sym_1611 p i y) : x = y :=
  (zmod_bijective_lem_5 _).1 (funext fun i => h i i.2)
theorem aux_sym_10264 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    aux_sym_27 p i x = aux_sym_27 p i y ↔ ∀ l < i, aux_sym_1611 p l x = aux_sym_1611 p l y := by
  refine ⟨fun e l hl => ?_, fun h => aux_sym_8638 fun l hl => ?_⟩
  · rw [← eq_of_zmod_lem_174 hl hi x, e, eq_of_zmod_lem_174 hl hi y]
  · rw [eq_of_zmod_lem_174 hl hi, eq_of_zmod_lem_174 hl hi]; exact h l hl
theorem iff_of_zmod_lem_9 {i : ℕ} (hi : i ≤ j) {x y : ZMod (p ^ j)} :
    x.val / p ^ i = y.val / p ^ i ↔ ∀ l, i ≤ l → l < j → aux_sym_1611 p l x = aux_sym_1611 p l y := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun h l hl _ => by
    rw [← Nat.add_sub_cancel' hl]
    simp only [aux_sym_1611, pow_add, ← Nat.div_div_eq_div_mul, h], fun h => ?_⟩
  have val : ∀ z : ZMod (p ^ j), ((z.val / p ^ i : ℕ) : ZMod (p ^ (j - i))).val = z.val / p ^ i :=
    fun z => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
      (by rw [← pow_add, Nat.sub_add_cancel hi]; exact z.val_lt))]
  rw [← val x, ← val y]
  refine congrArg ZMod.val (aux_sym_8638 fun m hm => ?_)
  simpa only [aux_sym_1611, val, Nat.div_div_eq_div_mul, ← pow_add] using h (i + m) (by omega) (by omega)
theorem eq_of_zmod_lem_232 {n : ℕ} (h : j ≤ n) (x : ZMod (p ^ (n + 1))) :
    aux_sym_27 p j (aux_sym_5456 p n x) = aux_sym_5456 p j (aux_sym_27 p (j + 1) x) := aux_sym_8638 fun l hl => by
  rw [eq_of_zmod_lem_174 hl h, aux_sym_10377, aux_sym_10377, eq_of_zmod_lem_174 (by omega : l + 1 < j + 1) (by omega)]
variable {E : aux_sym_1797 → ZMod (p ^ j)} {s t : Finset ℕ}
omit [Fact p.Prime] in
theorem aux_iff_lem_352 {Γ : Type} {Z : aux_sym_1797 → Γ} : auxDef_10189 (aux_sym_7883 p s E) Z ↔
    ∀ ω ω', Z ω = Z ω' → ∀ i ∈ s, aux_sym_1611 p i (E ω) = aux_sym_1611 p i (E ω') :=
      ⟨fun h ω ω' e i hi => congrFun (h ω ω' e) ⟨i, hi⟩,
        fun h ω ω' e => funext fun i => h ω ω' e i i.2⟩
omit [Fact p.Prime] in
theorem aux_lem_27010 {Γ : Type} {Z : aux_sym_1797 → Γ}
    (h : ∀ ω ω', (∀ i ∈ s, aux_sym_1611 p i (E ω) = aux_sym_1611 p i (E ω')) → Z ω = Z ω') : auxDef_10189 Z (aux_sym_7883 p s E) :=
      fun ω ω' e => h ω ω' fun i hi => congrFun e ⟨i, hi⟩
omit [Fact p.Prime] in
theorem aux_lem_29278 (h : s ⊆ t) : auxDef_10189 (aux_sym_7883 p s E) (aux_sym_7883 p t E) :=
  aux_iff_lem_352.2 fun _ _ e i hi => congrFun e ⟨i, h hi⟩
omit [Fact p.Prime] in
theorem aux_lem_26105 {i : ℕ} (h : i ∈ s) : auxDef_10189 (aux_sym_1611 p i ∘ E) (aux_sym_7883 p s E) :=
  fun _ _ e => congrFun e ⟨i, h⟩
private theorem eq_of_zmod_finset_lem_6 {x y : ZMod (p ^ j)} (h : ∀ i ∈ s, aux_sym_1611 p i x = aux_sym_1611 p i y)
    (h' : ∀ i ∈ Finset.range j \ s, aux_sym_1611 p i x = aux_sym_1611 p i y) : x = y :=
  aux_sym_8638 fun i hi => if m : i ∈ s then h i m else h' i (by simp [m, hi])
theorem aux_sym_8692 (hE : AuxNs2909 E) : AuxNs2909 fun ω (i : Fin j) => (aux_sym_1611 p i ∘ E) ω :=
  aux_lem_29502 hE (zmod_bijective_lem_5 _)
theorem aux_sym_1928 (hE : AuxNs2909 E) {i : ℕ} (hi : i < j) : AuxNs2909 (aux_sym_1611 p i ∘ E) :=
  hE.comp (zmod_lem_154 hi)
theorem finset_lem_33 (hE : AuxNs2909 E) (hs : s ⊆ Finset.range j) :
    AuxNs2909 (aux_sym_352 (aux_sym_7883 p s E) (aux_sym_7883 p (Finset.range j \ s) E)) := by
  refine aux_lem_29502 hE (f :=
    fun x => (fun i : s => aux_sym_1611 p i x, fun i : ↥(Finset.range j \ s) => aux_sym_1611 p i x))
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun x y e => eq_of_zmod_finset_lem_6 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩, ?_⟩)
  have := Finset.card_le_card hs
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe, ZMod.card,
    Finset.card_sdiff_of_subset hs, Finset.card_range, ← pow_add] at this ⊢
  rw [Nat.add_sub_cancel' this]
theorem of_finset_lem_42 (hE : AuxNs2909 E) (hs : s ⊆ Finset.range j) (ht : t ⊆ Finset.range j)
    (hd : Disjoint s t) :
    Indep (aux_sym_7883 p s E) (aux_sym_7883 p t E) :=
      ((aux_sym_3104.1 (finset_lem_33 hE hs)).2.2).mono (fun _ _ e => e)
    (aux_lem_29278 fun _ hl => Finset.mem_sdiff.2 ⟨ht hl, Finset.disjoint_right.1 hd hl⟩)
theorem aux_lem_14351 (hE : AuxNs2909 E) {i l : ℕ} (hi : i < j) (hl : l < j) (h : i ≠ l) :
    Indep (aux_sym_1611 p i ∘ E) (aux_sym_1611 p l ∘ E) :=
  (of_finset_lem_42 hE (s := {i}) (t := {l}) (by simpa using hi) (by simpa using hl)
    (Finset.disjoint_singleton.2 h)).mono (aux_lem_26105 (Finset.mem_singleton_self i))
    (aux_lem_26105 (Finset.mem_singleton_self l))
variable {K : Type} [Field K] {W : AuxStruct53 K}
theorem aux_sym_8835 {i : ℕ} (hi : i ≤ j) : aux_sym_9505 W (aux_sym_27 p i ∘ E) = aux_sym_9505 W (aux_sym_7883 p (Finset.range i) E) :=
  aux_eq_lem_12077 (aux_lem_27010 fun _ _ e => (aux_sym_10264 hi).2 fun l hl => e l (Finset.mem_range.2 hl))
    (aux_iff_lem_352.2 fun _ _ e l hl => (aux_sym_10264 hi).1 e l (Finset.mem_range.1 hl))
theorem finset_eq_lem_143 {i : ℕ} (hi : i ≤ j) :
    aux_sym_9505 W (fun ω => (E ω).val / p ^ i) = aux_sym_9505 W (aux_sym_7883 p (Finset.range j \ Finset.range i) E) :=
      aux_eq_lem_12077 (aux_lem_27010 fun _ _ e => (iff_of_zmod_lem_9 hi).2 fun l h h' => e l (by simp; omega))
    (aux_iff_lem_352.2 fun _ _ e l hl => by
      simp at hl; exact (iff_of_zmod_lem_9 hi).1 e l (by omega) (by omega))
theorem eq_of_finset_lem_211 (hE : AuxNs2909 E) {a : ℕ} (ha : a ∉ s) (hs : insert a s ⊆ Finset.range j) :
    aux_sym_9505 W (aux_sym_7883 p (insert a s) E) = aux_sym_9505 W (aux_sym_1611 p a ∘ E) ⊞₂ aux_sym_9505 W (aux_sym_7883 p s E) := by
  have ind : Indep (aux_sym_1611 p a ∘ E) (aux_sym_7883 p s E) :=
    (of_finset_lem_42 hE (s := {a}) (Finset.singleton_subset_iff.2 (hs (Finset.mem_insert_self a s)))
      ((Finset.subset_insert a s).trans hs) (Finset.disjoint_singleton_left.2 ha)).mono
      (aux_lem_26105 (Finset.mem_singleton_self a)) (fun _ _ e => e)
  rw [← (aux_sym_9780 ind).1]
  exact aux_eq_lem_12077 (aux_iff_lem_352.2 fun _ _ e => Finset.forall_mem_insert _ _ _ |>.2
    ⟨congrArg Prod.fst e, fun l hl => congrFun (congrArg Prod.snd e) ⟨l, hl⟩⟩) fun _ _ e =>
    Prod.ext (aux_lem_26105 (Finset.mem_insert_self a s) _ _ e)
      (aux_lem_29278 (Finset.subset_insert a s) _ _ e)
omit [Fact p.Prime] in
theorem aux_eq_zero_lem_1573 : aux_sym_9505 W (aux_sym_7883 p ∅ E) = 0 := by
  rw [show aux_sym_7883 p ∅ E = fun _ => aux_sym_7883 p ∅ E 0 from funext fun _ => Subsingleton.elim _ _, aux_eq_zero_lem_579]
theorem mem_of_finset_lem_115 (hE : AuxNs2909 E) {𝒦 : Set W.M.F} (h : AuxNs5943 𝒦)
    (hd : ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : aux_sym_9505 W (aux_sym_7883 p s E) ∈ 𝒦 := by
  induction s using Finset.induction_on with
  | empty => exact aux_eq_zero_lem_1573 (W := W) ▸ h.zero
  | insert a s ha ih =>
    rw [eq_of_finset_lem_211 hE ha hs]
    exact h.box _ (hd a (Finset.mem_range.1 (hs (Finset.mem_insert_self a s))))
      _ (ih ((Finset.subset_insert a s).trans hs))
theorem eq_of_finset_lem_42 (hE : AuxNs2909 E) {𝒦 : Set W.M.F} (h : AuxNs938 𝒦)
    (hd : ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦)
    (hs : s ⊆ Finset.range j) : aux_sym_9505 W (aux_sym_7883 p s E) = aux_sym_4518 s fun i => aux_sym_9505 W (aux_sym_1611 p i ∘ E) := by
  induction s using Finset.induction_on with
  | empty => rw [aux_eq_zero_lem_1573]; simp [aux_sym_4518]
  | insert a s ha ih =>
    have mem : ∀ l ∈ insert a s, aux_sym_9505 W (aux_sym_1611 p l ∘ E) ∈ 𝒦 := fun l hl =>
      hd l (Finset.mem_range.1 (hs hl))
    rw [eq_of_finset_lem_211 hE ha hs, eq_of_finset_lem_289 h ha mem, ih ((Finset.subset_insert a s).trans hs)]
theorem finset_eq_lem_169 : aux_sym_9505 W E = aux_sym_9505 W (aux_sym_7883 p (Finset.range j) E) :=
  aux_eq_lem_12077 (aux_lem_27010 fun _ _ e => aux_sym_8638 fun l hl => e l (Finset.mem_range.2 hl))
    (aux_iff_lem_352.2 fun _ _ e _ _ => congrArg _ e)
theorem finset_exists_lem_4 (hE : AuxNs2909 E) {B : aux_sym_788} (hB : B.Is E) (hs : s ⊆ Finset.range j) :
    ∃ B₁ B₂, B.AuxStruct11 B₁ B₂ ∧ B₁.Is (aux_sym_7883 p s E) ∧ B₂.Is (aux_sym_7883 p (Finset.range j \ s) E) := by
  refine aux_sym_788.aux_lem_18055 ((Setoid.ext fun ω ω' => ?_).trans hB) (finset_lem_33 hE hs)
  exact ⟨fun e => eq_of_zmod_finset_lem_6 (fun i hi => congrFun (congrArg Prod.fst e) ⟨i, hi⟩)
    fun i hi => congrFun (congrArg Prod.snd e) ⟨i, hi⟩,
    fun e => Prod.ext (funext fun i => congrArg (aux_sym_1611 p (i : ℕ)) e)
    (funext fun i => congrArg (aux_sym_1611 p (i : ℕ)) e)⟩
variable [W.IsDense]
theorem aux_lt_lem_911 (hE : AuxNs2909 E) :
    ∃ 𝒦 : Set W.M.F, AuxNs938 𝒦 ∧ ∀ i < j, aux_sym_9505 W (aux_sym_1611 p i ∘ E) ∈ 𝒦 := by
  obtain ⟨𝒦, h_step_11735, hx, -⟩ := aux_mem_lem_1470 (W := W) (aux_iff_lem_1763.1 (aux_sym_8692 hE)).2
    fun _ => ⟨aux_lem_13361 (hE.1.comp _), aux_sym_9660 (hE.1.comp _)⟩
  exact ⟨𝒦, h_step_11735, fun i hi => hx ⟨i, hi⟩⟩
theorem eq_zero_of_finset_lem_38 (hE : AuxNs2909 E) {B : aux_sym_788} (hB : B.Is E) (hs : s ⊆ Finset.range j) {n n' : W.M.F}
    (hn : n = aux_sym_9505 W (aux_sym_7883 p s E)) (hn' : n' = aux_sym_9505 W (aux_sym_7883 p (Finset.range j \ s) E) ⊞₂ B.aux_sym_191 W) :
    n ⊞₂ n' = 0 ∧ (AuxNs3846 n ∧ auxDef_10762 n) ∧ (AuxNs3846 n' ∧ auxDef_10762 n') ∧
      (∀ i < j, ∀ y, aux_sym_34 (aux_sym_1611 p i ∘ E) y → aux_sym_5591 n n' y) ∧
      aux_sym_5591 n n' (B.aux_sym_191 W) ∧ ∀ y, B.aux_sym_10349 W y → aux_sym_5591 n n' y := by
  obtain ⟨B₁, B₂, sp, h₁, h₂⟩ := finset_exists_lem_4 hE hB hs
  obtain ⟨-, h_step_28684, h_step_3836⟩ := sp.aux_sym_1207 (W := W)
  subst hn hn'
  rw [← h₁.top, ← h₂.top, ← h_step_3836]
  have par : ∀ y, B₁.aux_sym_7508 y ∨ B₁.aux_sym_10349 W y → aux_sym_5591 (B₁.top W) (B₁.aux_sym_191 W) y := fun y hy =>
    (B₁.aux_sym_2786.aux_sym_6701 y).1 (hy.elim aux_sym_788.aux_lem_21342 aux_sym_788.aux_lem_1993)
  refine ⟨B₁.aux_sym_2786, ⟨B₁.aux_sym_3123.1, B₁.aux_lem_7423.1.aux_sym_6757⟩, ⟨B₁.aux_sym_3123.2, B₁.aux_lem_7423.2.aux_sym_6757⟩,
    fun i hi y hy => par y ?_, ?_,
    fun y hy => par y (.inr (sp.aux_sym_90 hy))⟩
  · by_cases h : i ∈ s
    · exact .inl ((hy.mono (aux_lem_26105 h)).on h₁.ge)
    · exact .inr (sp.aux_lem_11668 ((hy.mono (aux_lem_26105 (by simp [h, hi]))).on h₂.ge))
  · rw [h_step_28684]
    exact aux_sym_5591.box B₁.aux_sym_2786 (par _ (.inl B₁.aux_lem_7423.2)) (par _ (.inr (sp.aux_lem_11668 B₂.aux_lem_7423.2)))

section Order
variable {Γ Δ Θ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] [AddCommGroup Δ]
  {x y x' y' : (aux_sym_1797 → Γ) → W.M.F}
omit [W.IsDense] in
theorem aux_lem_33379 (h : Le x y) (hx : ∀ E, AuxNs2909 E → x E = x' E) (hy : ∀ E, AuxNs2909 E → y E = y' E) :
    Le x' y' :=
  fun E E' hu => by
  rw [← hx _ (aux_sym_1069.aux_sym_9113 (aux_lem_3356 hu)), ← hy _ (aux_sym_1069.aux_sym_10511 hu),
    ← hx _ (aux_sym_1069.aux_sym_9113 hu)]
  exact h E E' hu
omit [W.IsDense] in
theorem aux_lem_6171 (h : Le x y) {f : Δ → Γ} (hf : AuxNs234 f) (add : ∀ a b, f (a + b) = f a + f b) :
    Le (fun E => x (f ∘ E)) fun E => y (f ∘ E) := fun _ _ hu => by
  simpa only [Function.comp_def, add] using h _ _ (aux_lem_18343 hu hf hf)
omit [W.IsDense] [AddCommGroup Γ] [AddCommGroup Δ] in
theorem aux_lem_20412 (h : AuxStruct273 x) {f : Δ → Γ} (hf : AuxNs234 f) : AuxStruct273 fun E => x (f ∘ E) :=
  ⟨h.eqv.comp hf, fun _ hE => h.aux_sym_3123 _ (hE.comp hf)⟩
omit [W.IsDense] in
theorem aux_lem_31052 (h : Le x y) {E : aux_sym_1797 → Γ} (hE : AuxNs2909 E) : AuxNs1023 0 x E id (y E) :=
  fun E' h_step_42058 hi => (dist_eq_zero.2 (h E' E (aux_sym_3104.2 ⟨h_step_42058, hE, hi⟩))).le
theorem aux_lem_17272 (hx : AuxStruct273 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y) : Le x fun E => y E ⊞₂ y' E :=
  aux_sym_85.2 (aux_iff_lem_910.2 fun E' h_step_42058 =>
    (aux_iff_lem_910.1 (aux_sym_85.1 h) E' h_step_42058).box hx (hy.aux_sym_35 h_step_42058) (hy'.aux_sym_35 h_step_42058))
theorem aux_sym_4861 (hx : Eqv x) (h : Le x (aux_sym_9505 W)) {E : aux_sym_1797 → Γ} {Z : aux_sym_1797 → Θ} (hE : AuxNs2909 E)
    (hi : Indep E Z) (κ : Θ → Γ) :
    aux_sym_9505 W Z ⊞₂ x (fun ω => E ω + κ (Z ω)) = aux_sym_9505 W Z ⊞₂ x E := by
  have loc := hi.2.1
  have h_step_28152 : AuxNs1023 0 (aux_sym_9505 W) Z κ (aux_sym_9505 W Z) := fun E' h_step_42058 hi' => by
    have ind : Indep (fun ω => E' ω + κ (Z ω)) Z :=
      (Indep.aux_sym_4519 h_step_42058 hi' fun z => Equiv.addRight (κ z)).2
    refine (dist_eq_zero.2 ?_).le
    rw [← (aux_sym_9780 ind).1, ← (aux_sym_9780 hi').1]
    refine aux_eq_lem_12077 (aux_lem_24822 (fun v => (v.1 + κ v.2, v.2)) (aux_sym_352 E' Z)) fun _ _ e => ?_
    simp only [Prod.mk.injEq] at e ⊢
    simpa [e.2] using e
  have := dist_le_zero.1 (aux_sym_1065 hx aux_lem_8376 h loc (aux_sym_9660 loc) h_step_28152 E hE hi)
  rw [aux_sym_7494, this, aux_sym_7494]
end Order

end aux_sym_4249.aux_sym_1256.aux_sym_4366
