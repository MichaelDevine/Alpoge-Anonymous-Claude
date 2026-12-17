import Proofs.Galois.GaloisIntermediateFieldNumberField13

namespace aux_sym_9224

abbrev primeDef_38 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → Prop

abbrev AuxStruct18 (A : Type) := A → ∀ (p : ℕ) [Fact p.Prime], (ℕ → PadicAlgCl p) → PadicAlgCl p

theorem aux_sym_170.aux_lem_21362 : ∀ {a b : aux_sym_170}, a.aux_sym_293 = b.aux_sym_293 → a = b := by
  intro a
  induction a with
  | var i => intro b h; cases b <;> simp_all [aux_sym_170.aux_sym_293]
  | nat i => intro b h; cases b <;> simp_all [aux_sym_170.aux_sym_293]
  | add a a' ih ih' =>
    intro b h; cases b <;> simp [aux_sym_170.aux_sym_293] at h
    rw [ih h.1, ih' h.2]
  | mul a a' ih ih' =>
    intro b h; cases b <;> simp [aux_sym_170.aux_sym_293] at h
    rw [ih h.1, ih' h.2]
  | neg a ih =>
    intro b h; cases b <;> simp [aux_sym_170.aux_sym_293] at h
    rw [ih h]
  | inv a ih =>
    intro b h; cases b <;> simp [aux_sym_170.aux_sym_293] at h
    rw [ih h]

theorem aux_sym_7387.aux_lem_21362 : ∀ {a b : aux_sym_7387}, a.aux_sym_293 = b.aux_sym_293 → a = b := by
  intro a
  induction a with
  | eq a a' =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [aux_sym_170.aux_lem_21362 h.1, aux_sym_170.aux_lem_21362 h.2]
  | base a =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [aux_sym_170.aux_lem_21362 h]
  | int a =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [aux_sym_170.aux_lem_21362 h]
  | not a ih =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [ih h]
  | and a a' ih ih' =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [ih h.1, ih' h.2]
  | ex a ih =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [ih h]
  | aux_sym_9758 l a ih =>
    intro b h; cases b <;> simp [aux_sym_7387.aux_sym_293] at h
    rw [h.1, ih h.2]

variable {A B : Type} [Primcodable A] [Primcodable B]

def AuxNs2075 (F : AuxStruct18 A) : Prop :=
  ∃ t : A → aux_sym_170, Computable (fun a => (t a).aux_sym_293) ∧
    ∀ (a : A) (p : ℕ) [Fact p.Prime] (v : ℕ → PadicAlgCl p), F a p v = (t a).eval v

namespace AuxNs2075

variable {F G : AuxStruct18 A}

theorem aux_lem_439 (h : AuxNs2075 F) (e : ∀ a p [Fact p.Prime] v, F a p v = G a p v) : AuxNs2075 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a p _ v => (e a p v).symm.trans (h a p v)⟩

theorem comp (h : AuxNs2075 F) {g : B → A} (hg : Computable g) : AuxNs2075 fun b p _ v => F (g b) p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a p _ v => h _ p v⟩

theorem aux_sym_353 {i : A → ℕ} (hi : Computable i) : AuxNs2075 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), aux_sym_7783.computable_lem_5 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem aux_sym_121 {i : A → ℕ} (hi : Computable i) : AuxNs2075 fun a p _ _ => (i a : PadicAlgCl p) :=
  ⟨fun a => .nat (i a), aux_sym_7783.computable_lem_5 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : AuxNs2075 F) (h' : AuxNs2075 G) : AuxNs2075 fun a p _ v => F a p v + G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5 ht hs),
    fun a p _ v => by simp only [h, h', aux_sym_170.eval]⟩

theorem mul (h : AuxNs2075 F) (h' : AuxNs2075 G) : AuxNs2075 fun a p _ v => F a p v * G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5 ht hs),
    fun a p _ v => by simp only [h, h', aux_sym_170.eval]⟩

theorem aux_sym_191 (h : AuxNs2075 F) : AuxNs2075 fun a p _ v => -F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), aux_sym_7783.computable_lem_5 (Computable.const 4) ht,
    fun a p _ v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_decl_130 (h : AuxNs2075 F) : AuxNs2075 fun a p _ v => (F a p v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), aux_sym_7783.computable_lem_5 (Computable.const 5) ht,
    fun a p _ v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_sym_60 (h : AuxNs2075 F) (h' : AuxNs2075 G) : AuxNs2075 fun a p _ v => F a p v - G a p v :=
  (h.add h'.aux_sym_191).aux_lem_439 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem aux_decl_448 (h : AuxNs2075 F) (h' : AuxNs2075 G) : AuxNs2075 fun a p _ v => F a p v / G a p v :=
  (h.mul h'.aux_decl_130).aux_lem_439 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem aux_sym_256 : AuxNs2075 fun (_ : A) p _ _ => (0 : PadicAlgCl p) :=
  (aux_sym_121 (Computable.const 0)).aux_lem_439 fun _ _ _ _ => Nat.cast_zero

theorem aux_sym_62 : AuxNs2075 fun (_ : A) p _ _ => (1 : PadicAlgCl p) :=
  (aux_sym_121 (Computable.const 1)).aux_lem_439 fun _ _ _ _ => Nat.cast_one

theorem aux_decl_223 (n : ℕ) [n.AtLeastTwo] : AuxNs2075 fun (_ : A) p _ _ => (OfNat.ofNat n : PadicAlgCl p) :=
  aux_sym_121 (Computable.const n)

theorem int {i : A → ℤ} (hi : Computable i) : AuxNs2075 fun a p _ _ => (i a : PadicAlgCl p) :=
  ((aux_sym_121 (aux_sym_7783.aux_decl_85 hi)).aux_sym_60 (aux_sym_121 (aux_sym_7783.aux_decl_85 (aux_sym_7783.computable_lem_314 hi)))).aux_lem_439 fun a p _ _ => by
    have := congrArg (Int.cast : ℤ → PadicAlgCl p) (Int.toNat_sub_toNat_neg (i a))
    rwa [Int.cast_sub, Int.cast_natCast, Int.cast_natCast] at this

theorem aux_lem_591 {q : A → Prop} [DecidablePred q] (hq : ComputablePred q) (h : AuxNs2075 F) (h' : AuxNs2075 G) :
    AuxNs2075 fun a p _ v => if q a then F a p v else G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => if q a then t a else s a, (aux_sym_7783.aux_lem_591 hq ht hs).of_eq fun a => by
    beta_reduce; split_ifs <;> rfl,
    fun a p _ v => by beta_reduce; split_ifs <;> simp only [h, h']⟩

theorem sum_of_computable_list_lem {F : AuxStruct18 (A × B)} (h : AuxNs2075 F) {l : A → List B} (hl : Computable l) :
    AuxNs2075 fun a p _ v => ((l a).map fun b => F (a, b) p v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 0).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem aux_sym_381 {F : AuxStruct18 (A × B)} (h : AuxNs2075 F) {l : A → List B} (hl : Computable l) :
    AuxNs2075 fun a p _ v => ((l a).map fun b => F (a, b) p v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 1).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a p _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : AuxNs2075 F) {n : A → ℕ} (hn : Computable n) : AuxNs2075 fun a p _ v => F a p v ^ n a :=
  (aux_sym_381 (h.comp (Computable.fst (β := ℕ))) (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ _ => by simp

theorem finset_sum_mem_of_computable_lem {F : AuxStruct18 (A × ℕ)} (h : AuxNs2075 F) {n : A → ℕ} (hn : Computable n) :
    AuxNs2075 fun a p _ v => ∑ i ∈ Finset.range (n a), F (a, i) p v :=
  (sum_of_computable_list_lem h (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ _ => rfl

theorem sum_aux_6 {ι : Type} [Fintype ι] {F : ι → AuxStruct18 A} (h : ∀ i, AuxNs2075 (F i)) :
    AuxNs2075 fun a p _ v => ∑ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, AuxNs2075 fun a p _ v => ∑ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact aux_sym_256
  | insert i s hi ih => exact ((h i).add ih).aux_lem_439 fun _ _ _ _ => (Finset.sum_insert hi).symm

theorem prod_lem_30 {ι : Type} [Fintype ι] {F : ι → AuxStruct18 A} (h : ∀ i, AuxNs2075 (F i)) :
    AuxNs2075 fun a p _ v => ∏ i, F i a p v := by
  classical
  suffices ∀ s : Finset ι, AuxNs2075 fun a p _ v => ∏ i ∈ s, F i a p v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact aux_sym_62
  | insert i s hi ih => exact ((h i).mul ih).aux_lem_439 fun _ _ _ _ => (Finset.prod_insert hi).symm

theorem eq (h : AuxNs2075 F) (h' : AuxNs2075 G) : AuxNs344 fun a p _ v => F a p v = G a p v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 0) (aux_sym_7783.computable_lem_5 ht hs),
    fun a p _ v => by simp only [h, h', aux_sym_7387.aux_sym_305]⟩

theorem aux_sym_363 (h : AuxNs2075 F) :
    AuxNs344 fun a p _ v => ∃ x : ℚ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), aux_sym_7783.computable_lem_5 (Computable.const 1) ht,
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

theorem alg_hom_eq_lem_3 (h : AuxNs2075 F) :
    AuxNs344 fun a p _ v => ∃ x : ℤ_[p], algebraMap ℚ_[p] (PadicAlgCl p) x = F a p v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), aux_sym_7783.computable_lem_5 (Computable.const 2) ht,
    fun a p _ v => by simp only [h, aux_sym_7387.aux_sym_305]⟩

end AuxNs2075

end aux_sym_9224
