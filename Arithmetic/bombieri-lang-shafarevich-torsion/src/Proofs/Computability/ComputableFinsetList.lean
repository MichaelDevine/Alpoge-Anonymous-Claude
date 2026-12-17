import Proofs.Galois.GaloisIntermediateFieldNumberField13

namespace aux_sym_9224.AuxNs3350

abbrev auxDef_12331 (A : Type) := A → ∀ (Ω : Type) [Field Ω], (ℕ → Ω) → Ω

abbrev auxDef_10091 (A : Type) := A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (ℕ → Ω) → Prop

variable {A B : Type} [Primcodable A] [Primcodable B]

def AuxNs233 (F : auxDef_12331 A) : Prop :=
  ∃ t : A → aux_sym_170, Computable (fun a => (t a).aux_sym_293) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (v : ℕ → Ω), F a Ω v = (t a).eval v

namespace AuxNs233

variable {F G : auxDef_12331 A}

theorem aux_lem_439 (h : AuxNs233 F) (e : ∀ a Ω [Field Ω] v, F a Ω v = G a Ω v) : AuxNs233 G := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨t, ht, fun a Ω _ v => (e a Ω v).symm.trans (h a Ω v)⟩

theorem comp (h : AuxNs233 F) {g : B → A} (hg : Computable g) : AuxNs233 fun b Ω _ v => F (g b) Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun b => t (g b), ht.comp hg, fun a Ω _ v => h _ Ω v⟩

theorem aux_sym_353 {i : A → ℕ} (hi : Computable i) : AuxNs233 fun a _ _ v => v (i a) :=
  ⟨fun a => .var (i a), aux_sym_7783.computable_lem_5 (Computable.const 0) hi, fun _ _ _ _ => rfl⟩

theorem aux_sym_121 {i : A → ℕ} (hi : Computable i) : AuxNs233 fun a Ω _ _ => (i a : Ω) :=
  ⟨fun a => .nat (i a), aux_sym_7783.computable_lem_5 (Computable.const 1) hi, fun _ _ _ _ => rfl⟩

theorem add (h : AuxNs233 F) (h' : AuxNs233 G) : AuxNs233 fun a Ω _ v => F a Ω v + G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .add (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5 ht hs),
    fun a Ω _ v => by simp only [h, h', aux_sym_170.eval]⟩

theorem mul (h : AuxNs233 F) (h' : AuxNs233 G) : AuxNs233 fun a Ω _ v => F a Ω v * G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .mul (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5 ht hs),
    fun a Ω _ v => by simp only [h, h', aux_sym_170.eval]⟩

theorem aux_sym_191 (h : AuxNs233 F) : AuxNs233 fun a Ω _ v => -F a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .neg (t a), aux_sym_7783.computable_lem_5 (Computable.const 4) ht,
    fun a Ω _ v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_decl_130 (h : AuxNs233 F) : AuxNs233 fun a Ω _ v => (F a Ω v)⁻¹ := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .inv (t a), aux_sym_7783.computable_lem_5 (Computable.const 5) ht,
    fun a Ω _ v => by simp only [h, aux_sym_170.eval]⟩

theorem aux_sym_60 (h : AuxNs233 F) (h' : AuxNs233 G) : AuxNs233 fun a Ω _ v => F a Ω v - G a Ω v :=
  (h.add h'.aux_sym_191).aux_lem_439 fun _ _ _ _ => (sub_eq_add_neg _ _).symm

theorem aux_decl_448 (h : AuxNs233 F) (h' : AuxNs233 G) : AuxNs233 fun a Ω _ v => F a Ω v / G a Ω v :=
  (h.mul h'.aux_decl_130).aux_lem_439 fun _ _ _ _ => (div_eq_mul_inv _ _).symm

theorem aux_sym_256 : AuxNs233 fun (_ : A) Ω _ _ => (0 : Ω) :=
  (aux_sym_121 (Computable.const 0)).aux_lem_439 fun _ _ _ _ => Nat.cast_zero

theorem aux_sym_62 : AuxNs233 fun (_ : A) Ω _ _ => (1 : Ω) :=
  (aux_sym_121 (Computable.const 1)).aux_lem_439 fun _ _ _ _ => Nat.cast_one

theorem sum_of_computable_list_lem {F : auxDef_12331 (A × B)} (h : AuxNs233 F) {l : A → List B} (hl : Computable l) :
    AuxNs233 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).sum := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .add (t (a, b)) s) (.nat 0),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 2 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 0).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 2) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.sum_cons, ih, h]; rfl

theorem aux_sym_381 {F : auxDef_12331 (A × B)} (h : AuxNs233 F) {l : A → List B} (hl : Computable l) :
    AuxNs233 fun a Ω _ v => ((l a).map fun b => F (a, b) Ω v).prod := by
  obtain ⟨t, ht, h⟩ := h
  refine ⟨fun a => (l a).foldr (fun b s => .mul (t (a, b)) s) (.nat 1),
    (aux_sym_7783.foldr hl (h := fun a b s => Nat.pair 3 (Nat.pair (t (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_170.nat 1).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 3) (aux_sym_7783.computable_lem_5
        (ht.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ v => ?_⟩
  · beta_reduce
    induction l a with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction l a with
    | nil => simp [aux_sym_170.eval]
    | cons b l ih => rw [List.map_cons, List.prod_cons, ih, h]; rfl

theorem pow (h : AuxNs233 F) {n : A → ℕ} (hn : Computable n) : AuxNs233 fun a Ω _ v => F a Ω v ^ n a :=
  (aux_sym_381 (h.comp (Computable.fst (β := ℕ))) (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ _ => by simp

theorem finset_sum_mem_of_computable_lem {F : A → auxDef_12331 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : AuxNs233 fun (x : A × ℕ) Ω _ v => F x.1 x.2 Ω v) :
    AuxNs233 fun a Ω _ v => ∑ i ∈ Finset.range (n a), F a i Ω v :=
  (sum_of_computable_list_lem h (aux_sym_7783.aux_lem_230 hn)).aux_lem_439 fun _ _ _ _ => rfl

theorem sum_aux_6 {ι : Type} [Fintype ι] {F : ι → auxDef_12331 A} (h : ∀ i, AuxNs233 (F i)) :
    AuxNs233 fun a Ω _ v => ∑ i, F i a Ω v := by
  classical
  suffices ∀ s : Finset ι, AuxNs233 fun a Ω _ v => ∑ i ∈ s, F i a Ω v from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact aux_sym_256
  | insert i s hi ih => exact ((h i).add ih).aux_lem_439 fun _ _ _ _ => by rw [Finset.sum_insert hi]

end AuxNs233

def AuxNs4987 (R : auxDef_10091 A) : Prop :=
  ∃ φ : A → aux_sym_7387, Computable (fun a => (φ a).aux_sym_293) ∧
    ∀ (a : A) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω), R a Ω P O v ↔ (φ a).AuxNs1608 P O v

namespace AuxNs4987

variable {F G : auxDef_12331 A} {R S : auxDef_10091 A}

theorem aux_lem_20008 (h : AuxNs4987 R) (e : ∀ a Ω [Field Ω] P O v, R a Ω P O v ↔ S a Ω P O v) : AuxNs4987 S := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨φ, hφ, fun a Ω _ P O v => (e ..).symm.trans (h ..)⟩

theorem eq (h : AuxNs233 F) (h' : AuxNs233 G) : AuxNs4987 fun a Ω _ _ _ v => F a Ω v = G a Ω v := by
  obtain ⟨t, ht, h⟩ := h
  obtain ⟨s, hs, h'⟩ := h'
  exact ⟨fun a => .eq (t a) (s a), aux_sym_7783.computable_lem_5 (Computable.const 0) (aux_sym_7783.computable_lem_5 ht hs),
    fun a Ω _ P O v => by simp only [h, h', aux_sym_7387.AuxNs1608]⟩

theorem aux_sym_363 (h : AuxNs233 F) : AuxNs4987 fun a Ω _ P _ v => F a Ω v ∈ P := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .base (t a), aux_sym_7783.computable_lem_5 (Computable.const 1) ht,
    fun a Ω _ P O v => by simp only [h, aux_sym_7387.AuxNs1608]⟩

theorem int (h : AuxNs233 F) : AuxNs4987 fun a Ω _ _ O v => F a Ω v ∈ O := by
  obtain ⟨t, ht, h⟩ := h
  exact ⟨fun a => .int (t a), aux_sym_7783.computable_lem_5 (Computable.const 2) ht,
    fun a Ω _ P O v => by simp only [h, aux_sym_7387.AuxNs1608]⟩

theorem aux_decl_246 (h : AuxNs4987 R) : AuxNs4987 fun a Ω _ P O v => ¬ R a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  exact ⟨fun a => .not (φ a), aux_sym_7783.computable_lem_5 (Computable.const 3) hφ,
    fun a Ω _ P O v => by simp only [h, aux_sym_7387.AuxNs1608]⟩

theorem aux_decl_400 (h : AuxNs4987 R) (h' : AuxNs4987 S) : AuxNs4987 fun a Ω _ P O v => R a Ω P O v ∧ S a Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨ψ, hψ, h'⟩ := h'
  exact ⟨fun a => .and (φ a) (ψ a), aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5 hφ hψ),
    fun a Ω _ P O v => by simp only [h, h', aux_sym_7387.AuxNs1608]⟩

theorem aux_lem_284 (h : AuxNs4987 R) (h' : AuxNs4987 S) : AuxNs4987 fun a Ω _ P O v => R a Ω P O v ∨ S a Ω P O v :=
  (h.aux_decl_246.aux_decl_400 h'.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ _ _ => by tauto

theorem aux_lem_508 (h : AuxNs4987 R) (h' : AuxNs4987 S) : AuxNs4987 fun a Ω _ P O v => R a Ω P O v → S a Ω P O v :=
  (h.aux_decl_400 h'.aux_decl_246).aux_decl_246.aux_lem_20008 fun _ _ _ _ _ _ => by tauto

theorem ex {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → Ω → (ℕ → Ω) → Prop}
    (h : AuxNs4987 fun a Ω _ P O v => R a Ω P O (v 0) fun i => v (i + 1)) :
    AuxNs4987 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  obtain ⟨φ, h1, h2⟩ := h
  exact ⟨fun a => .ex (φ a), aux_sym_7783.computable_lem_5 (aux_sym_7783.const 5) h1,
    fun a Ω _ P O v => exists_congr fun x => h2 a Ω P O fun i => Nat.casesOn i x v⟩

theorem aux_exists_lem_68 {n : ℕ} {R : A → ∀ (Ω : Type) [Field Ω], Set Ω → Set Ω → (Fin n → Ω) → (ℕ → Ω) → Prop}
    (h : AuxNs4987 fun a Ω _ P O v => R a Ω P O (fun i => v i) fun i => v (i + n)) :
    AuxNs4987 fun a Ω _ P O v => ∃ x, R a Ω P O x v := by
  induction n with
  | zero =>
    exact h.aux_lem_20008 fun _ _ _ _ _ _ =>
      ⟨fun k => ⟨_, k⟩, fun ⟨x, k⟩ => by rwa [Subsingleton.elim (fun _ => _) x]⟩
  | succ n ih =>
    refine (ih (R := fun a Ω _ P O y v => ∃ x, R a Ω P O (Fin.cons x y) v)
      (ex (h.aux_lem_20008 fun a Ω _ P O v => ?_))).aux_lem_20008 fun _ _ _ _ _ _ =>
        ⟨fun ⟨_, _, k⟩ => ⟨_, k⟩, fun ⟨x, k⟩ => ⟨Fin.tail x, x 0, by rwa [Fin.cons_self_tail]⟩⟩
    rw [← Fin.cons_self_tail fun i : Fin (n + 1) => v i]
    rfl

theorem lt_of_computable_lem_3 {R : A → auxDef_10091 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : AuxNs4987 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    AuxNs4987 fun a Ω _ P O v => ∀ b < n a, R a b Ω P O v := by
  obtain ⟨φ, hφ, h⟩ := h
  simp only [← List.mem_range]
  refine ⟨fun a => (List.range (n a)).foldr (fun b s => .and (φ (a, b)) s) (.eq (.nat 0) (.nat 0)),
    (aux_sym_7783.foldr (aux_sym_7783.aux_lem_230 hn) (h := fun a b s => Nat.pair 4 (Nat.pair (φ (a, b)).aux_sym_293 s))
      (s := fun _ => (aux_sym_7387.eq (.nat 0) (.nat 0)).aux_sym_293)
      (aux_sym_7783.computable_lem_5 (Computable.const 4) (aux_sym_7783.computable_lem_5
        (hφ.comp (Computable.fst.pair (aux_sym_7783.aux_decl_90 Computable.snd))) (aux_sym_7783.snd Computable.snd)))
      (Computable.const _)).of_eq fun a => ?_, fun a Ω _ P O v => ?_⟩
  · beta_reduce
    induction List.range (n a) with
    | nil => rfl
    | cons b l ih => rw [List.foldr_cons, ih]; rfl
  · beta_reduce
    induction List.range (n a) with
    | nil => simp [aux_sym_7387.AuxNs1608]
    | cons b l ih => rw [List.forall_mem_cons, ih]; exact and_congr_left' (h (a, b) Ω P O v)

theorem lt_of_computable_lem_6 {R : A → auxDef_10091 ℕ} {n : A → ℕ} (hn : Computable n)
    (h : AuxNs4987 fun (x : A × ℕ) Ω _ P O v => R x.1 x.2 Ω P O v) :
    AuxNs4987 fun a Ω _ P O v => ∃ b < n a, R a b Ω P O v :=
  (lt_of_computable_lem_3 (R := fun a b Ω _ P O v => ¬ R a b Ω P O v) hn h.aux_decl_246).aux_decl_246.aux_lem_20008 (by simp)

theorem aux_lem_30518 {I : Type} [Finite I] {R : I → auxDef_10091 A} (h : ∀ i, AuxNs4987 (R i)) :
    AuxNs4987 fun a Ω _ P O v => ∀ i, R i a Ω P O v := by
  classical
  have := Fintype.ofFinite I
  suffices ∀ s : Finset I, AuxNs4987 fun a Ω _ P O v => ∀ i ∈ s, R i a Ω P O v from
    (this Finset.univ).aux_lem_20008 (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact (eq AuxNs233.aux_sym_256 AuxNs233.aux_sym_256).aux_lem_20008 (by simp)
  | insert i s _ ih => exact ((h i).aux_decl_400 ih).aux_lem_20008 (by simp)

end AuxNs4987

macro "w113447" : tactic => `(tactic| repeat' (first
  | ((with_reducible show Computable _); first | with_reducible exact Computable.const _ | fun_prop)
  | ((try dsimp only); with_reducible_and_instances first
    | refine AuxNs233.aux_sym_353 ?_
    | refine AuxNs233.mul ?_ ?_
    | refine AuxNs233.add ?_ ?_
    | refine AuxNs233.pow ?_ ?_
    | refine AuxNs233.aux_decl_448 ?_ ?_
    | refine AuxNs233.aux_sym_191 ?_
    | refine AuxNs233.aux_decl_130 ?_
    | exact AuxNs233.aux_sym_256
    | exact AuxNs233.aux_sym_62
    | refine AuxNs233.aux_sym_121 ?_
    | refine AuxNs233.finset_sum_mem_of_computable_lem ?_ ?_
    | refine AuxNs233.sum_aux_6 fun _ => ?_
    | refine AuxNs4987.aux_decl_400 ?_ ?_
    | refine AuxNs4987.aux_lem_284 ?_ ?_
    | refine AuxNs4987.aux_decl_246 ?_
    | refine AuxNs4987.eq ?_ ?_
    | refine AuxNs4987.aux_sym_363 ?_
    | refine AuxNs4987.int ?_
    | refine AuxNs4987.ex ?_
    | refine AuxNs4987.aux_exists_lem_68 ?_
    | refine AuxNs4987.aux_lem_508 ?_ ?_
    | refine AuxNs4987.lt_of_computable_lem_3 ?_ ?_
    | refine AuxNs4987.lt_of_computable_lem_6 ?_ ?_
    | refine AuxNs4987.aux_lem_30518 fun _ => ?_)))

def AuxNs4558 (a : ℕ × ℕ) (Ω : Type) [Field Ω] (P O : Set Ω) (v : ℕ → Ω) : Prop :=
  (∃ x, x ^ (a.2 + 1) + ∑ i ∈ Finset.range (a.2 + 1), v i * x ^ i = 0) ∧
  (v 0 ∈ P → v 1 ∈ P → v 0 + v 1 ∈ P ∧ v 0 * v 1 ∈ P ∧ -v 0 ∈ P ∧ (v 0)⁻¹ ∈ P ∧
    (v 0 ∈ O ∨ (v 0)⁻¹ ∈ O)) ∧
  (v 0 ∈ O → v 1 ∈ O → v 0 + v 1 ∈ O ∧ v 0 * v 1 ∈ O ∧ -v 0 ∈ O ∧ v 0 ∈ P) ∧
  (1 ∈ O ∧ ((a.2 + 1 : ℕ) : Ω) ≠ 0 ∧ (a.1 : Ω)⁻¹ ∉ O) ∧
  (v 0 ∈ O → ∃ b < a.1, ∃ y ∈ O, v 0 = (b : Ω) + a.1 * y) ∧
  (v 0 ∈ P → ∃ i < a.2 + 1, ∃ y ∈ P, ∃ u ∈ O, (u ≠ 0 ∧ u⁻¹ ∈ O) ∧
    v 0 = u * ((a.1 : Ω) ^ i * y ^ (a.2 + 1))) ∧
  ((∀ i < a.2 + 2, v i ∈ O) → ¬ (v 0 ≠ 0 ∧ (v 0)⁻¹ ∈ O) → (v 1 ≠ 0 ∧ (v 1)⁻¹ ∈ O) →
    ∃ b ∈ P, ¬ (b ≠ 0 ∧ b⁻¹ ∈ O) ∧ ∑ i ∈ Finset.range (a.2 + 2), v i * b ^ i = 0)

theorem aux_lem_4945 : AuxNs4987 AuxNs4558 := by
  unfold AuxNs4558
  aux_sym_1573

end aux_sym_9224.AuxNs3350
