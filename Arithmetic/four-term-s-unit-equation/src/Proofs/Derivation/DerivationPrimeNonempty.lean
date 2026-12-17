import Proofs.Derivation.DerivationPrimeNorm

noncomputable section
namespace aux_sym_5167.AuxNs899
open aux_sym_5167.AuxNs3564 Classical
namespace AuxNs3877

theorem nonempty_of_derivation_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : AuxStruct20 l D)
    (_hF : aux_decl_37 D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (AuxStruct203 A base T j) :=
  aux_nonempty_lem_4 A base T hb hT j

section AuxNs1830
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : AuxStruct20 l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev aux_sym_1358 (P : ∀ j : J, AuxStruct203 A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def aux_sym_10409 (P : ∀ j : J, AuxStruct203 A base T j) : aux_sym_1358 P → aux_sym_348 p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev aux_sym_7771 (P : ∀ j : J, AuxStruct203 A base T j) : Type := Σ v : aux_sym_1358 P, (aux_sym_10409 P v).Dir

def aux_sym_1979 (P : ∀ j : J, AuxStruct203 A base T j) (e : Σ x, (A.S x).Dir) : aux_sym_7771 P := ⟨Sum.inl e.1, e.2⟩

def aux_sym_240 (P : ∀ j : J, AuxStruct203 A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : aux_sym_7771 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def auxDef_6291 (P : ∀ j : J, AuxStruct203 A base T j) : aux_sym_7771 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.aux_sym_2072 ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def auxDef_1649 (P : ∀ j : J, AuxStruct203 A base T j) (e e' : aux_sym_7771 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = aux_sym_240 P j a ∧ e' = aux_sym_240 P j b) ∨
  ∃ j x b, A.aux_sym_2072 x = (j.1, b) ∧ ((e = aux_sym_1979 P x ∧ e' = aux_sym_240 P j ((P j).port b)) ∨
    (e = aux_sym_240 P j ((P j).port b) ∧ e' = aux_sym_1979 P x))

def auxDef_1046 (P : ∀ j : J, AuxStruct203 A base T j) : aux_sym_1358 P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def auxDef_6316 (P : ∀ j : J, AuxStruct203 A base T j) : ∀ v : aux_sym_1358 P, Bool → (aux_sym_10409 P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).aux_sym_7863 y.2 b

def aux_decl_473 (P : ∀ j : J, AuxStruct203 A base T j) : ∀ v : aux_sym_1358 P, (aux_sym_10409 P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def auxDef_13886 (P : ∀ j : J, AuxStruct203 A base T j) (N : ℕ) : aux_sym_1358 P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem aux_sym_229 (P : ∀ j : J, AuxStruct203 A base T j) (aux_sym_5952 : J.Finite)
    (h_step_45986 : ∀ e : Σ x, (A.S x).Dir, A.AuxNs465 ((A.aux_sym_2072 e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.aux_sym_2072 e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.aux_sym_2072 e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.aux_sym_2072 e).1 ≠ 0 → AuxNs451 (A.S e.1) e.2)
    (h_step_31574 : ∀ e : Σ x, (A.S x).Dir, (A.aux_sym_2072 e).1 ∉ J →
      A.auxDef_9895 base ((A.aux_sym_2072 e).1, 0) ((A.S e.1).w e.2))
    (h_step_35436 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (h_step_838 : ∀ j a, AuxStruct101 (A.c j) a → (∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0) → j ∈ J)
    (aux_sym_6647 : ∀ g h, D (g / h) ≠ 0 → ∃ i a, AuxStruct101 (A.c i) a ∧ 0 < aux_sym_9748 ((A.H i).u a (g / h)) ∧
      (aux_sym_9748 ((A.H i).u a g) ≠ 0 ∨ aux_sym_9748 ((A.H i).u a h) ≠ 0)) :
    Nonempty (AuxNs160 A base T) := by
  classical
  have := A.finite
  have : Finite J := aux_sym_5952.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', auxDef_1649 P e e' → auxDef_1649 P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : aux_sym_1358 P → aux_sym_1358 P → Prop := fun y z => ∃ d d', auxDef_1649 P ⟨y, d⟩ ⟨z, d'⟩
  have h_step_5334 : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (h_step_5334 _ _ hbc)).trans ih
  have h_step_19583 : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : aux_sym_1358 P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have h_step_42320 : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.aux_sym_2072 x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h_step_16598 : ∀ e : Σ x, (A.S x).Dir, A.c (A.aux_sym_2072 e).1 = 0 → (A.aux_sym_2072 e).2 = true := by
    intro e he
    by_contra aux_sym_8036
    exact (A.germ e).1.1 (by simpa using aux_sym_8036) he
  have h_step_15652 : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : aux_sym_1358 P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', h_step_12493⟩
    by_cases hi : (A.aux_sym_2072 ⟨y, d⟩).1 ∈ J
    · have h1 := h_step_42320 ⟨y, d⟩ ⟨_, hi⟩ (A.aux_sym_2072 ⟨y, d⟩).2 rfl
      have h2 := h_step_42320 ⟨y', d'⟩ ⟨_, hi⟩ (A.aux_sym_2072 ⟨y', d'⟩).2 (Prod.ext h_step_12493.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((h_step_19583 _ _ _).trans (Relation.ReflTransGen.single (h_step_5334 _ _ h2)))
    · have hc : A.c (A.aux_sym_2072 ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (h_step_35436 _ h)
      have hc' : A.c (A.aux_sym_2072 ⟨y', d'⟩).1 = 0 := by rw [← h_step_12493]; exact hc
      have he : A.aux_sym_2072 ⟨y, d⟩ = A.aux_sym_2072 ⟨y', d'⟩ := Prod.ext h_step_12493 (by rw [h_step_16598 _ hc, h_step_16598 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : aux_sym_1358 P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact h_step_15652 x
    · obtain ⟨e, he⟩ := A.aux_sym_1139 j.1 true (fun h => by cases h)
      exact (h_step_15652 e.1).trans ((Relation.ReflTransGen.single (h_step_42320 e j true he)).trans (h_step_19583 _ _ _))
  refine ⟨{
    V := aux_sym_1358 P
    finite := inferInstance
    root := Sum.inl A.root
    S := aux_sym_10409 P
    src := auxDef_6291 P
    aux_sym_7026 := ?aux_sym_7026
    Edge := auxDef_1649 P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := auxDef_1046 P
    up := aux_decl_473 P
    aux_sym_7863 := auxDef_6316 P
    height := auxDef_13886 P N
    side := ?side
    aux_sym_5571 := ?aux_sym_5571
    full := ?full
    marks := ?marks }⟩
  case aux_sym_7026 =>
    rintro ⟨x | y, d⟩
    · exact ⟨(h_step_45986 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (h_step_45986 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).aux_sym_7026 ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.aux_sym_2072 ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨aux_sym_240 P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.aux_sym_2072 ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.aux_sym_2072 ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (h_step_31574 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', aux_sym_7719⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨aux_sym_240 P j e', Or.inl ⟨j, ⟨y, d⟩, e', aux_sym_7719, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.aux_sym_1139 j.1 b hb
        refine Or.inl ⟨aux_sym_1979 P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show aux_sym_240 P j ⟨y, d⟩ = aux_sym_240 P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : auxDef_6291 P (aux_sym_1979 P x) = (j.1, 0) := by
        show ((A.aux_sym_2072 x).1, 0) = _
        rw [hx]
      have hs' : auxDef_6291 P (aux_sym_240 P j ((P j).port b)) = (j.1, 0) := (P j).fld_510 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : auxDef_6291 P (aux_sym_1979 P x) = (j.1, 0) := by
        show ((A.aux_sym_2072 x).1, 0) = _
        rw [hx]
      have hs' : auxDef_6291 P (aux_sym_240 P j ((P j).port b)) = (j.1, 0) := (P j).fld_510 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact of_valuation_lem_25 ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).aux_sym_7826 b hg.1 with ⟨hnc, aux_sym_10764⟩ | ⟨hc, aux_sym_8282, -, -, -⟩
      · exact Or.inl ⟨hnc, aux_sym_10764, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.aux_sym_2072 x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (h_step_45986 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, aux_sym_8282, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).aux_sym_7826 b hg.1 with ⟨hnc, aux_sym_10764⟩ | ⟨-, aux_sym_8282, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, aux_sym_10764⟩)
      · have hs' : auxDef_6291 P (aux_sym_240 P j ((P j).port b)) = (j.1, 0) := (P j).fld_510 b
        refine Or.inr (Or.inr ⟨aux_sym_8282, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case aux_sym_5571 =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).aux_sym_5571 y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, aux_sym_6598⟩ := aux_sym_6647 g h hD
    have hi : i ∈ J := h_step_838 i a ha (aux_sym_6598.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := h_step_838 i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨aux_sym_240 P ⟨i, hi⟩ e, hs, hE⟩

end AuxNs1830

theorem aux_lem_7588 : auxDef_11376 := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, AuxStruct101 (A.c j) a ∧ ∃ g ∈ base, aux_sym_9748 ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (AuxStruct203 A base T j) := fun j => nonempty_of_derivation_prime_lem A hF base T hb hT j
  refine aux_sym_229 (J := J) (fun j => Classical.choice (hP j)) (ne_zero_of_derivation_prime_lem_5 A base hb)
    (fun e => eq_zero_of_valuation_derivation_lem_26 A _ _ _ (A.germ e).1) (fun e hc => AuxNs1632 A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => ne_zero_of_derivation_prime_lem_3 A hF g h hD)
  intro e he
  have hc : A.c (A.aux_sym_2072 e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, AuxStruct101 (A.c (A.aux_sym_2072 e).1) a → ∀ g ∈ base, aux_sym_9748 ((A.H (A.aux_sym_2072 e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.aux_sym_2072 e).2 = true := by
    by_contra aux_sym_8036
    exact hg.1 (by simpa using aux_sym_8036) hc
  rw [hb'] at hg
  exact of_valuation_derivation_lem_41 A base _ hc hz _ hg

end AuxNs3877

theorem AuxNs3877 : auxDef_11376 := by
  exact AuxNs3877.aux_lem_7588

end aux_sym_5167.AuxNs899
