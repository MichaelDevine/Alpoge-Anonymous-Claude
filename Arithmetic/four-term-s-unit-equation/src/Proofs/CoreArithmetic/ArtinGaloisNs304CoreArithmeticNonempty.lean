import Proofs.CombinatoricsGraph.ArtinGaloisNs304CombinatoricsGraph132

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

theorem core_arithmetic_nonempty_of_prime_lem {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : MatrixLinearNs52 l D)
    (_hF : IsDerivNormExistsPred D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (ArtinGaloisNs1844 A base T j) :=
  combinatorics_graph_nonempty_lem A base T hb hT j

section ArtinGaloisNs760
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : MatrixLinearNs52 l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev PolynomialRingsNs348 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def IsMvpolyPolySubmoduleIffPred6 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : PolynomialRingsNs348 P → CoreArithmeticNs212 p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev coreArithmeticDef_2078 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : Type := Σ v : PolynomialRingsNs348 P, (IsMvpolyPolySubmoduleIffPred6 P v).Dir

def core_arithmetic_eq_lem_4136 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) (e : Σ x, (A.S x).Dir) : coreArithmeticDef_2078 P := ⟨Sum.inl e.1, e.2⟩

def IsCoreArithmeticEqPred10 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : coreArithmeticDef_2078 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def IsAbsPropPred34 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : coreArithmeticDef_2078 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.core_arithmetic_eq_lem_4396 ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def IsAbsExistsPred60 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) (e e' : coreArithmeticDef_2078 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = IsCoreArithmeticEqPred10 P j a ∧ e' = IsCoreArithmeticEqPred10 P j b) ∨
  ∃ j x b, A.core_arithmetic_eq_lem_4396 x = (j.1, b) ∧ ((e = core_arithmetic_eq_lem_4136 P x ∧ e' = IsCoreArithmeticEqPred10 P j ((P j).port b)) ∨
    (e = IsCoreArithmeticEqPred10 P j ((P j).port b) ∧ e' = core_arithmetic_eq_lem_4136 P x))

def IsAbsAbsEqPred (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : PolynomialRingsNs348 P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def IsAbsAbsEqPred4 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : ∀ v : PolynomialRingsNs348 P, Bool → (IsMvpolyPolySubmoduleIffPred6 P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).coreArithmeticDef_2112 y.2 b

def matrix_linear_le_lem_92 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) : ∀ v : PolynomialRingsNs348 P, (IsMvpolyPolySubmoduleIffPred6 P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def IsAbsNeZeroPred76 (P : ∀ j : J, ArtinGaloisNs1844 A base T j) (N : ℕ) : PolynomialRingsNs348 P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem core_arithmetic_exists_of_log_surj_lem (P : ∀ j : J, ArtinGaloisNs1844 A base T j) (matrix_eq_zero_lem_168 : J.Finite)
    (h_mem_hyp_3566 : ∀ e : Σ x, (A.S x).Dir, A.ConvexMeasureNs108 ((A.core_arithmetic_eq_lem_4396 e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.core_arithmetic_eq_lem_4396 e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.core_arithmetic_eq_lem_4396 e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.core_arithmetic_eq_lem_4396 e).1 ≠ 0 → TensorRestricts (A.S e.1) e.2)
    (h_supp_mem_hyp_54 : ∀ e : Σ x, (A.S x).Dir, (A.core_arithmetic_eq_lem_4396 e).1 ∉ J →
      A.IsFinrankNatDegLePred base ((A.core_arithmetic_eq_lem_4396 e).1, 0) ((A.S e.1).w e.2))
    (h_submodule_eq_hyp_12 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (h_step_hyp_1004 : ∀ j a, ArtinGaloisNs846 (A.c j) a → (∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0) → j ∈ J)
    (witt_subspace_eq_zero_lem_174 : ∀ g h, D (g / h) ≠ 0 → ∃ i a, ArtinGaloisNs846 (A.c i) a ∧ 0 < IsPolynomialRingsIffPred48 ((A.H i).u a (g / h)) ∧
      (IsPolynomialRingsIffPred48 ((A.H i).u a g) ≠ 0 ∨ IsPolynomialRingsIffPred48 ((A.H i).u a h) ≠ 0)) :
    Nonempty (CoreArithmeticCatNs A base T) := by
  classical
  have := A.finite
  have : Finite J := matrix_eq_zero_lem_168.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', IsAbsExistsPred60 P e e' → IsAbsExistsPred60 P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : PolynomialRingsNs348 P → PolynomialRingsNs348 P → Prop := fun y z => ∃ d d', IsAbsExistsPred60 P ⟨y, d⟩ ⟨z, d'⟩
  have h_step_hyp_6112 : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (h_step_hyp_6112 _ _ hbc)).trans ih
  have h_step_hyp_22144 : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : PolynomialRingsNs348 P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have h_step_hyp_47838 : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.core_arithmetic_eq_lem_4396 x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h_eq_hyp_2876 : ∀ e : Σ x, (A.S x).Dir, A.c (A.core_arithmetic_eq_lem_4396 e).1 = 0 → (A.core_arithmetic_eq_lem_4396 e).2 = true := by
    intro e he
    by_contra coeff_ne_zero_of_val_lem
    exact (A.germ e).1.1 (by simpa using coeff_ne_zero_of_val_lem) he
  have h_step_hyp_17748 : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : PolynomialRingsNs348 P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', h_diff_on_diff_hyp_6⟩
    by_cases hi : (A.core_arithmetic_eq_lem_4396 ⟨y, d⟩).1 ∈ J
    · have h1 := h_step_hyp_47838 ⟨y, d⟩ ⟨_, hi⟩ (A.core_arithmetic_eq_lem_4396 ⟨y, d⟩).2 rfl
      have h2 := h_step_hyp_47838 ⟨y', d'⟩ ⟨_, hi⟩ (A.core_arithmetic_eq_lem_4396 ⟨y', d'⟩).2 (Prod.ext h_diff_on_diff_hyp_6.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((h_step_hyp_22144 _ _ _).trans (Relation.ReflTransGen.single (h_step_hyp_6112 _ _ h2)))
    · have hc : A.c (A.core_arithmetic_eq_lem_4396 ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (h_submodule_eq_hyp_12 _ h)
      have hc' : A.c (A.core_arithmetic_eq_lem_4396 ⟨y', d'⟩).1 = 0 := by rw [← h_diff_on_diff_hyp_6]; exact hc
      have he : A.core_arithmetic_eq_lem_4396 ⟨y, d⟩ = A.core_arithmetic_eq_lem_4396 ⟨y', d'⟩ := Prod.ext h_diff_on_diff_hyp_6 (by rw [h_eq_hyp_2876 _ hc, h_eq_hyp_2876 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : PolynomialRingsNs348 P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact h_step_hyp_17748 x
    · obtain ⟨e, he⟩ := A.combinatorics_graph_eq_lem_462 j.1 true (fun h => by cases h)
      exact (h_step_hyp_17748 e.1).trans ((Relation.ReflTransGen.single (h_step_hyp_47838 e j true he)).trans (h_step_hyp_22144 _ _ _))
  refine ⟨{
    V := PolynomialRingsNs348 P
    finite := inferInstance
    root := Sum.inl A.root
    S := IsMvpolyPolySubmoduleIffPred6 P
    src := IsAbsPropPred34 P
    convex_measure_eq_lem_4730 := ?convex_measure_eq_lem_4730
    Edge := IsAbsExistsPred60 P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := IsAbsAbsEqPred P
    up := matrix_linear_le_lem_92 P
    coreArithmeticDef_2112 := IsAbsAbsEqPred4 P
    height := IsAbsNeZeroPred76 P N
    side := ?side
    IsCardSumLePred6 := ?IsCardSumLePred6
    full := ?full
    marks := ?marks }⟩
  case convex_measure_eq_lem_4730 =>
    rintro ⟨x | y, d⟩
    · exact ⟨(h_mem_hyp_3566 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (h_mem_hyp_3566 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).convex_measure_eq_lem_4730 ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.core_arithmetic_eq_lem_4396 ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨IsCoreArithmeticEqPred10 P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.core_arithmetic_eq_lem_4396 ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.core_arithmetic_eq_lem_4396 ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (h_supp_mem_hyp_54 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', matrix_linear_eq_zero_lem_1192⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨IsCoreArithmeticEqPred10 P j e', Or.inl ⟨j, ⟨y, d⟩, e', matrix_linear_eq_zero_lem_1192, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.combinatorics_graph_eq_lem_462 j.1 b hb
        refine Or.inl ⟨core_arithmetic_eq_lem_4136 P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show IsCoreArithmeticEqPred10 P j ⟨y, d⟩ = IsCoreArithmeticEqPred10 P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : IsAbsPropPred34 P (core_arithmetic_eq_lem_4136 P x) = (j.1, 0) := by
        show ((A.core_arithmetic_eq_lem_4396 x).1, 0) = _
        rw [hx]
      have hs' : IsAbsPropPred34 P (IsCoreArithmeticEqPred10 P j ((P j).port b)) = (j.1, 0) := (P j).prop_fld_382 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : IsAbsPropPred34 P (core_arithmetic_eq_lem_4136 P x) = (j.1, 0) := by
        show ((A.core_arithmetic_eq_lem_4396 x).1, 0) = _
        rw [hx]
      have hs' : IsAbsPropPred34 P (IsCoreArithmeticEqPred10 P j ((P j).port b)) = (j.1, 0) := (P j).prop_fld_382 b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact combinatorics_graph_prop_lem_1062 ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).prop_fld_1640 b hg.1 with ⟨hnc, mvpoly_poly_ideal_exists_lem_42⟩ | ⟨hc, matrix_linear_eq_lem_10524, -, -, -⟩
      · exact Or.inl ⟨hnc, mvpoly_poly_ideal_exists_lem_42, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.core_arithmetic_eq_lem_4396 x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (h_mem_hyp_3566 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, matrix_linear_eq_lem_10524, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).prop_fld_1640 b hg.1 with ⟨hnc, mvpoly_poly_ideal_exists_lem_42⟩ | ⟨-, matrix_linear_eq_lem_10524, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, mvpoly_poly_ideal_exists_lem_42⟩)
      · have hs' : IsAbsPropPred34 P (IsCoreArithmeticEqPred10 P j ((P j).port b)) = (j.1, 0) := (P j).prop_fld_382 b
        refine Or.inr (Or.inr ⟨matrix_linear_eq_lem_10524, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case IsCardSumLePred6 =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).IsCardSumLePred6 y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, matrix_eq_of_mvpoly_poly_lem_14⟩ := witt_subspace_eq_zero_lem_174 g h hD
    have hi : i ∈ J := h_step_hyp_1004 i a ha (matrix_eq_of_mvpoly_poly_lem_14.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := h_step_hyp_1004 i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨IsCoreArithmeticEqPred10 P ⟨i, hi⟩ e, hs, hE⟩

end ArtinGaloisNs760

theorem core_arithmetic_eq_lem_5858 : IsCoreArithmeticEqPred2424 := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, ArtinGaloisNs846 (A.c j) a ∧ ∃ g ∈ base, IsPolynomialRingsIffPred48 ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (ArtinGaloisNs1844 A base T j) := fun j => core_arithmetic_nonempty_of_prime_lem A hF base T hb hT j
  refine core_arithmetic_exists_of_log_surj_lem (J := J) (fun j => Classical.choice (hP j)) (abs_exists_of_prime_lem A base hb)
    (fun e => combinatorics_graph_eq_zero_of_prime_lem_16 A _ _ _ (A.germ e).1) (fun e hc => CombinatoricsGraphNs222 A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => combinatorics_graph_exists_of_prime_lem_6 A hF g h hD)
  intro e he
  have hc : A.c (A.core_arithmetic_eq_lem_4396 e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, ArtinGaloisNs846 (A.c (A.core_arithmetic_eq_lem_4396 e).1) a → ∀ g ∈ base, IsPolynomialRingsIffPred48 ((A.H (A.core_arithmetic_eq_lem_4396 e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.core_arithmetic_eq_lem_4396 e).2 = true := by
    by_contra coeff_ne_zero_of_val_lem
    exact hg.1 (by simpa using coeff_ne_zero_of_val_lem) hc
  rw [hb'] at hg
  exact combinatorics_graph_prop_of_prime_lem_16 A base _ hc hz _ hg

end CombinatoricsGraphNs606

theorem CombinatoricsGraphNs606 : IsCoreArithmeticEqPred2424 := by
  exact CombinatoricsGraphNs606.core_arithmetic_eq_lem_5858

end Arithmetic2.ArtinGaloisNs304
