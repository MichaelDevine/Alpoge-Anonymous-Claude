import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafOptionLe
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafFinset5
import Reductions.Scheme.SchemeSheafFinset7
import Reductions.Scheme.SchemeSheafFinset3
import Reductions.Scheme.SchemeSheafRingHom15
import Reductions.Scheme.SchemeSheafSubmonoidEq
import Reductions.Scheme.SchemeSheafList
import Reductions.Scheme.SchemeSheafIdeal9
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

def auxDef_2469 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) : AuxNs6492.{u} :=
  @AuxNs6492.mk T.base T.instField (s.obj s.length)
    (s.proj s.length ≫ T.aux_sym_535) (s.ideal s.length) T.mult (s.boundary s.length)

@[simp]
theorem aux_eq_lem_8639 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).base = T.base := rfl

@[simp]
theorem aux_eq_lem_5267 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).scheme = s.obj s.length := rfl

@[simp]
theorem aux_eq_lem_15012 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).aux_sym_535 = s.proj s.length ≫ T.aux_sym_535 := rfl

@[simp]
theorem aux_eq_lem_6998 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).ideal = s.ideal s.length := rfl

@[simp]
theorem aux_eq_lem_14777 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).mult = T.mult := rfl

@[simp]
theorem aux_eq_lem_6588 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) :
    (auxDef_2469 T s).boundary = s.boundary s.length := rfl

noncomputable abbrev auxDef_1612 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) (n : ℕ) :
    AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary :=
  AuxNs3839.auxDef_9577 hinv
    (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) n

noncomputable abbrev auxDef_13407 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) : ℕ :=
  schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary

theorem aux_ne_zero_lem_381 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (h : AuxNs3839.sheafComapDef_14 s) :
    sheafFinsetListDef_4 (auxDef_2469 T s).ideal (auxDef_2469 T s).mult
      (auxDef_2469 T s).boundary ≠ 0 := by
  intro h0
  have hc : sheafListDef_13 (s.ideal s.length) T.mult (s.boundary s.length) = ⊤ :=
    eq_of_scheme_sheaf_lem_23 (s.ideal s.length) T.mult (s.boundary s.length) h0
  exact h.1 hc

theorem aux_lem_7326 (h_step_702 : AuxNs4130.{u})
    (T : AuxNs6492.{u}) (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hs : AuxNs982.AuxNs526 (auxDef_2469 T s))
    (h : sheafFinsetListDef_4 (auxDef_2469 T s).ideal (auxDef_2469 T s).mult
      (auxDef_2469 T s).boundary ≠ 0) :
    AuxNs3839.sheafComapDef_14 s :=
  sheaf_comap_ne_lem h_step_702 hs h

private theorem aux_lem_25707 (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary) (n : ℕ) (hn : s.length = n) :
    auxDef_2469 T s =
      @AuxNs6492.mk T.base T.instField (s.obj n) (s.proj n ≫ T.aux_sym_535) (s.ideal n) T.mult
        (s.boundary n) := by
  subst hn
  rfl

private theorem list_comap_of_scheme_lem_5 {k : Type u} [h_step_13350 : Field k] {A B : Scheme.{u}}
    (hAB : A = B) (q : B ⟶ Spec (CommRingCat.of k)) (J : B.IdealSheafData) (m : ℕ)
    (E : List B.IdealSheafData) :
    @AuxNs6492.mk k h_step_13350 A (eqToHom hAB ≫ q) (J.comap (eqToHom hAB)) m
        (List.map (fun D => D.comap (eqToHom hAB)) E) =
      @AuxNs6492.mk k h_step_13350 B q J m E := by
  subst hAB
  refine AuxNs6492.aux_lem_77 _ _ ?_ ?_ ?_ <;> simp

private theorem eq_of_scheme_sheaf_lem_335 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : ¬ AuxNs3839.sheafComapDef_14 s) :
    AuxNs3839.auxDef_3552 hinv s = s := by
  unfold AuxNs3839.auxDef_3552
  rw [dif_neg h]

private theorem aux_lem_23644
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (hs : AuxNs982.AuxNs526 (auxDef_2469 T s)) :
    AuxNs982.AuxNs526
      (auxDef_2469 T (AuxNs3839.auxDef_3552 hinv s)) := by
  by_cases aux_sym_5024 : AuxNs3839.sheafComapDef_14 s
  · have hlen := AuxNs3839.aux_eq_lem_1184 hinv s aux_sym_5024
    have hobj := AuxNs3839.aux_eq_lem_11486 hinv s aux_sym_5024
    have h_step_30888 := AuxNs3839.comap_lem_27 hinv s aux_sym_5024
    have h_step_19076 := AuxNs3839.list_comap_lem_3 hinv s aux_sym_5024
    have h_step_23906 := AuxNs3839.aux_lem_25140 hinv s aux_sym_5024
    have aux_sym_2099 := aux_ne_zero_lem_381 T s aux_sym_5024
    have key : auxDef_2469 T (AuxNs3839.auxDef_3552 hinv s) =
        comapDef_8 (auxDef_2469 T s) := by
      rw [aux_lem_25707 T (AuxNs3839.auxDef_3552 hinv s) (s.length + 1)
          hlen, h_step_23906, h_step_30888, h_step_19076]
      simp only [Category.assoc]
      exact list_comap_of_scheme_lem_5 hobj _ _ _ _
    rw [key]
    exact aux_lem_26722 h_step_702 hs aux_sym_2099
  · rw [eq_of_scheme_sheaf_lem_335 hinv s aux_sym_5024]
    exact hs

theorem aux_lem_12462
    (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) (n : ℕ) :
    AuxNs982.AuxNs526 (auxDef_2469 T (auxDef_1612 hinv T n)) := by
  induction n with
  | zero =>
    have h0 : auxDef_1612 hinv T 0 =
        schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary :=
      AuxNs3839.aux_eq_lem_11915 hinv _
    rw [h0]
    have aux_sym_4786 : auxDef_2469 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) = T := by
      rw [aux_lem_25707 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) 0
        (eq_zero_of_scheme_sheaf_lem_2 T.aux_sym_535 T.ideal T.mult T.boundary)]
      exact AuxNs6492.aux_lem_77 T.scheme T.mult (Category.id_comp T.aux_sym_535)
        (eq_of_scheme_sheaf_lem_127 T.aux_sym_535 T.ideal T.mult T.boundary 0)
        (eq_of_scheme_sheaf_lem_152 T.aux_sym_535 T.ideal T.mult T.boundary 0)
    rw [aux_sym_4786]
    exact hT
  | succ n ih =>
    have aux_sym_5024 : auxDef_1612 hinv T (n + 1) =
        AuxNs3839.auxDef_3552 hinv (auxDef_1612 hinv T n) :=
      AuxNs3839.aux_eq_lem_14858 hinv _ n
    rw [aux_sym_5024]
    exact aux_lem_23644 h_step_702 hinv T
      (auxDef_1612 hinv T n) ih

theorem aux_ne_zero_lem_1084 (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (n : ℕ) (hn : n < auxDef_13407 hinv T) :
    sheafFinsetListDef_4 (auxDef_2469 T (auxDef_1612 hinv T n)).ideal
        (auxDef_2469 T (auxDef_1612 hinv T n)).mult
        (auxDef_2469 T (auxDef_1612 hinv T n)).boundary ≠ 0 := by
  refine aux_ne_zero_lem_381 T (auxDef_1612 hinv T n) ?_
  exact of_scheme_sheaf_lem_165 hinv T.aux_sym_535 T.ideal T.mult T.boundary n hn

private theorem aux_lem_4261 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (s : AuxNs3839 T.aux_sym_535 T.ideal T.mult T.boundary)
    (aux_sym_5024 : AuxNs3839.sheafComapDef_14 s) :
    auxDef_2469 T (AuxNs3839.auxDef_3552 hinv s) =
      comapDef_8 (auxDef_2469 T s) := by
  have hlen := AuxNs3839.aux_eq_lem_1184 hinv s aux_sym_5024
  have hobj := AuxNs3839.aux_eq_lem_11486 hinv s aux_sym_5024
  have h_step_30888 := AuxNs3839.comap_lem_27 hinv s aux_sym_5024
  have h_step_19076 := AuxNs3839.list_comap_lem_3 hinv s aux_sym_5024
  have h_step_23906 := AuxNs3839.aux_lem_25140 hinv s aux_sym_5024
  simp only [auxDef_2469]
  rw [hlen, h_step_30888, h_step_19076, h_step_23906]
  simp only [Category.assoc]
  exact @list_comap_of_scheme_lem_5 T.base T.instField _ _ hobj _ _ _ _

private theorem aux_exists_lem_148 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) :
    ∃ n : ℕ, AuxNs3839.auxDef_8144 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) n := by
  by_contra hcon
  have h_step_32115 : ∀ n : ℕ, AuxNs3839.sheafComapDef_14 (auxDef_1612 hinv T n) := by
    intro n
    by_contra hn
    exact hcon ⟨n, (AuxNs3839.aux_iff_lem_380 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) n).mpr hn⟩
  have hloc : ∀ n : ℕ, AuxNs982.AuxNs526
      (auxDef_2469 T (auxDef_1612 hinv T n)) :=
    fun n => aux_lem_12462 h_step_702 hinv T hT n
  have aux_sym_2099 : ∀ n : ℕ,
      sheafFinsetListDef_4 (auxDef_2469 T (auxDef_1612 hinv T n)).ideal
        (auxDef_2469 T (auxDef_1612 hinv T n)).mult
        (auxDef_2469 T (auxDef_1612 hinv T n)).boundary ≠ 0 :=
    fun n => aux_ne_zero_lem_381 T (auxDef_1612 hinv T n) (h_step_32115 n)
  have hmono : ∀ n : ℕ, auxDef_2469 T (auxDef_1612 hinv T (n + 1)) =
      comapDef_8 (auxDef_2469 T (auxDef_1612 hinv T n)) := by
    intro n
    have aux_sym_6565 : auxDef_1612 hinv T (n + 1) =
        AuxNs3839.auxDef_3552 hinv (auxDef_1612 hinv T n) :=
      AuxNs3839.aux_eq_lem_14858 hinv
        (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) n
    rw [aux_sym_6565]
    exact aux_lem_4261 hinv T (auxDef_1612 hinv T n) (h_step_32115 n)
  have hdim : ∀ n : ℕ,
      schemeDef_59 (auxDef_2469 T (auxDef_1612 hinv T n)).scheme ≤ T.dim := by
    intro n
    induction n with
    | zero =>
      have h0 : auxDef_1612 hinv T 0 = schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary :=
        AuxNs3839.aux_eq_lem_11915 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary)
      have aux_sym_9897 : (auxDef_2469 T (auxDef_1612 hinv T 0)).scheme = T.scheme := by
        rw [aux_eq_lem_5267, h0, eq_of_scheme_sheaf_lem_276]
      exact le_of_eq (congrArg schemeDef_59 aux_sym_9897)
    | succ n ih =>
      rw [hmono n]
      exact le_trans (aux_le_lem_3413 h_step_702 (hloc n) (aux_sym_2099 n)) ih
  have h_step_31253 : ∀ n : ℕ,
      auxDef_1563 T.dim (auxDef_2469 T (auxDef_1612 hinv T (n + 1))) <
        auxDef_1563 T.dim (auxDef_2469 T (auxDef_1612 hinv T n)) := by
    intro n
    have h' : sheafFinsetListDef_4 (comapDef_8 (auxDef_2469 T (auxDef_1612 hinv T n))).ideal
        (comapDef_8 (auxDef_2469 T (auxDef_1612 hinv T n))).mult
        (comapDef_8 (auxDef_2469 T (auxDef_1612 hinv T n))).boundary ≠ 0 := by
      rw [← hmono n]
      exact aux_sym_2099 (n + 1)
    rw [hmono n]
    exact aux_lt_lem_407 h_step_702 (hloc n) (aux_sym_2099 n) (hdim n) h'
  have main : ∀ a : Lex (ℕ × Lex (ℕ × ℕ)), Acc (· < ·) a → ∀ n : ℕ,
      auxDef_1563 T.dim (auxDef_2469 T (auxDef_1612 hinv T n)) = a → False := by
    intro a ha
    induction ha with
    | intro x hx ih =>
      intro n hn
      refine ih (auxDef_1563 T.dim
        (auxDef_2469 T (auxDef_1612 hinv T (n + 1)))) ?_ (n + 1) rfl
      rw [← hn]
      exact h_step_31253 n
  exact main (auxDef_1563 T.dim (auxDef_2469 T (auxDef_1612 hinv T 0)))
    (wellFounded_lt.apply _) 0 rfl

theorem aux_eq_zero_lem_1693 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) :
    sheafFinsetListDef_4 (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).ideal
        (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).mult
        (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).boundary = 0 := by
  by_contra aux_sym_8036
  have h_step_15684 := of_scheme_sheaf_lem_268 hinv T.aux_sym_535 T.ideal T.mult T.boundary
    (aux_exists_lem_148 h_step_702 hinv T hT)
  have hnot := (AuxNs3839.aux_iff_lem_380 hinv
    (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) (auxDef_13407 hinv T)).mp h_step_15684
  exact hnot (aux_lem_7326 h_step_702 T
    (auxDef_1612 hinv T (auxDef_13407 hinv T))
    (aux_lem_12462 h_step_702 hinv T hT
      (auxDef_13407 hinv T)) aux_sym_8036)

theorem aux_lem_15858 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) :
    ¬ AuxNs3839.sheafComapDef_14 (auxDef_1612 hinv T (auxDef_13407 hinv T)) := by
  intro h
  have h0 : sheafFinsetListDef_4 (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).ideal
      (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).mult
      (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))).boundary = 0 :=
    aux_eq_zero_lem_1693 h_step_702 hinv T hT
  exact aux_ne_zero_lem_381 T
    (auxDef_1612 hinv T (auxDef_13407 hinv T)) h h0

theorem aux_lem_10532 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) :
    AuxNs3839.auxDef_8144 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) (auxDef_13407 hinv T) := by
  refine (AuxNs3839.aux_iff_lem_380 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) (auxDef_13407 hinv T)).mpr ?_
  exact aux_lem_15858 h_step_702 hinv T hT

theorem aux_exists_lem_81 (h_step_702 : AuxNs4130.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (hT : AuxNs982.AuxNs526 T) :
    ∃ n : ℕ, AuxNs3839.auxDef_8144 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) n :=
  ⟨auxDef_13407 hinv T, aux_lem_10532 h_step_702 hinv T hT⟩

theorem aux_eq_lem_6025 (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u}) :
    (auxDef_8669 hinv T).length = auxDef_13407 hinv T := by
  rw [aux_lem_6215, AuxNs3839.aux_eq_lem_10399, eq_of_scheme_sheaf_lem_286]

theorem aux_eq_zero_lem_1116 (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      aux_sym_2398 T.ideal T.mult = ∅ → (auxDef_8669 hinv T).length = 0 := by
  intro T hT hcs
  have aux_sym_2099 : sheafFinsetListDef_4 T.ideal T.mult T.boundary = 0 :=
    aux_eq_zero_lem_1784 hT.valid hcs
  have aux_sym_4786 : auxDef_2469 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) = T := by
    rw [aux_lem_25707 T (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) 0
      (eq_zero_of_scheme_sheaf_lem_2 T.aux_sym_535 T.ideal T.mult T.boundary)]
    exact AuxNs6492.aux_lem_77 T.scheme T.mult (Category.id_comp T.aux_sym_535)
      (eq_of_scheme_sheaf_lem_127 T.aux_sym_535 T.ideal T.mult T.boundary 0)
      (eq_of_scheme_sheaf_lem_152 T.aux_sym_535 T.ideal T.mult T.boundary 0)
  have hns : ¬ AuxNs3839.sheafComapDef_14
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) := by
    intro aux_sym_5024
    have h := aux_ne_zero_lem_381 T
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) aux_sym_5024
    rw [aux_sym_4786] at h
    exact h aux_sym_2099
  have aux_sym_6647 : AuxNs3839.auxDef_7289 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) = 0 :=
    AuxNs3839.aux_eq_zero_lem_214 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) hns
  rw [aux_eq_lem_6025]
  exact (of_scheme_sheaf_lem_30 hinv T.aux_sym_535 T.ideal T.mult T.boundary).trans aux_sym_6647

theorem aux_lem_18426 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      AuxNs4161.auxDef_11702 (auxDef_8669 hinv T) := by
  intro T hT
  have h_step_16576 : AuxNs982.AuxNs526
      (auxDef_2469 T (auxDef_1612 hinv T (auxDef_13407 hinv T))) :=
    aux_lem_12462 h_step_702 hinv T hT (auxDef_13407 hinv T)
  have aux_sym_6647 := aux_eq_zero_lem_1693 h_step_702 hinv T hT
  have hcs := aux_eq_lem_1664 h_step_702 h_step_16576 aux_sym_6647
  refine (AuxNs4161.aux_iff_lem_1403 _).mpr ?_
  rw [aux_lem_6215, AuxNs3839.aux_eq_lem_11983]
  exact hcs

private theorem comap_nonempty_of_scheme_sheaf_lem_2 {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (aux_sym_5952 : (J.support : Set ↥B).Nonempty) :
    ((J.comap (eqToHom h)).support : Set ↥A).Nonempty := by
  subst h
  obtain ⟨x, hx⟩ := aux_sym_5952
  exact ⟨x, Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr (by simpa using hx)⟩

theorem aux_lt_lem_229 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (auxDef_8669 hinv T).length,
        (((auxDef_8669 hinv T).center i).support :
          Set ↥((auxDef_8669 hinv T).auxDef_136 i)).Nonempty := by
  intro T hT i hi
  rw [aux_eq_lem_6025] at hi
  have hlen : i < schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := hi
  have hs := aux_lem_12462 h_step_702 hinv T hT i
  have aux_sym_2099 := aux_ne_zero_lem_1084 hinv T i hlen
  have aux_sym_8036 : ((sheafListDef_13 (auxDef_2469 T (auxDef_1612 hinv T i)).ideal
      (auxDef_2469 T (auxDef_1612 hinv T i)).mult
      (auxDef_2469 T (auxDef_1612 hinv T i)).boundary).support :
      Set ↥(auxDef_2469 T (auxDef_1612 hinv T i)).scheme).Nonempty := by
    rw [aux_lem_31092 h_step_702 hs aux_sym_2099]
    exact aux_nonempty_lem_111 h_step_702 hs aux_sym_2099
  have hsupp : ((AuxNs3839.sheafDef_28 (auxDef_1612 hinv T i)).support :
      Set ↥((auxDef_1612 hinv T i).obj (auxDef_1612 hinv T i).length)).Nonempty := aux_sym_8036
  rw [aux_lem_6215, AuxNs3839.aux_eq_lem_8556,
    comap_of_scheme_sheaf_lem_93 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hlen]
  exact comap_nonempty_of_scheme_sheaf_lem_2
    (of_scheme_sheaf_lem_75 hinv T.aux_sym_535 T.ideal T.mult T.boundary i (Nat.le_of_lt hlen))
    (AuxNs3839.sheafDef_28 (auxDef_1612 hinv T i)) hsupp

private theorem i_union_mem_lem_5 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) (T : AuxNs6492.{u})
    (hT : AuxNs982.AuxNs526 T) (i : ℕ) (hi : i < auxDef_13407 hinv T) :
    ((AuxNs3839.sheafDef_28 (auxDef_1612 hinv T i)).support :
        Set ↥((auxDef_1612 hinv T i).obj (auxDef_1612 hinv T i).length)) ⊆
      ⋃ D ∈ (auxDef_1612 hinv T i).boundary (auxDef_1612 hinv T i).length,
        ((D.support : Set ↥((auxDef_1612 hinv T i).obj (auxDef_1612 hinv T i).length))) :=
  i_union_mem_lem_2 h_step_702
    (aux_lem_12462 h_step_702 hinv T hT i)
    (aux_ne_zero_lem_1084 hinv T i hi)

theorem aux_lt_lem_52 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (auxDef_8669 hinv T).length,
        ↑((auxDef_8669 hinv T).center i).support ⊆
          AuxNs4161.iUnionDef_4 (auxDef_8669 hinv T) i := by
  intro T hT i hi
  have aux_sym_11024 : i < auxDef_13407 hinv T := by
    rwa [aux_eq_lem_6025] at hi
  have h_step_53513 := comap_of_scheme_sheaf_lem_93 hinv T.aux_sym_535 T.ideal T.mult T.boundary i aux_sym_11024
  have aux_sym_7917 := list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary i (Nat.le_of_lt aux_sym_11024)
  rw [aux_lem_6215]
  intro x hx
  rw [AuxNs3839.aux_eq_lem_8556, h_step_53513] at hx
  refine (AuxNs4161.aux_iff_lem_1651 _ _ _).mpr ?_
  rw [AuxNs3839.aux_eq_lem_1314, aux_sym_7917]
  obtain ⟨D, hD, hxD⟩ :=
    Set.mem_iUnion₂.mp
      (i_union_mem_lem_5 h_step_702 hinv T hT i aux_sym_11024
        (Scheme.IdealSheafData.comap_of_sheaf_lem_21.mp hx))
  exact ⟨_, List.mem_map.mpr ⟨D, hD, rfl⟩, Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr hxD⟩

private theorem of_scheme_sheaf_lem_54 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (d : AuxNs3839 p I m E) :
    AuxNs3839.sheafDef_28 d =
      sheafListDef_13 (d.ideal d.length) m (d.boundary d.length) := rfl

private theorem list_comap_of_scheme_lem_6 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (m : ℕ) (E : List Y.IdealSheafData) :
    sheafListDef_13 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      (sheafListDef_13 J m E).comap (eqToHom h) := by
  subst h
  simp

theorem aux_lt_lem_812 (h_step_53193 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (auxDef_8669 hinv T).length,
        (auxDef_8669 hinv T).center i =
          sheafListDef_13 ((auxDef_8669 hinv T).ideal i) T.mult
            ((auxDef_8669 hinv T).boundary i) := by
  intro T _ i hi
  rw [aux_eq_lem_6025 hinv T] at hi
  have hi' : i < schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := hi
  have hle : i ≤ schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := le_of_lt hi'
  have hobj := of_scheme_sheaf_lem_75 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle
  rw [aux_lem_6215, AuxNs3839.aux_eq_lem_8556,
    AuxNs3839.aux_eq_lem_8688, AuxNs3839.aux_eq_lem_1314,
    comap_of_scheme_sheaf_lem_93 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hi',
    comap_of_scheme_sheaf_lem_92 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle,
    list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle,
    of_scheme_sheaf_lem_54]
  exact (list_comap_of_scheme_lem_6 hobj _ T.mult _).symm

private theorem list_comap_of_scheme_lem_14 {A B : Scheme.{u}} (h : A = B)
    (J : B.IdealSheafData) (m : ℕ) (E : List B.IdealSheafData) :
    sheafFinsetListDef_4 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E) =
      sheafFinsetListDef_4 J m E := by
  subst h
  simp

theorem aux_ne_zero_lem_144 (h_step_53193 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (auxDef_8669 hinv T).length,
        sheafFinsetListDef_4 ((auxDef_8669 hinv T).ideal i) T.mult
          ((auxDef_8669 hinv T).boundary i) ≠ 0 := by
  intro T _ i hi
  rw [aux_eq_lem_6025] at hi
  have hlt : i < schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := hi
  have hle : i ≤ schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := Nat.le_of_lt hlt
  have aux_sym_2099 : sheafFinsetListDef_4
      ((AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).ideal
        (AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).length) T.mult
      ((AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).boundary
        (AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).length) ≠ 0 :=
    aux_ne_zero_lem_1084 hinv T i hlt
  have h_step_12015 := list_comap_of_scheme_lem_14
      (of_scheme_sheaf_lem_75 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle)
      ((AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).ideal
        (AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).length) T.mult
      ((AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).boundary
        (AuxNs3839.auxDef_9577 hinv
          (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) i).length)
  rw [aux_lem_6215, AuxNs3839.aux_eq_lem_8688,
    AuxNs3839.aux_eq_lem_1314,
    comap_of_scheme_sheaf_lem_92 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle,
    list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary i hle]
  intro h0
  exact aux_sym_2099 (h_step_12015.symm.trans h0)

private theorem list_comap_of_scheme_lem_9 {X Y : Scheme.{u}} (h : X = Y)
    (J : Y.IdealSheafData) (F : List Y.IdealSheafData) (m : ℕ)
    (h_step_16576 : ∀ y ∈ aux_sym_2398 J m, AuxNs982.AuxNs3222 F J y)
    (x : ↥X) (hx : x ∈ aux_sym_2398 (J.comap (eqToHom h)) m) :
    AuxNs982.AuxNs3222 (List.map (fun D => D.comap (eqToHom h)) F)
      (J.comap (eqToHom h)) x := by
  subst h
  have hx' : x ∈ aux_sym_2398 J m := by simpa using hx
  simpa using h_step_16576 x hx'

theorem aux_le_lem_3162 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i ≤ (auxDef_8669 hinv T).length,
        ∀ x ∈ aux_sym_2398 ((auxDef_8669 hinv T).ideal i) T.mult,
          AuxNs982.AuxNs3222 ((auxDef_8669 hinv T).boundary i)
            ((auxDef_8669 hinv T).ideal i) x := by
  intro T hT i hi
  have aux_sym_11024 : i ≤ schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := by
    rwa [aux_eq_lem_6025] at hi
  have aux_sym_8526 := comap_of_scheme_sheaf_lem_92 hinv T.aux_sym_535 T.ideal T.mult T.boundary i aux_sym_11024
  have aux_sym_7917 := list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary i aux_sym_11024
  have h_step_16576 : ∀ y ∈ aux_sym_2398 ((auxDef_1612 hinv T i).ideal
        (auxDef_1612 hinv T i).length) T.mult,
      AuxNs982.AuxNs3222
        ((auxDef_1612 hinv T i).boundary (auxDef_1612 hinv T i).length)
        ((auxDef_1612 hinv T i).ideal (auxDef_1612 hinv T i).length) y :=
    (aux_lem_12462 h_step_702 hinv T hT i).fld_2710
  rw [aux_lem_6215]
  intro x hx
  rw [AuxNs3839.aux_eq_lem_8688, aux_sym_8526] at hx
  rw [AuxNs3839.aux_eq_lem_8688, AuxNs3839.aux_eq_lem_1314, aux_sym_8526, aux_sym_7917]
  refine list_comap_of_scheme_lem_9 _ _ _ T.mult ?_ x hx
  exact h_step_16576

theorem aux_lt_lem_1194 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (auxDef_8669 hinv T).length,
        AuxNs3813 ((auxDef_8669 hinv T).auxDef_136 i)
          (AuxNs4161.schemeDef_142 (auxDef_8669 hinv T) i)
          ((auxDef_8669 hinv T).ideal i) T.mult
          (AuxNs4161.iUnionDef_4 (auxDef_8669 hinv T) i)
          ((auxDef_8669 hinv T).center i) := by
  intro T hT i hi
  exact AuxNs3813.ctorSchemeSheaf_3
    (aux_lt_lem_52 h_step_702 hinv T hT i hi)

private theorem aux_lem_21152 {n n' : ℕ} {a : AuxNs982.AuxNs411 n} {b : AuxNs982.AuxNs411 n'}
    (h : AuxNs982.AuxNs411.AuxStruct24 a b) : AuxNs982.AuxNs411.Le a b := by
  unfold AuxNs982.AuxNs411.Le
  exact Or.inl h

private theorem comap_eq_of_scheme_sheaf_lem_6 {A : Scheme.{u}} (h : A = A)
    (D : A.IdealSheafData) : D.comap (eqToHom h) = D := by
  rw [eqToHom_refl]
  simp

private theorem list_comap_eq_of_scheme_lem_7 {A : Scheme.{u}} (h : A = A)
    (E : List A.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom h)) E = E := by
  induction E with
  | nil => rfl
  | cons _ _ _ => simp

private theorem list_comap_of_scheme_lem_12 {A B A' B' : Scheme.{u}} (h : A = B) (h' : A' = B')
    (m : ℕ) (J : B.IdealSheafData) (E : List B.IdealSheafData)
    (J' : B'.IdealSheafData) (E' : List B'.IdealSheafData)
    (hle : AuxNs982.AuxNs411.Le (AuxNs982.aux_sym_110 J m E) (AuxNs982.aux_sym_110 J' m E')) :
    AuxNs982.AuxNs411.Le
      (AuxNs982.aux_sym_110 (J.comap (eqToHom h)) m (List.map (fun D => D.comap (eqToHom h)) E))
      (AuxNs982.aux_sym_110 (J'.comap (eqToHom h')) m
        (List.map (fun D => D.comap (eqToHom h')) E')) := by
  subst h
  subst h'
  rw [list_comap_eq_of_scheme_lem_7 rfl E, list_comap_eq_of_scheme_lem_7 rfl E',
    comap_eq_of_scheme_sheaf_lem_6 rfl J, comap_eq_of_scheme_sheaf_lem_6 rfl J']
  exact hle

theorem aux_lt_lem_438 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ t : ℕ, t + 1 < (auxDef_8669 hinv T).length →
        (AuxNs982.aux_sym_110 ((auxDef_8669 hinv T).ideal t) T.mult
            ((auxDef_8669 hinv T).boundary t)).Le
          (AuxNs982.aux_sym_110 ((auxDef_8669 hinv T).ideal (t + 1)) T.mult
            ((auxDef_8669 hinv T).boundary (t + 1))) := by
  intro T hT t ht
  rw [aux_eq_lem_6025 hinv T] at ht
  have aux_sym_799 : t + 1 < schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary := ht
  have aux_sym_9449 : t < schemeSheafListDef_33 hinv T.aux_sym_535 T.ideal T.mult T.boundary :=
    Nat.lt_of_succ_lt aux_sym_799
  have aux_sym_5024 : AuxNs3839.sheafComapDef_14 (auxDef_1612 hinv T t) :=
    of_scheme_sheaf_lem_165 hinv T.aux_sym_535 T.ideal T.mult T.boundary t aux_sym_9449
  have h_step_25556 : auxDef_1612 hinv T (t + 1) =
      AuxNs3839.auxDef_3552 hinv (auxDef_1612 hinv T t) :=
    AuxNs3839.aux_eq_lem_14858 hinv
      (schemeSheafListDef_45 T.aux_sym_535 T.ideal T.mult T.boundary) t
  have hTop : auxDef_2469 T (auxDef_1612 hinv T (t + 1)) =
      comapDef_8 (auxDef_2469 T (auxDef_1612 hinv T t)) := by
    rw [h_step_25556]
    exact aux_lem_4261 hinv T (auxDef_1612 hinv T t) aux_sym_5024
  have hloc := aux_lem_12462 h_step_702 hinv T hT t
  have aux_sym_2099 := aux_ne_zero_lem_1084 hinv T t aux_sym_9449
  have h_step_50422 := aux_ne_zero_lem_1084 hinv T (t + 1) aux_sym_799
  have h_step_20294 := aux_eq_zero_lem_677 h_step_702 hloc aux_sym_2099
  rw [← hTop] at h_step_20294
  have hlt : AuxNs982.AuxNs411.AuxStruct24
      (AuxNs982.aux_sym_110 (auxDef_2469 T (auxDef_1612 hinv T t)).ideal T.mult
        (auxDef_2469 T (auxDef_1612 hinv T t)).boundary)
      (AuxNs982.aux_sym_110 (auxDef_2469 T (auxDef_1612 hinv T (t + 1))).ideal T.mult
        (auxDef_2469 T (auxDef_1612 hinv T (t + 1))).boundary) := by
    rcases h_step_20294 with h | h
    · exact absurd h h_step_50422
    · exact h
  have hle := aux_lem_21152 hlt
  rw [aux_lem_6215,
    AuxNs3839.aux_eq_lem_8688, AuxNs3839.aux_eq_lem_8688,
    AuxNs3839.aux_eq_lem_1314, AuxNs3839.aux_eq_lem_1314,
    comap_of_scheme_sheaf_lem_92 hinv T.aux_sym_535 T.ideal T.mult T.boundary t (Nat.le_of_lt aux_sym_9449),
    comap_of_scheme_sheaf_lem_92 hinv T.aux_sym_535 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt aux_sym_799),
    list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary t (Nat.le_of_lt aux_sym_9449),
    list_comap_of_scheme_lem_13 hinv T.aux_sym_535 T.ideal T.mult T.boundary (t + 1) (Nat.le_of_lt aux_sym_799)]
  exact list_comap_of_scheme_lem_12 _ _ T.mult _ _ _ _ hle

structure AuxStruct300 (F : AuxNs588.{u}) : Prop where
  h_step_42459 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (F T).length,
        ↑((F T).center i).support ⊆ AuxNs4161.iUnionDef_4 (F T) i
  cert :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (F T).length,
        AuxNs3813 ((F T).auxDef_136 i) (AuxNs4161.schemeDef_142 (F T) i) ((F T).ideal i) T.mult
          (AuxNs4161.iUnionDef_4 (F T) i) ((F T).center i)
  center_eq :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (F T).length,
        (F T).center i = sheafListDef_13 ((F T).ideal i) T.mult ((F T).boundary i)
  h_step_19186 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (F T).length, sheafFinsetListDef_4 ((F T).ideal i) T.mult ((F T).boundary i) ≠ 0
  aux_le_lem_1333 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ t : ℕ, t + 1 < (F T).length →
        (AuxNs982.aux_sym_110 ((F T).ideal t) T.mult ((F T).boundary t)).Le
          (AuxNs982.aux_sym_110 ((F T).ideal (t + 1)) T.mult ((F T).boundary (t + 1)))
  h_step_48904 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i ≤ (F T).length,
        ∀ x ∈ aux_sym_2398 ((F T).ideal i) T.mult,
          AuxNs982.AuxNs3222 ((F T).boundary i) ((F T).ideal i) x
  center_nonempty :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      ∀ i < (F T).length, (((F T).center i).support : Set ↥((F T).auxDef_136 i)).Nonempty
  aux_sym_1737 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      AuxNs4161.auxDef_11702 (F T)
  fld_2097 :
    ∀ T : AuxNs6492.{u}, AuxNs982.AuxNs526 T →
      aux_sym_2398 T.ideal T.mult = ∅ → (F T).length = 0

theorem aux_lem_19027 (h_step_702 : AuxNs4130.{u})
    (hinv : SchemeSheafListStruct6.{u}) : AuxStruct300 (auxDef_8669 hinv) :=
  { h_step_42459 :=
      aux_lt_lem_52 h_step_702 hinv
    cert := aux_lt_lem_1194 h_step_702 hinv
    center_eq := aux_lt_lem_812 h_step_702 hinv
    h_step_19186 := aux_ne_zero_lem_144 h_step_702 hinv
    aux_le_lem_1333 := aux_lt_lem_438 h_step_702 hinv
    h_step_48904 := aux_le_lem_3162 h_step_702 hinv
    center_nonempty := aux_lt_lem_229 h_step_702 hinv
    aux_sym_1737 := aux_lem_18426 h_step_702 hinv
    fld_2097 := aux_eq_zero_lem_1116 hinv }

end AuxNs6572

end
