import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafListEq27
import Reductions.Scheme.SchemeSheafFinset6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def auxDef_12472 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length) :=
  schemeSheafListDef_10 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length)
    (sheafDef_28 s) h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem aux_eq_lem_5620 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).length = 1 :=
  aux_eq_lem_4502 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem aux_eq_lem_14181 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).obj 0 = s.obj s.length :=
  aux_eq_lem_6501 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem aux_eq_lem_5510 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) (i : ℕ) :
    (auxDef_12472 s h).obj (i + 1) = AuxNs4921 (sheafDef_28 s) :=
  aux_eq_lem_14627 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 i

@[simp]
theorem aux_eq_lem_1264 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).center 0 = sheafDef_28 s :=
  aux_eq_lem_2582 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem aux_eq_lem_13182 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).map 0 = AuxNs4921.proj (sheafDef_28 s) :=
  aux_eq_lem_709 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem aux_eq_lem_14257 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).proj 1 = AuxNs4921.proj (sheafDef_28 s) :=
  aux_eq_lem_8204 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem comap_lem_2 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).ideal 1 =
      aux_decl_96 ((s.ideal s.length).comap (AuxNs4921.proj (sheafDef_28 s)))
        ((sheafDef_28 s).comap (AuxNs4921.proj (sheafDef_28 s))) m :=
  comap_lem_47 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

@[simp]
theorem list_lem_9 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).boundary 1 =
      List.map (schemeSheafDef_9 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s))
          (s.boundary s.length) ++
        [schemeSheafComapDef_21 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s)] :=
  aux_lem_16159 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2

theorem aux_eq_lem_711 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).isoZero.hom = eqToHom (aux_eq_lem_14181 s h) := by
  rfl

theorem aux_eq_lem_5780 (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) :
    (auxDef_12472 s h).isoZero.inv = eqToHom (aux_eq_lem_14181 s h).symm :=
  rfl

theorem aux_eq_lem_3911 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    auxDef_3552 hinv s = s.auxDef_279 (auxDef_12472 s h) hinv := by
  unfold auxDef_3552 auxDef_12472
  rw [dif_pos h]

theorem aux_eq_lem_1184 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    (auxDef_3552 hinv s).length = s.length + 1 := by
  rw [aux_eq_lem_3911 hinv s h, aux_lem_27339, aux_eq_lem_5620]

theorem aux_iff_lem_380 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) (n : ℕ) :
    auxDef_8144 hinv s n ↔ ¬ sheafComapDef_14 (auxDef_9577 hinv s n) := by
  constructor
  · intro h aux_sym_5024
    have hl := aux_eq_lem_1184 hinv (auxDef_9577 hinv s n) aux_sym_5024
    have h' : (auxDef_3552 hinv (auxDef_9577 hinv s n)).length
        = (auxDef_9577 hinv s n).length := h
    rw [hl] at h'
    omega
  · intro h
    show (auxDef_3552 hinv (auxDef_9577 hinv s n)).length
        = (auxDef_9577 hinv s n).length
    unfold auxDef_3552
    rw [dif_neg h]

theorem aux_eq_lem_11486 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    (auxDef_3552 hinv s).obj (s.length + 1) = AuxNs4921 (sheafDef_28 s) := by
  have hlt : s.length < s.length + 1 := Nat.lt_succ_self s.length
  rw [aux_eq_lem_3911 hinv s h, aux_lem_5087 s (auxDef_12472 s h) hinv hlt]
  have he : s.length + 1 - s.length = 0 + 1 := by omega
  rw [he, aux_eq_lem_5510 s h 0]

theorem comap_lem_27 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    (auxDef_3552 hinv s).ideal (s.length + 1) =
      (aux_decl_96 ((s.ideal s.length).comap (AuxNs4921.proj (sheafDef_28 s)))
          ((sheafDef_28 s).comap (AuxNs4921.proj (sheafDef_28 s))) m).comap
        (eqToHom (aux_eq_lem_11486 hinv s h)) := by
  have key : ∀ d : AuxNs3839 p I m E, d = s.auxDef_279 (auxDef_12472 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = AuxNs4921 (sheafDef_28 s),
        d.ideal (s.length + 1) =
          (aux_decl_96 ((s.ideal s.length).comap (AuxNs4921.proj (sheafDef_28 s)))
              ((sheafDef_28 s).comap (AuxNs4921.proj (sheafDef_28 s))) m).comap (eqToHom hobj) := by
    rintro d rfl hobj
    rewrite [aux_eq_lem_15965, comap_lem_32, comap_lem_2]
    rfl
  exact key (auxDef_3552 hinv s) (aux_eq_lem_3911 hinv s h)
    (aux_eq_lem_11486 hinv s h)

private theorem list_comap_lem_5 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (h : sheafComapDef_14 s) (d : AuxNs3839 p I m E)
    (hd : d = s.auxDef_279 (auxDef_12472 s h) hinv)
    (e : d.obj (s.length + 1) = AuxNs4921 (sheafDef_28 s)) :
    d.boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom e))
        (List.map (schemeSheafDef_9 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s))
            (s.boundary s.length) ++
          [schemeSheafComapDef_21 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s)]) := by
  subst hd
  refine Eq.trans (aux_eq_lem_501 s (auxDef_12472 s h) hinv (s.length + 1)) ?_
  refine Eq.trans (comap_lem_11 s (auxDef_12472 s h)) ?_
  exact congrArg
    (List.map (fun D : (AuxNs4921 (sheafDef_28 s)).IdealSheafData => D.comap (eqToHom e)))
    (list_lem_9 s h)

theorem list_comap_lem_3 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    (auxDef_3552 hinv s).boundary (s.length + 1) =
      List.map (fun D => D.comap (eqToHom (aux_eq_lem_11486 hinv s h)))
        (List.map (schemeSheafDef_9 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s))
            (s.boundary s.length) ++
          [schemeSheafComapDef_21 (AuxNs4921.proj (sheafDef_28 s)) (sheafDef_28 s)]) :=
  list_comap_lem_5 hinv s h (auxDef_3552 hinv s)
    (aux_eq_lem_3911 hinv s h) (aux_eq_lem_11486 hinv s h)

private theorem aux_eq_lem_9930 (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (i j : ℕ) (hi : s.length < i) (hj : i - s.length = j)
    (hobj : (s.auxDef_13977 t).obj i = t.obj j) :
    s.auxDef_10696 t i = eqToHom hobj ≫ t.proj j ≫ s.proj s.length := by
  subst hj
  exact aux_lem_3197 s t hi

theorem aux_lem_25140 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) :
    (auxDef_3552 hinv s).proj (s.length + 1) =
      eqToHom (aux_eq_lem_11486 hinv s h) ≫ AuxNs4921.proj (sheafDef_28 s) ≫ s.proj s.length := by
  have key : ∀ d : AuxNs3839 p I m E, d = s.auxDef_279 (auxDef_12472 s h) hinv →
      ∀ hobj : d.obj (s.length + 1) = AuxNs4921 (sheafDef_28 s),
        d.proj (s.length + 1) =
          eqToHom hobj ≫ AuxNs4921.proj (sheafDef_28 s) ≫ s.proj s.length := by
    rintro d rfl hobj
    rewrite [aux_eq_lem_6233,
      aux_eq_lem_9930 s (auxDef_12472 s h) (s.length + 1) 1 (by omega) (by omega)
        (aux_eq_lem_11412 s (auxDef_12472 s h)),
      aux_eq_lem_14257]
    rfl
  exact key (auxDef_3552 hinv s) (aux_eq_lem_3911 hinv s h)
    (aux_eq_lem_11486 hinv s h)

end AuxNs3839

section h_step_31326

variable {k : Type u} [Field k] {X : Scheme.{u}}

def schemeSheafListDef_33 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) : ℕ :=
  sInf {n : ℕ | AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n}

theorem of_scheme_sheaf_lem_268 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData)
    (hex : ∃ n : ℕ, AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n) :
    AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) (schemeSheafListDef_33 hinv p I m E) := by
  exact Nat.sInf_mem hex

theorem of_scheme_sheaf_lem_165 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ) (hn : n < schemeSheafListDef_33 hinv p I m E) :
    AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) := by
  have hn' : n < sInf {j : ℕ | AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) j} := hn
  have h_step_15684 : ¬ AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n := by
    intro hmem
    have hle : sInf {j : ℕ | AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) j} ≤ n :=
      Nat.sInf_le hmem
    exact absurd hle (not_le.mpr hn')
  by_contra aux_sym_5024
  exact h_step_15684
    ((AuxNs3839.aux_iff_lem_380 hinv (schemeSheafListDef_45 p I m E) n).mpr aux_sym_5024)

theorem eq_of_scheme_sheaf_lem_103 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (n : ℕ)
    (h_step_15684 : AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n)
    (aux_sym_5024 : ∀ j < n, AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) j)) :
    schemeSheafListDef_33 hinv p I m E = n := by
  have aux_sym_8036 : ∃ j : ℕ, AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) j := ⟨n, h_step_15684⟩
  have h1 : schemeSheafListDef_33 hinv p I m E ≤ n := Nat.sInf_le h_step_15684
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have hmem : AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E)
      (schemeSheafListDef_33 hinv p I m E) := Nat.sInf_mem aux_sym_8036
  exact ((AuxNs3839.aux_iff_lem_380 hinv _ _).mp hmem) (aux_sym_5024 _ hlt)

theorem of_scheme_sheaf_lem_280 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    schemeSheafListDef_29 hinv p I m E =
      AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E)
        (schemeSheafListDef_33 hinv p I m E) :=
  rfl

private theorem lt_of_scheme_sheaf_lem_6 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (n : ℕ) :
    (∀ j < n, AuxNs3839.sheafComapDef_14 (AuxNs3839.auxDef_9577 hinv s j)) →
      (AuxNs3839.auxDef_9577 hinv s n).length = s.length + n := by
  induction n with
  | zero =>
      intro _
      rw [AuxNs3839.aux_eq_lem_11915, Nat.add_zero]
  | succ n ih =>
      intro aux_sym_5024
      have h2 : AuxNs3839.sheafComapDef_14 (AuxNs3839.auxDef_9577 hinv s n) :=
        aux_sym_5024 n (Nat.lt_succ_self n)
      have h1 := ih (fun j hj => aux_sym_5024 j (Nat.lt_succ_of_lt hj))
      have e1 : (AuxNs3839.auxDef_9577 hinv s (n + 1)).length
          = (AuxNs3839.auxDef_9577 hinv s n).length + 1 := by
        rw [AuxNs3839.aux_eq_lem_14858,
          AuxNs3839.aux_eq_lem_1184 hinv _ h2]
      omega

theorem eq_of_scheme_sheaf_lem_286 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) :
    (schemeSheafListDef_29 hinv p I m E).length = schemeSheafListDef_33 hinv p I m E := by
  have h := lt_of_scheme_sheaf_lem_6 hinv (schemeSheafListDef_45 p I m E)
    (schemeSheafListDef_33 hinv p I m E)
    (fun j hj => of_scheme_sheaf_lem_165 hinv p I m E j hj)
  rw [of_scheme_sheaf_lem_280, h, eq_zero_of_scheme_sheaf_lem_2, Nat.zero_add]

private theorem eq_of_scheme_sheaf_lem_173 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (i : ℕ) (hi : i ≤ d.length) :
    (AuxNs3839.auxDef_3552 hinv d).obj i = d.obj i := by
  by_cases h : AuxNs3839.sheafComapDef_14 d
  · rw [AuxNs3839.aux_eq_lem_3911 hinv d h]
    exact AuxNs3839.aux_eq_lem_461 d (AuxNs3839.auxDef_12472 d h) hinv hi
  · have hs : AuxNs3839.auxDef_3552 hinv d = d := by
      unfold AuxNs3839.auxDef_3552
      rw [dif_neg h]
    rw [hs]

private theorem le_of_scheme_sheaf_lem_36 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) :
    d.length ≤ (AuxNs3839.auxDef_3552 hinv d).length := by
  by_cases h : AuxNs3839.sheafComapDef_14 d
  · rw [AuxNs3839.aux_eq_lem_1184 hinv d h]
    omega
  · have hs : AuxNs3839.auxDef_3552 hinv d = d := by
      unfold AuxNs3839.auxDef_3552
      rw [dif_neg h]
    exact le_of_eq (by rw [hs])

private theorem le_of_scheme_sheaf_lem_62 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (j : ℕ) :
    d.length ≤ (AuxNs3839.auxDef_9577 hinv d j).length ∧
      ∀ i ≤ d.length, (AuxNs3839.auxDef_9577 hinv d j).obj i = d.obj i := by
  induction j with
  | zero =>
      refine ⟨?_, ?_⟩
      · exact le_of_eq (by rw [AuxNs3839.aux_eq_lem_11915])
      · intro i _
        rw [AuxNs3839.aux_eq_lem_11915]
  | succ j ih =>
      refine ⟨?_, ?_⟩
      · refine le_trans ih.1 ?_
        rw [AuxNs3839.aux_eq_lem_14858]
        exact le_of_scheme_sheaf_lem_36 hinv (AuxNs3839.auxDef_9577 hinv d j)
      · intro i hi
        rw [AuxNs3839.aux_eq_lem_14858,
          eq_of_scheme_sheaf_lem_173 hinv (AuxNs3839.auxDef_9577 hinv d j) i
            (le_trans hi ih.1)]
        exact ih.2 i hi

private theorem of_scheme_sheaf_lem_295 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (a b : ℕ) :
    AuxNs3839.auxDef_9577 hinv d (a + b) =
      AuxNs3839.auxDef_9577 hinv (AuxNs3839.auxDef_9577 hinv d a) b := by
  induction b with
  | zero => rw [Nat.add_zero, AuxNs3839.aux_eq_lem_11915]
  | succ b ih =>
      rw [← Nat.add_assoc, AuxNs3839.aux_eq_lem_14858,
        AuxNs3839.aux_eq_lem_14858, ih]

theorem of_scheme_sheaf_lem_75 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ schemeSheafListDef_33 hinv p I m E) :
    (schemeSheafListDef_29 hinv p I m E).obj n =
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).obj
        (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length := by
  have hlen : (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length = n := by
    have h := lt_of_scheme_sheaf_lem_6 hinv (schemeSheafListDef_45 p I m E) n
      (fun j hj => of_scheme_sheaf_lem_165 hinv p I m E j (lt_of_lt_of_le hj hn))
    rw [eq_zero_of_scheme_sheaf_lem_2, Nat.zero_add] at h
    exact h
  rw [hlen]
  have hsplit : schemeSheafListDef_33 hinv p I m E = n + (schemeSheafListDef_33 hinv p I m E - n) := by
    omega
  rw [of_scheme_sheaf_lem_280, hsplit, of_scheme_sheaf_lem_295 hinv (schemeSheafListDef_45 p I m E) n
    (schemeSheafListDef_33 hinv p I m E - n)]
  exact (le_of_scheme_sheaf_lem_62 hinv
    (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)
    (schemeSheafListDef_33 hinv p I m E - n)).2 n (le_of_eq hlen.symm)

private theorem comap_eq_of_scheme_sheaf_lem_122 {V W : Scheme.{u}} (h : V = W)
    (J : W.IdealSheafData) :
    (J.comap (eqToHom h)).comap (eqToHom h.symm) = J := by
  subst h
  simp

private theorem of_scheme_sheaf_lem_237 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) (j : ℕ) :
    (AuxNs3839.auxDef_9577 hinv s j).AuxNs342
      (AuxNs3839.auxDef_9577 hinv s (j + 1)) := by
  by_cases h : AuxNs3839.sheafComapDef_14 (AuxNs3839.auxDef_9577 hinv s j)
  · rw [AuxNs3839.aux_eq_lem_14858,
      AuxNs3839.aux_eq_lem_3911 hinv _ h]
    exact AuxNs3839.aux_lem_23045 _ _ hinv
  · have hs : AuxNs3839.auxDef_3552 hinv (AuxNs3839.auxDef_9577 hinv s j)
        = AuxNs3839.auxDef_9577 hinv s j := by
      unfold AuxNs3839.auxDef_3552
      rw [dif_neg h]
    rw [AuxNs3839.aux_eq_lem_14858, hs]
    exact AuxNs3839.AuxNs342.aux_sym_169 _

private theorem of_scheme_sheaf_lem_271 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) {i j : ℕ} (hij : i ≤ j) :
    (AuxNs3839.auxDef_9577 hinv s i).AuxNs342
      (AuxNs3839.auxDef_9577 hinv s j) := by
  induction j with
  | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      exact AuxNs3839.AuxNs342.aux_sym_169 _
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hij with h | h
      · subst h
        exact AuxNs3839.AuxNs342.aux_sym_169 _
      · exact (ih (Nat.lt_succ_iff.mp h)).trans (of_scheme_sheaf_lem_237 hinv s n)

private theorem comap_eq_of_scheme_sheaf_lem_35 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (A B : AuxNs3839 p I m E) (n : ℕ) (hlen : A.length = n)
    (hpre : A.AuxNs342 B) (hobj : B.obj n = A.obj A.length) :
    B.ideal n = (A.ideal A.length).comap (eqToHom hobj) := by
  subst hlen
  rw [hpre.ideal_eq A.length le_rfl]
  exact (comap_eq_of_scheme_sheaf_lem_122 (hpre.obj_eq A.length le_rfl) (B.ideal A.length)).symm

theorem comap_of_scheme_sheaf_lem_92 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ schemeSheafListDef_33 hinv p I m E) :
    (schemeSheafListDef_29 hinv p I m E).ideal n =
      ((AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).ideal
          (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length).comap
        (eqToHom (of_scheme_sheaf_lem_75 hinv p I m E n hn)) := by
  have aux_sym_5024 : ∀ j < n, AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) j) :=
    fun j hj => of_scheme_sheaf_lem_165 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length = n := by
    rw [lt_of_scheme_sheaf_lem_6 hinv (schemeSheafListDef_45 p I m E) n aux_sym_5024,
      eq_zero_of_scheme_sheaf_lem_2, Nat.zero_add]
  have hpre : (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).AuxNs342
      (schemeSheafListDef_29 hinv p I m E) := by
    rw [of_scheme_sheaf_lem_280]
    exact of_scheme_sheaf_lem_271 hinv (schemeSheafListDef_45 p I m E) hn
  exact comap_eq_of_scheme_sheaf_lem_35
    (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)
    (schemeSheafListDef_29 hinv p I m E) n hlen hpre (of_scheme_sheaf_lem_75 hinv p I m E n hn)

private theorem comap_eq_of_scheme_sheaf_lem_165 {Y : Scheme.{u}} (q : Y = Y) (Z : Y.IdealSheafData) :
    Z.comap (eqToHom q) = Z := by
  simp

private theorem list_comap_eq_of_scheme_lem {Y : Scheme.{u}} (q : Y = Y) (L : List Y.IdealSheafData) :
    List.map (fun D => D.comap (eqToHom q)) L = L := by
  induction L with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_165]

private theorem comap_eq_of_scheme_sheaf_lem_183 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C) (hAC : A = C)
    (D : C.IdealSheafData) :
    (D.comap (eqToHom hBC)).comap (eqToHom hAB) = D.comap (eqToHom hAC) := by
  cases hAB
  cases hBC
  simp only [comap_eq_of_scheme_sheaf_lem_165]

private theorem comap_of_scheme_sheaf_lem_91 {A B C : Scheme.{u}} (hAB : A = B) (hBC : B = C)
    (hAC : A = C) (L : List C.IdealSheafData) :
    List.map (fun D : B.IdealSheafData => D.comap (eqToHom hAB))
        (List.map (fun D : C.IdealSheafData => D.comap (eqToHom hBC)) L)
      = List.map (fun D : C.IdealSheafData => D.comap (eqToHom hAC)) L := by
  induction L with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, comap_eq_of_scheme_sheaf_lem_183 hAB hBC hAC]

private theorem list_comap_of_scheme_lem_7 (hinv : SchemeSheafListStruct6.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (h : AuxNs3839.sheafComapDef_14 s) (i : ℕ) (hi : i ≤ s.length)
    (ho : (AuxNs3839.auxDef_3552 hinv s).obj i = s.obj i) :
    (AuxNs3839.auxDef_3552 hinv s).boundary i =
      List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  have key : ∀ d : AuxNs3839 p I m E,
      d = s.auxDef_279 (AuxNs3839.auxDef_12472 s h) hinv →
      ∀ ho' : d.obj i = s.obj i,
        d.boundary i = List.map (fun D => D.comap (eqToHom ho')) (s.boundary i) := by
    rintro d rfl ho'
    refine Eq.trans
      (AuxNs3839.aux_eq_lem_501 s (AuxNs3839.auxDef_12472 s h) hinv i) ?_
    exact AuxNs3839.comap_lem_21 s (AuxNs3839.auxDef_12472 s h) hi
  exact key (AuxNs3839.auxDef_3552 hinv s)
    (AuxNs3839.aux_eq_lem_3911 hinv s h) ho

private theorem list_comap_lt_of_scheme_lem (hinv : SchemeSheafListStruct6.{u})
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : AuxNs3839 p I m E) (i : ℕ) (hi : i ≤ s.length) (d : ℕ) :
    (∀ j < d, AuxNs3839.sheafComapDef_14 (AuxNs3839.auxDef_9577 hinv s j)) →
      ∀ ho : (AuxNs3839.auxDef_9577 hinv s d).obj i = s.obj i,
        (AuxNs3839.auxDef_9577 hinv s d).boundary i =
          List.map (fun D => D.comap (eqToHom ho)) (s.boundary i) := by
  induction d with
  | zero =>
      intro _ ho
      exact (list_comap_eq_of_scheme_lem ho (s.boundary i)).symm
  | succ d ih =>
      intro aux_sym_5024 ho
      have h2 : AuxNs3839.sheafComapDef_14 (AuxNs3839.auxDef_9577 hinv s d) :=
        aux_sym_5024 d (Nat.lt_succ_self d)
      have hlen : (AuxNs3839.auxDef_9577 hinv s d).length = s.length + d :=
        lt_of_scheme_sheaf_lem_6 hinv s d (fun j hj => aux_sym_5024 j (Nat.lt_succ_of_lt hj))
      have hi' : i ≤ (AuxNs3839.auxDef_9577 hinv s d).length := by omega
      have h_step_54744 : (AuxNs3839.auxDef_3552 hinv
            (AuxNs3839.auxDef_9577 hinv s d)).obj i
          = (AuxNs3839.auxDef_9577 hinv s d).obj i :=
        eq_of_scheme_sheaf_lem_173 hinv (AuxNs3839.auxDef_9577 hinv s d) i hi'
      have h_step_3856 : (AuxNs3839.auxDef_9577 hinv s d).obj i = s.obj i :=
        Eq.trans h_step_54744.symm ho
      have h_step_31760 := list_comap_of_scheme_lem_7 hinv
        (AuxNs3839.auxDef_9577 hinv s d) h2 i hi' h_step_54744
      have h_step_22851 := ih (fun j hj => aux_sym_5024 j (Nat.lt_succ_of_lt hj)) h_step_3856
      exact Eq.trans h_step_31760
        (Eq.trans (congrArg (List.map (fun D => D.comap (eqToHom h_step_54744))) h_step_22851)
          (comap_of_scheme_sheaf_lem_91 h_step_54744 h_step_3856 ho (s.boundary i)))

private theorem list_comap_eq_of_scheme_lem_13
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (d t : AuxNs3839 p I m E) (n L : ℕ) (hL : L = n)
    (hb : ∀ ho : d.obj n = t.obj n,
      d.boundary n = List.map (fun D => D.comap (eqToHom ho)) (t.boundary n))
    (H : d.obj n = t.obj L) :
    d.boundary n = List.map (fun D => D.comap (eqToHom H)) (t.boundary L) := by
  subst hL
  exact hb H

theorem list_comap_of_scheme_lem_13 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n ≤ schemeSheafListDef_33 hinv p I m E) :
    (schemeSheafListDef_29 hinv p I m E).boundary n =
      List.map (fun D => D.comap (eqToHom (of_scheme_sheaf_lem_75 hinv p I m E n hn)))
        ((AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).boundary
          (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length) := by
  have h_step_48751 : ∀ j < n, AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) j) :=
    fun j hj => of_scheme_sheaf_lem_165 hinv p I m E j (lt_of_lt_of_le hj hn)
  have hlen : (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length = n := by
    rw [lt_of_scheme_sheaf_lem_6 hinv (schemeSheafListDef_45 p I m E) n h_step_48751,
      eq_zero_of_scheme_sheaf_lem_2, Nat.zero_add]
  have h1 : n + (schemeSheafListDef_33 hinv p I m E - n) = schemeSheafListDef_33 hinv p I m E := by omega
  have hseq : schemeSheafListDef_29 hinv p I m E =
      AuxNs3839.auxDef_9577 hinv
        (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)
        (schemeSheafListDef_33 hinv p I m E - n) := by
    have h2 : AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E)
        (n + (schemeSheafListDef_33 hinv p I m E - n))
        = AuxNs3839.auxDef_9577 hinv
            (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)
            (schemeSheafListDef_33 hinv p I m E - n) :=
      of_scheme_sheaf_lem_295 hinv (schemeSheafListDef_45 p I m E) n (schemeSheafListDef_33 hinv p I m E - n)
    rw [h1] at h2
    exact Eq.trans (of_scheme_sheaf_lem_280 hinv p I m E) h2
  have h_step_43918 : ∀ j < schemeSheafListDef_33 hinv p I m E - n, AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv
        (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) j) := by
    intro j hj
    have h3 : AuxNs3839.auxDef_9577 hinv
        (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) j
        = AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) (n + j) :=
      (of_scheme_sheaf_lem_295 hinv (schemeSheafListDef_45 p I m E) n j).symm
    rw [h3]
    exact of_scheme_sheaf_lem_165 hinv p I m E (n + j) (by omega)
  have key : ∀ d : AuxNs3839 p I m E,
      d = AuxNs3839.auxDef_9577 hinv
            (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)
            (schemeSheafListDef_33 hinv p I m E - n) →
      ∀ ho : d.obj n = (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).obj n,
        d.boundary n = List.map (fun D => D.comap (eqToHom ho))
          ((AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).boundary n) := by
    rintro d rfl ho
    exact list_comap_lt_of_scheme_lem hinv
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) n (by omega)
      (schemeSheafListDef_33 hinv p I m E - n) h_step_43918 ho
  exact list_comap_eq_of_scheme_lem_13 (schemeSheafListDef_29 hinv p I m E)
    (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) n
    (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length hlen
    (key (schemeSheafListDef_29 hinv p I m E) hseq) (of_scheme_sheaf_lem_75 hinv p I m E n hn)

private theorem eq_of_scheme_sheaf_lem_317 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (s : AuxNs3839 p I m E)
    (t : AuxNs3839 (s.proj s.length ≫ p) (s.ideal s.length) m (s.boundary s.length))
    (hinv : SchemeSheafListStruct6.{u}) (i : ℕ) :
    (s.auxDef_279 t hinv).center i = (s.auxDef_13977 t).center i :=
  rfl

private theorem comap_eq_of_scheme_sheaf_lem_65 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (i : ℕ) (hi : i < d.length)
    (e : (AuxNs3839.auxDef_3552 hinv d).obj i = d.obj i) :
    (AuxNs3839.auxDef_3552 hinv d).center i = (d.center i).comap (eqToHom e) := by
  by_cases h : AuxNs3839.sheafComapDef_14 d
  · have key : ∀ D : AuxNs3839 p I m E,
        D = d.auxDef_279 (AuxNs3839.auxDef_12472 d h) hinv →
        ∀ aux_sym_1682 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom aux_sym_1682) := by
      rintro D rfl aux_sym_1682
      refine Eq.trans
        (eq_of_scheme_sheaf_lem_317 d (AuxNs3839.auxDef_12472 d h) hinv i) ?_
      exact AuxNs3839.comap_lem_16 d (AuxNs3839.auxDef_12472 d h) hi
    exact key (AuxNs3839.auxDef_3552 hinv d)
      (AuxNs3839.aux_eq_lem_3911 hinv d h) e
  · have hs : AuxNs3839.auxDef_3552 hinv d = d := by
      unfold AuxNs3839.auxDef_3552
      rw [dif_neg h]
    have key : ∀ D : AuxNs3839 p I m E, D = d →
        ∀ aux_sym_1682 : D.obj i = d.obj i, D.center i = (d.center i).comap (eqToHom aux_sym_1682) := by
      rintro D rfl aux_sym_1682
      exact (comap_eq_of_scheme_sheaf_lem_165 aux_sym_1682 _).symm
    exact key (AuxNs3839.auxDef_3552 hinv d) hs e

private theorem comap_eq_of_scheme_sheaf_lem_121 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (i : ℕ) (hi : i < d.length) (j : ℕ) :
    ∀ e : (AuxNs3839.auxDef_9577 hinv d j).obj i = d.obj i,
      (AuxNs3839.auxDef_9577 hinv d j).center i = (d.center i).comap (eqToHom e) := by
  induction j with
  | zero =>
      intro e
      exact (comap_eq_of_scheme_sheaf_lem_165 e (d.center i)).symm
  | succ j ih =>
      intro e
      have e2 : (AuxNs3839.auxDef_9577 hinv d j).obj i = d.obj i :=
        (le_of_scheme_sheaf_lem_62 hinv d j).2 i (le_of_lt hi)
      have hij : i < (AuxNs3839.auxDef_9577 hinv d j).length :=
        lt_of_lt_of_le hi (le_of_scheme_sheaf_lem_62 hinv d j).1
      have e1 : (AuxNs3839.auxDef_3552 hinv
            (AuxNs3839.auxDef_9577 hinv d j)).obj i
          = (AuxNs3839.auxDef_9577 hinv d j).obj i :=
        eq_of_scheme_sheaf_lem_173 hinv (AuxNs3839.auxDef_9577 hinv d j) i (le_of_lt hij)
      refine Eq.trans
        (comap_eq_of_scheme_sheaf_lem_65 hinv (AuxNs3839.auxDef_9577 hinv d j) i hij e1) ?_
      rw [ih e2]
      exact comap_eq_of_scheme_sheaf_lem_183 e1 e2 e (d.center i)

private theorem comap_of_scheme_sheaf_lem_15 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (h : AuxNs3839.sheafComapDef_14 d) (i : ℕ) (hi : i = d.length)
    (e : (AuxNs3839.auxDef_3552 hinv d).obj i = d.obj d.length) :
    (AuxNs3839.auxDef_3552 hinv d).center i =
      (AuxNs3839.sheafDef_28 d).comap (eqToHom e) := by
  subst hi
  have key : ∀ D : AuxNs3839 p I m E,
      D = d.auxDef_279 (AuxNs3839.auxDef_12472 d h) hinv →
      ∀ aux_sym_1682 : D.obj d.length = d.obj d.length,
        D.center d.length = (AuxNs3839.sheafDef_28 d).comap (eqToHom aux_sym_1682) := by
    rintro D rfl aux_sym_1682
    have hc : (d.auxDef_13977 (AuxNs3839.auxDef_12472 d h)).obj d.length
        = d.obj d.length :=
      AuxNs3839.aux_eq_lem_9702 d (AuxNs3839.auxDef_12472 d h) (le_refl d.length)
    have aux_sym_7858 : (d.auxDef_13977 (AuxNs3839.auxDef_12472 d h)).obj d.length
        = (AuxNs3839.auxDef_12472 d h).obj 0 :=
      hc.trans (AuxNs3839.aux_eq_lem_14181 d h).symm
    have s1 : (d.auxDef_279 (AuxNs3839.auxDef_12472 d h) hinv).center d.length
        = (((AuxNs3839.auxDef_12472 d h).center 0).comap
            (AuxNs3839.auxDef_12472 d h).isoZero.inv).comap (eqToHom hc) :=
      AuxNs3839.comap_lem_48 d (AuxNs3839.auxDef_12472 d h)
    have s2 : (((AuxNs3839.auxDef_12472 d h).center 0).comap
            (AuxNs3839.auxDef_12472 d h).isoZero.inv).comap (eqToHom hc)
        = (((AuxNs3839.auxDef_12472 d h).center 0).comap
            (eqToHom (AuxNs3839.aux_eq_lem_14181 d h).symm)).comap (eqToHom hc) := by
      rw [AuxNs3839.aux_eq_lem_5780]
    have aux_sym_7098 : (((AuxNs3839.auxDef_12472 d h).center 0).comap
                 (eqToHom (AuxNs3839.aux_eq_lem_14181 d h).symm)).comap (eqToHom hc)
        = ((AuxNs3839.auxDef_12472 d h).center 0).comap (eqToHom aux_sym_7858) :=
      comap_eq_of_scheme_sheaf_lem_183 hc (AuxNs3839.aux_eq_lem_14181 d h).symm aux_sym_7858
        ((AuxNs3839.auxDef_12472 d h).center 0)
    have aux_sym_9858 : ((AuxNs3839.auxDef_12472 d h).center 0).comap (eqToHom aux_sym_7858)
        = (AuxNs3839.sheafDef_28 d).comap (eqToHom aux_sym_1682) := by
      rw [AuxNs3839.aux_eq_lem_1264]
      rfl
    exact s1.trans (s2.trans (aux_sym_7098.trans aux_sym_9858))
  exact key (AuxNs3839.auxDef_3552 hinv d)
    (AuxNs3839.aux_eq_lem_3911 hinv d h) e

private theorem comap_eq_of_scheme_sheaf_lem_154 {p : X ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} (hinv : SchemeSheafListStruct6.{u})
    (d : AuxNs3839 p I m E) (n : ℕ) (hlen : d.length = n)
    (h : AuxNs3839.sheafComapDef_14 d) (r : ℕ) (D : AuxNs3839 p I m E)
    (hD : D = AuxNs3839.auxDef_9577 hinv (AuxNs3839.auxDef_3552 hinv d) r)
    (aux_sym_1682 : D.obj n = d.obj d.length) :
    D.center n = (AuxNs3839.sheafDef_28 d).comap (eqToHom aux_sym_1682) := by
  subst hD
  have aux_sym_2961 : (AuxNs3839.auxDef_3552 hinv d).length = n + 1 := by
    rw [AuxNs3839.aux_eq_lem_1184 hinv d h, hlen]
  have hn1 : n < (AuxNs3839.auxDef_3552 hinv d).length := by omega
  have e1 : (AuxNs3839.auxDef_9577 hinv
        (AuxNs3839.auxDef_3552 hinv d) r).obj n
      = (AuxNs3839.auxDef_3552 hinv d).obj n :=
    (le_of_scheme_sheaf_lem_62 hinv (AuxNs3839.auxDef_3552 hinv d) r).2 n
      (le_of_lt hn1)
  have h_step_39174 : (AuxNs3839.auxDef_3552 hinv d).obj n = d.obj d.length :=
    (eq_of_scheme_sheaf_lem_173 hinv d n (le_of_eq hlen.symm)).trans (congrArg d.obj hlen.symm)
  rw [comap_eq_of_scheme_sheaf_lem_121 hinv (AuxNs3839.auxDef_3552 hinv d) n hn1 r e1,
    comap_of_scheme_sheaf_lem_15 hinv d h n hlen.symm h_step_39174]
  exact comap_eq_of_scheme_sheaf_lem_183 e1 h_step_39174 aux_sym_1682 (AuxNs3839.sheafDef_28 d)

theorem comap_of_scheme_sheaf_lem_93 (hinv : SchemeSheafListStruct6.{u}) (p : X ⟶ Spec (CommRingCat.of k))
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (n : ℕ)
    (hn : n < schemeSheafListDef_33 hinv p I m E) :
    (schemeSheafListDef_29 hinv p I m E).center n =
      (AuxNs3839.sheafDef_28
          (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n)).comap
        (eqToHom (of_scheme_sheaf_lem_75 hinv p I m E n (Nat.le_of_lt hn))) := by
  have hlen : (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n).length = n := by
    have h := lt_of_scheme_sheaf_lem_6 hinv (schemeSheafListDef_45 p I m E) n
      (fun j hj => of_scheme_sheaf_lem_165 hinv p I m E j (lt_trans hj hn))
    rw [eq_zero_of_scheme_sheaf_lem_2, Nat.zero_add] at h
    exact h
  have aux_sym_5024 : AuxNs3839.sheafComapDef_14
      (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) :=
    of_scheme_sheaf_lem_165 hinv p I m E n hn
  have hsplit : schemeSheafListDef_33 hinv p I m E
      = (n + 1) + (schemeSheafListDef_33 hinv p I m E - (n + 1)) := by
    omega
  have h1 : AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E)
        (schemeSheafListDef_33 hinv p I m E)
      = AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E)
          ((n + 1) + (schemeSheafListDef_33 hinv p I m E - (n + 1))) := by
    rw [← hsplit]
  have hseq : schemeSheafListDef_29 hinv p I m E =
      AuxNs3839.auxDef_9577 hinv
        (AuxNs3839.auxDef_3552 hinv
          (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n))
        (schemeSheafListDef_33 hinv p I m E - (n + 1)) := by
    rw [of_scheme_sheaf_lem_280, h1,
      of_scheme_sheaf_lem_295 hinv (schemeSheafListDef_45 p I m E) (n + 1)
        (schemeSheafListDef_33 hinv p I m E - (n + 1)),
      AuxNs3839.aux_eq_lem_14858]
  exact comap_eq_of_scheme_sheaf_lem_154 hinv
    (AuxNs3839.auxDef_9577 hinv (schemeSheafListDef_45 p I m E) n) n
    hlen aux_sym_5024 (schemeSheafListDef_33 hinv p I m E - (n + 1)) (schemeSheafListDef_29 hinv p I m E) hseq
    (of_scheme_sheaf_lem_75 hinv p I m E n (Nat.le_of_lt hn))

end h_step_31326

namespace AuxNs3839

section AuxNs1625

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

def auxDef_7289 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) : ℕ :=
  sInf {n : ℕ | auxDef_8144 hinv s n}

theorem aux_eq_lem_10175 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) :
    auxDef_7289 hinv s = sInf {n : ℕ | auxDef_8144 hinv s n} :=
  rfl

def auxDef_4292 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) :
    AuxNs3839 p I m E :=
  auxDef_9577 hinv s (auxDef_7289 hinv s)

theorem aux_eq_lem_14204 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) :
    auxDef_4292 hinv s = auxDef_9577 hinv s (auxDef_7289 hinv s) :=
  rfl

theorem aux_lem_19979 (s : AuxNs3839 p I m E)
    (h : sheafDef_28 s = ⊤) : ¬ sheafComapDef_14 s :=
  fun hs => hs.1 h

theorem aux_eq_zero_lem_214 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (h : ¬ sheafComapDef_14 s) : auxDef_7289 hinv s = 0 := by
  have h0 : auxDef_8144 hinv s 0 := (aux_iff_lem_380 hinv s 0).mpr h
  show sInf {n : ℕ | auxDef_8144 hinv s n} = 0
  exact Nat.le_zero.mp (Nat.sInf_le h0)

theorem aux_eq_lem_10029 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (h : ¬ sheafComapDef_14 s) : auxDef_4292 hinv s = s := by
  have h0 : auxDef_7289 hinv s = 0 := aux_eq_zero_lem_214 hinv s h
  show auxDef_9577 hinv s (auxDef_7289 hinv s) = s
  rw [h0, aux_eq_lem_11915]

theorem aux_eq_lem_2140 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (h : sheafDef_28 s = ⊤) : auxDef_4292 hinv s = s :=
  aux_eq_lem_10029 hinv s (aux_lem_19979 s h)

private theorem aux_eq_lem_4858 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (j : ℕ) :
    auxDef_9577 hinv (auxDef_3552 hinv s) j = auxDef_9577 hinv s (j + 1) := by
  induction j with
  | zero =>
      show auxDef_3552 hinv s = auxDef_9577 hinv s (0 + 1)
      rw [aux_eq_lem_14858, aux_eq_lem_11915]
  | succ j ih =>
      have h1 : auxDef_9577 hinv (auxDef_3552 hinv s) (j + 1)
          = auxDef_3552 hinv (auxDef_9577 hinv (auxDef_3552 hinv s) j) :=
        aux_eq_lem_14858 hinv (auxDef_3552 hinv s) j
      have h2 : auxDef_9577 hinv s (j + 1 + 1)
          = auxDef_3552 hinv (auxDef_9577 hinv s (j + 1)) :=
        aux_eq_lem_14858 hinv s (j + 1)
      rw [h1, h2, ih]

private theorem aux_iff_lem_404 (hinv : SchemeSheafListStruct6.{u})
    (s : AuxNs3839 p I m E) (j : ℕ) :
    auxDef_8144 hinv (auxDef_3552 hinv s) j ↔ auxDef_8144 hinv s (j + 1) := by
  have e1 : auxDef_9577 hinv (auxDef_3552 hinv s) (j + 1)
      = auxDef_9577 hinv s (j + 1 + 1) :=
    aux_eq_lem_4858 hinv s (j + 1)
  have e2 : auxDef_9577 hinv (auxDef_3552 hinv s) j
      = auxDef_9577 hinv s (j + 1) := aux_eq_lem_4858 hinv s j
  show (auxDef_9577 hinv (auxDef_3552 hinv s) (j + 1)).length
      = (auxDef_9577 hinv (auxDef_3552 hinv s) j).length ↔
    (auxDef_9577 hinv s (j + 1 + 1)).length = (auxDef_9577 hinv s (j + 1)).length
  rw [e1, e2]

theorem aux_eq_lem_15727 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) (hex : ∃ n : ℕ, auxDef_8144 hinv s n) :
    auxDef_4292 hinv s = auxDef_4292 hinv (auxDef_3552 hinv s) := by
  have hmem : auxDef_8144 hinv s (auxDef_7289 hinv s) := Nat.sInf_mem hex
  have aux_sym_8036 : auxDef_7289 hinv s ≠ 0 := by
    intro h0
    have h1 : ¬ sheafComapDef_14 (auxDef_9577 hinv s (auxDef_7289 hinv s)) :=
      (aux_iff_lem_380 hinv s (auxDef_7289 hinv s)).mp hmem
    rw [h0] at h1
    exact h1 h
  have hN : auxDef_7289 hinv s = (auxDef_7289 hinv s - 1) + 1 := by omega
  have h_step_25680 : auxDef_8144 hinv s ((auxDef_7289 hinv s - 1) + 1) := by
    rw [← hN]
    exact hmem
  have h_step_28653 : auxDef_8144 hinv (auxDef_3552 hinv s) (auxDef_7289 hinv s - 1) :=
    (aux_iff_lem_404 hinv s (auxDef_7289 hinv s - 1)).mpr h_step_25680
  have h_step_22516 : auxDef_7289 hinv (auxDef_3552 hinv s) ≤ auxDef_7289 hinv s - 1 :=
    Nat.sInf_le h_step_28653
  have h_step_3240 : ∃ j : ℕ, auxDef_8144 hinv (auxDef_3552 hinv s) j :=
    ⟨auxDef_7289 hinv s - 1, h_step_28653⟩
  have h_step_8116 : auxDef_8144 hinv (auxDef_3552 hinv s) (auxDef_7289 hinv (auxDef_3552 hinv s)) :=
    Nat.sInf_mem h_step_3240
  have h_step_12117 : auxDef_8144 hinv s (auxDef_7289 hinv (auxDef_3552 hinv s) + 1) :=
    (aux_iff_lem_404 hinv s (auxDef_7289 hinv (auxDef_3552 hinv s))).mp
      h_step_8116
  have h_step_22545 : auxDef_7289 hinv s ≤ auxDef_7289 hinv (auxDef_3552 hinv s) + 1 :=
    Nat.sInf_le h_step_12117
  have h_step_12015 : auxDef_7289 hinv (auxDef_3552 hinv s) = auxDef_7289 hinv s - 1 := by omega
  show auxDef_9577 hinv s (auxDef_7289 hinv s)
      = auxDef_9577 hinv (auxDef_3552 hinv s) (auxDef_7289 hinv (auxDef_3552 hinv s))
  rw [h_step_12015, aux_eq_lem_4858 hinv s (auxDef_7289 hinv s - 1), ← hN]

theorem aux_eq_lem_11167 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E)
    (h : sheafComapDef_14 s) (hex : ∃ n : ℕ, auxDef_8144 hinv s n) :
    auxDef_4292 hinv s = auxDef_4292 hinv (s.auxDef_279 (auxDef_12472 s h) hinv) := by
  rw [← aux_eq_lem_3911 hinv s h]
  exact aux_eq_lem_15727 hinv s h hex

theorem aux_lem_29751 (hinv : SchemeSheafListStruct6.{u}) (s : AuxNs3839 p I m E) :
    s.AuxNs342 (auxDef_4292 hinv s) := by
  rw [aux_eq_lem_14204]
  have h := of_scheme_sheaf_lem_271 hinv s (Nat.zero_le (auxDef_7289 hinv s))
  rwa [aux_eq_lem_11915] at h

end AuxNs1625

end AuxNs3839

section h_step_37148

variable {k : Type u} [Field k] {X : Scheme.{u}}

theorem of_scheme_sheaf_lem_30 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    schemeSheafListDef_33 hinv p I m E =
      AuxNs3839.auxDef_7289 hinv (schemeSheafListDef_45 p I m E) :=
  rfl

theorem of_scheme_sheaf_lem_267 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    schemeSheafListDef_29 hinv p I m E =
      AuxNs3839.auxDef_4292 hinv (schemeSheafListDef_45 p I m E) :=
  rfl

theorem of_scheme_sheaf_lem_130 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : AuxNs3839.sheafComapDef_14 (schemeSheafListDef_45 p I m E))
    (hex : ∃ n : ℕ, AuxNs3839.auxDef_8144 hinv (schemeSheafListDef_45 p I m E) n) :
    schemeSheafListDef_29 hinv p I m E =
      AuxNs3839.auxDef_4292 hinv
        ((schemeSheafListDef_45 p I m E).auxDef_279
          (AuxNs3839.auxDef_12472 (schemeSheafListDef_45 p I m E) h) hinv) := by
  rw [of_scheme_sheaf_lem_267]
  exact AuxNs3839.aux_eq_lem_11167 hinv (schemeSheafListDef_45 p I m E) h hex

theorem eq_of_scheme_sheaf_lem_113 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : ¬ AuxNs3839.sheafComapDef_14 (schemeSheafListDef_45 p I m E)) :
    schemeSheafListDef_29 hinv p I m E = schemeSheafListDef_45 p I m E := by
  rw [of_scheme_sheaf_lem_267]
  exact AuxNs3839.aux_eq_lem_10029 hinv (schemeSheafListDef_45 p I m E) h

theorem eq_of_scheme_sheaf_lem_180 (hinv : SchemeSheafListStruct6.{u})
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (h : AuxNs3839.sheafDef_28 (schemeSheafListDef_45 p I m E) = ⊤) :
    schemeSheafListDef_29 hinv p I m E = schemeSheafListDef_45 p I m E :=
  eq_of_scheme_sheaf_lem_113 hinv p I m E
    (AuxNs3839.aux_lem_19979 (schemeSheafListDef_45 p I m E) h)

end h_step_37148

end AuxNs6572

end
