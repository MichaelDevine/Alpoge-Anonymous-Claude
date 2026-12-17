import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmoduleEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafFinset
import Reductions.Scheme.SchemeSheafIdealLe3
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList21
import Reductions.Scheme.SchemeSheafFinsetSubset2
import Reductions.Scheme.SchemeSheafList11
import Reductions.Scheme.SchemeSheafList58
import Reductions.Scheme.SchemeSheafListDefs10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

theorem comap_eq_of_scheme_sheaf_lem_106 {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    aux_sym_2398 (J.comap e.hom) n = ⇑e.hom ⁻¹' aux_sym_2398 J n :=
  comap_eq_of_scheme_sheaf_lem_22 e J n

namespace AuxStruct155

def aux_sym_166 {X : Scheme.{u}} (d : AuxStruct155 X) (i : ℕ) (D : X.IdealSheafData) :
    (d.obj i).IdealSheafData :=
  Nat.rec (motive := fun j => (d.obj j).IdealSheafData) (D.comap d.isoZero.hom)
    (fun j J => schemeSheafDef_9 (d.map j) (d.center j) J) i

@[simp] theorem comap_eq_of_scheme_sheaf_lem_41 {X : Scheme.{u}} (d : AuxStruct155 X) (D : X.IdealSheafData) :
    d.aux_sym_166 0 D = D.comap d.isoZero.hom := rfl

@[simp] theorem eq_of_scheme_sheaf_lem_182 {X : Scheme.{u}} (d : AuxStruct155 X) (i : ℕ)
    (D : X.IdealSheafData) :
    d.aux_sym_166 (i + 1) D = schemeSheafDef_9 (d.map i) (d.center i) (d.aux_sym_166 i D) := rfl

theorem eq_of_scheme_sheaf_lem_265 {X : Scheme.{u}} (d : AuxStruct155 X) (D : X.IdealSheafData)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.aux_sym_5934 (D :: L) i = d.aux_sym_166 i D :: d.aux_sym_5934 L i := by
  induction i with
  | zero => simp [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88]
  | succ i ih => simp [AuxStruct155.of_scheme_sheaf_lem_39, ih]

theorem eq_of_scheme_sheaf_lem_176 {X : Scheme.{u}} (d : AuxStruct155 X)
    (L₁ L₂ : List X.IdealSheafData) (i : ℕ) :
    d.aux_sym_5934 (L₁ ++ L₂) i = L₁.map (d.aux_sym_166 i) ++ d.aux_sym_5934 L₂ i := by
  induction L₁ with
  | nil => simp
  | cons D L ih => simp [AuxStruct155.eq_of_scheme_sheaf_lem_265, ih]

end AuxStruct155

namespace AuxNs3839

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
  {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}

private theorem of_scheme_sheaf_lem_149 {Y Y' : Scheme.{u}} (π : Y' ⟶ Y)
    (J : Y.IdealSheafData) (h : AuxNs5124 π J) : AuxNs5008 (schemeSheafComapDef_21 π J) := h.1

private theorem sheaf_comap_lt_lem_4 (s : AuxNs3839 p I m E) :
    ∀ i < s.length, ∀ A B : (s.obj (i + 1)).IdealSheafData,
      schemeSheafComapDef_21 (s.map i) (s.center i) ^ m * A = (s.ideal i).comap (s.map i) →
      schemeSheafComapDef_21 (s.map i) (s.center i) ^ m * B = (s.ideal i).comap (s.map i) → A = B := by
  intro i hi A B hA hB
  exact ((of_scheme_sheaf_lem_149 (s.map i) (s.center i) (s.fld_1324 i hi)).pow
    m).aux_eq_lem_5972 (hA.trans hB.symm)

theorem aux_eq_lem_14118 (s : AuxNs3839 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.schemeSheafComapDef_4 I m i = s.ideal i :=
  (s.eq_of_scheme_sheaf_lem_188 (sheaf_comap_lt_lem_4 s) i hi).1

theorem aux_eq_lem_5159 (s : AuxNs3839 p I m E) (i : ℕ) (hi : i ≤ s.length) :
    s.aux_sym_5934 E i = s.boundary i := by
  revert hi
  induction i with
  | zero =>
      intro _
      simp [AuxStruct155.comap_eq_of_scheme_sheaf_lem_88, s.boundary_zero]
  | succ j ih =>
      intro hi
      have hj : j < s.length := hi
      rw [AuxStruct155.of_scheme_sheaf_lem_39, ih (le_of_lt hj), s.fld_44 j hj]

end AuxNs3839

private theorem list_ne_zero_lem (n : ℕ) :
    ∀ s : ℕ, s ≠ 0 → List.foldr Nat.lcm 1 (List.range' s n) ≠ 0 := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
      intro s hs
      have hr : List.range' s (n + 1) 1 = s :: List.range' (s + 1) n 1 := rfl
      rw [hr, List.foldr_cons]
      exact Nat.lcm_ne_zero hs (ih (s + 1) (by omega))

theorem aux_le_lem_7100 (m : ℕ) : 1 ≤ auxDef_11915 m := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m ≤ 1 := by omega
    exact le_of_eq (aux_eq_lem_9464 h1).symm
  · have hl : listDef_53 m ≠ 0 := by
      rw [list_eq_lem_38]
      exact list_ne_zero_lem m 1 one_ne_zero
    have hm : m - 1 ≠ 0 := by omega
    have aux_sym_8036 : auxDef_11915 m ≠ 0 := by
      rw [aux_eq_lem_12268 h]
      exact Nat.mul_ne_zero hm hl
    omega

namespace AuxNs1396

def sheafDef_21 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)) :
    (s.obj s.length).IdealSheafData :=
  haveI := hft
  schemeSheafDef_39 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult

theorem aux_lem_24933 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535)) :
    sheafDef_21 S s hft =
      haveI := hft
      schemeSheafDef_39 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult :=
  rfl

abbrev sheafListDef_14 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) : Type (u + 1) :=
  AuxNs4161 (s.proj s.length ≫ S.aux_sym_535) (sheafDef_21 S s hft) (auxDef_11915 S.mult)
    (extra ++ (s.boundary s.length).drop keep)

private theorem eq_of_sheaf_list_lem_33 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    sheafListDef_14 S s hft extra keep = (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs274 :=
  rfl

theorem eq_of_sheaf_list_lem_3 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).aux_sym_535 = s.proj s.length ≫ S.aux_sym_535 :=
  AuxNs3509.eq_of_sheaf_list_lem_12 S s hft extra keep

theorem eq_of_sheaf_list_lem_25 (S : AuxNs6492.{u})
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).ideal = sheafDef_21 S s hft :=
  rfl

theorem aux_le_lem_3601 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary) :
    ∀ x : ↥(s.obj s.length), aux_sym_9990 (s.ideal s.length) x ≤ (S.mult : ℕ∞) := by
  have h := h_step_14244.aux_le_lem_2157 S hV hO s.auxDef_2183 s.length
    (le_of_eq (AuxNs3839.aux_eq_lem_10399 s).symm)
  intro x
  exact h x

theorem aux_lem_19252 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (aux_sym_8036 : (aux_sym_2398 (s.ideal s.length) S.mult).Nonempty) :
    SheafStruct (s.ideal s.length) S.mult :=
  ⟨(iff_of_sheaf_lem_2 _ _).2 (aux_le_lem_3601 h_step_14244 S hV hO s), aux_sym_8036⟩

theorem of_sheaf_list_lem_13 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).auxDef_7325 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h := hVc.smooth
    rwa [AuxNs3509.eq_of_sheaf_list_lem_12 S s hft extra keep] at h
  have h_step_15081 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) := hft
  have key : ∀ y : ↥(s.obj s.length),
      aux_sym_9990 (sheafDef_21 S s hft) y ≤ ((auxDef_11915 S.mult : ℕ) : ℕ∞) := by
    by_cases hempty : aux_sym_2398 (s.ideal s.length) S.mult = ∅
    · have h_step_44906 : sheafDef_21 S s hft = ⊤ :=
        eq_of_scheme_sheaf_lem_146 S.base (s.proj s.length ≫ S.aux_sym_535)
          (s.ideal s.length) hm hempty
      intro y
      rw [h_step_44906, sheaf_eq_zero_lem]
      exact zero_le
    · have aux_sym_8036 : (aux_sym_2398 (s.ideal s.length) S.mult).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hempty
      have hmax : SheafStruct (s.ideal s.length) S.mult :=
        aux_lem_19252 h_step_14244 S hV hO s aux_sym_8036
      have htune := h_step_14244.fld_2868.aux_sym_3536 S.base (s.obj s.length)
        (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult hm hmax
        (auxDef_11915 S.mult) (aux_le_lem_7100 S.mult)
      have heq : sheafDef_21 S s hft =
          schemeSheafFinsetDef_3 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
            (auxDef_11915 S.mult) :=
        eq_of_scheme_sheaf_lem_143 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
      intro y
      rw [heq]
      exact (iff_of_sheaf_lem_2 _ _).1 htune.2 y
  intro x
  rw [eq_of_sheaf_list_lem_25 S s hft extra keep, AuxNs3509.eq_of_sheaf_list_lem_9 S s hft extra keep]
  exact key x

private theorem sheaf_eq_of_scheme_lem_9 {X : Scheme.{u}} (n : ℕ) :
    (⊤ : X.IdealSheafData) ^ n = ⊤ := by
  have h1 : (1 : X.IdealSheafData) = ⊤ := by simp
  rw [← h1, one_pow]

theorem of_sheaf_list_lem_41 (h_step_14244 : AuxNs2545.{u}) (S : AuxNs6492.{u}) (hV : S.AuxNs91)
    (hm : 1 ≤ S.mult) (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91) :
    (AuxNs3509.sheafListDef_2 S s hft extra keep).auxDef_9185 hVc.fld_2769 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h := hVc.smooth
    rwa [AuxNs3509.eq_of_sheaf_list_lem_12 S s hft extra keep] at h
  have h_step_15081 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) := hft
  have key : AuxNs2537 S.base (s.proj s.length ≫ S.aux_sym_535) (sheafDef_21 S s hft)
      (auxDef_11915 S.mult) := by
    rcases Nat.lt_or_ge S.mult 2 with hlt | aux_sym_1561
    · have h1 : auxDef_11915 S.mult = 1 := aux_eq_lem_9464 (by omega)
      rw [h1]
      exact of_sheaf_lem_15 S.base (s.proj s.length ≫ S.aux_sym_535) (sheafDef_21 S s hft)
    · rcases Set.eq_empty_or_nonempty (aux_sym_2398 (s.ideal s.length) S.mult) with hempty | aux_sym_8036
      · have htop : sheafDef_21 S s hft = ⊤ :=
          eq_of_scheme_sheaf_lem_146 S.base (s.proj s.length ≫ S.aux_sym_535)
            (s.ideal s.length) hm hempty
        rw [htop]
        refine of_sheaf_lem_11 S.base (s.proj s.length ≫ S.aux_sym_535) ?_
        intro i _
        rw [sheaf_eq_of_scheme_lem_9]
        exact le_top
      · have hmax : SheafStruct (s.ideal s.length) S.mult :=
          aux_lem_19252 h_step_14244 S hV hO s aux_sym_8036
        have aux_sym_4200 : auxDef_11915 S.mult = (S.mult - 1) * listDef_53 S.mult := aux_eq_lem_12268 aux_sym_1561
        have h_step_21241 := h_step_14244.fld_2868.aux_sym_1294
        unfold AuxNs6572.schemeSheafDef_12 at h_step_21241
        have h_step_44833 := h_step_21241 S.base (s.obj s.length) (s.proj s.length ≫ S.aux_sym_535)
          (s.ideal s.length) S.mult hm hmax (S.mult - 1) le_rfl
        have h_step_10179 : sheafDef_21 S s hft =
            schemeSheafFinsetDef_3 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
              ((S.mult - 1) * listDef_53 S.mult) := by
          rw [← aux_sym_4200]
          exact eq_of_scheme_sheaf_lem_143 S.base (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
        refine of_sheaf_lem_11 S.base (s.proj s.length ≫ S.aux_sym_535) ?_
        intro i hi
        rw [aux_sym_4200] at hi
        rw [h_step_10179, aux_sym_4200]
        exact h_step_44833 i hi
  exact key

theorem eq_zero_of_sheaf_list_lem (h_step_14244 : AuxNs2545.{u}) (P : ℕ → Prop) (j : ℕ)
    (A B : AuxNs588.{u}) (hspec : AuxNs6162 P j A B)
    (S : AuxNs6492.{u}) (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hP : P (AuxNs3509.sheafListDef_2 S s hft extra keep).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hempty : aux_sym_2398 (s.ideal s.length) S.mult = ∅) :
    (A (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71.length = 0 := by
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h := hVc.smooth
    rwa [AuxNs3509.eq_of_sheaf_list_lem_12 S s hft extra keep] at h
  have h_step_15081 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) := hft
  have h_step_44906 : sheafDef_21 S s hft = ⊤ :=
    eq_of_scheme_sheaf_lem_146 S.base (s.proj s.length ≫ S.aux_sym_535)
      (s.ideal s.length) hm hempty
  have h_step_13812 : j < (AuxNs3509.sheafListDef_2 S s hft extra keep).boundary.length := by
    rw [AuxNs3509.eq_of_sheaf_list_lem S s hft extra keep]
    exact hj
  have h1 : (AuxNs3509.sheafListDef_2 S s hft extra keep).ideal = ⊤ := by
    rw [eq_of_sheaf_list_lem_25 S s hft extra keep]
    exact h_step_44906
  have hcs : aux_sym_2398 (AuxNs3509.sheafListDef_2 S s hft extra keep).ideal
      (AuxNs3509.sheafListDef_2 S s hft extra keep).mult = ∅ := by
    rw [h1, AuxNs3509.eq_of_sheaf_list_lem_9 S s hft extra keep]
    exact sheaf_eq_lem_8 _ (aux_le_lem_7100 S.mult)
  exact hspec.fld_2097 _ hVc hP
    (of_sheaf_list_lem_13 h_step_14244 S hV hm hO s hft extra keep hVc)
    (of_sheaf_list_lem_41 h_step_14244 S hV hm hO s hft extra keep hVc) h_step_13812 hcs

private theorem le_of_scheme_sheaf_lem_29 (h_step_14244 : AuxNs2545.{u}) {k : Type u}
    [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : AuxStruct155 X} (aux_sym_1068 : d.AuxNs5738 p I m E)
    (D : X.IdealSheafData) (hD : aux_sym_2398 I m ∩ (D.support : Set ↥X) = ∅) :
    ∀ i, i ≤ d.length →
      aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m ∩ ((d.aux_sym_166 i D).support : Set ↥(d.obj i)) = ∅ := by
  intro i
  induction i with
  | zero =>
      intro _
      have hsupp : ((D.comap d.isoZero.hom).support : Set ↥(d.obj 0)) =
          ⇑d.isoZero.hom ⁻¹' (D.support : Set ↥X) := by
        rw [Scheme.IdealSheafData.support_comap]; rfl
      rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, AuxStruct155.comap_eq_of_scheme_sheaf_lem_41, comap_eq_of_scheme_sheaf_lem_106,
        hsupp, ← Set.preimage_inter, hD, Set.preimage_empty]
  | succ i ih =>
      intro hi
      have hilt : i < d.length := hi
      have h_step_38333 := ih (le_of_lt hilt)
      apply Set.eq_empty_of_subset_empty
      rintro x ⟨hx1, hx2⟩
      have heq := AuxStruct155.comap_of_scheme_sheaf_lem_29 d I m i (aux_sym_1068.aux_sym_1817 i hilt)
      have hsub := h_step_14244.h_step_4648 (d.map i) (d.center i) (d.fld_1324 i hilt)
        (d.schemeSheafComapDef_4 I m i) (d.schemeSheafComapDef_4 I m (i + 1)) m heq (aux_sym_1068.fld_1330 i hilt)
      rw [AuxStruct155.eq_of_scheme_sheaf_lem_182] at hx2
      have hmem : ⇑(d.map i) x ∈
          aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m ∩ ((d.aux_sym_166 i D).support : Set ↥(d.obj i)) :=
        ⟨hsub hx1,
          subset_of_scheme_sheaf_lem_28 (d.map i) (d.center i) (d.aux_sym_166 i D) hx2⟩
      rw [h_step_38333] at hmem
      simp at hmem

private theorem of_scheme_sheaf_lem_160 (h_step_14244 : AuxNs2545.{u}) {k : Type u} [Field k]
    {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {L₁ L₃ : List X.IdealSheafData} (L₂ : List X.IdealSheafData) {d : AuxStruct155 X}
    (aux_sym_1068 : d.AuxNs5738 p I m (L₁ ++ L₃))
    (hsep : ∀ D ∈ L₂, aux_sym_2398 I m ∩ (D.support : Set ↥X) = ∅) :
    d.AuxNs5738 p I m (L₂ ++ L₃) := by
  refine ⟨aux_sym_1068.aux_sym_1817, aux_sym_1068.fld_1330, aux_sym_1068.aux_sym_4760, ?_⟩
  intro i hi
  have h1 := aux_sym_1068.aux_sym_2162 i hi
  rw [AuxStruct155.eq_of_scheme_sheaf_lem_176] at h1
  rw [AuxStruct155.eq_of_scheme_sheaf_lem_176]
  refine AuxNs3933.of_sheaf_list_lem_6 (AuxNs3933.of_sheaf_list_lem_42 h1) ?_
  intro D hD
  obtain ⟨aux_sym_1531, hD0, h_step_22825⟩ := List.mem_map.mp hD
  subst h_step_22825
  have hdis := le_of_scheme_sheaf_lem_29 h_step_14244 aux_sym_1068 aux_sym_1531 (hsep aux_sym_1531 hD0) i (le_of_lt hi)
  apply Set.eq_empty_of_subset_empty
  rintro x ⟨hx1, hx2⟩
  have hx3 : x ∈ aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m := aux_sym_1068.fld_1330 i hi hx2
  have hmem : x ∈ aux_sym_2398 (d.schemeSheafComapDef_4 I m i) m ∩
      ((d.aux_sym_166 i aux_sym_1531).support : Set ↥(d.obj i)) := ⟨hx3, hx1⟩
  rw [hdis] at hmem
  simp at hmem

private theorem of_scheme_sheaf_lem_116 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) (d : AuxStruct155 X) (hd : d.length = 0) :
    d.AuxNs5738 p I m E := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals intro i hi
  all_goals rw [hd] at hi
  all_goals exact absurd hi (Nat.not_lt_zero i)

private theorem le_of_scheme_sheaf_lem_50 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {J : X.IdealSheafData} {n : ℕ}
    {E : List X.IdealSheafData} (t : AuxNs4161 p J n E)
    (I : X.IdealSheafData) (m n' : ℕ) (hlen : t.toAuxStruct71.length = 0)
    (hempty : aux_sym_2398 I m = ∅) (aux_sym_5952 : J = ⊤) (hn1 : 1 ≤ n') :
    ∀ i ≤ t.toAuxStruct71.length,
      aux_sym_2398 ((AuxStruct155.auxDef_8343 t.toAuxStruct71).schemeSheafComapDef_4 I m i) m =
        aux_sym_2398 (t.ideal i) n' := by
  have h_step_34145 : aux_sym_2398 J n' = ∅ := by
    rw [aux_sym_5952]
    exact sheaf_eq_lem_8 n' hn1
  intro i hi
  rw [hlen, Nat.le_zero] at hi
  subst hi
  have h1 : aux_sym_2398 ((AuxStruct155.auxDef_8343 t.toAuxStruct71).schemeSheafComapDef_4 I m 0) m = ∅ := by
    rw [AuxStruct155.comap_eq_of_scheme_sheaf_lem_220, comap_eq_of_scheme_sheaf_lem_106, hempty, Set.preimage_empty]
  have h2 : aux_sym_2398 (t.ideal 0) n' = ∅ := by
    rw [t.aux_sym_3230, comap_eq_of_scheme_sheaf_lem_106, h_step_34145, Set.preimage_empty]
  exact h1.trans h2.symm

private theorem le_of_scheme_sheaf_lem_102 (h_step_14244 : AuxNs2545.{u}) {k : Type u} [Field k]
    [CharZero k] [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m : ℕ) (hm : 1 ≤ m) (hmax : SheafStruct I m)
    (L₁ L₂ L₃ E₀ : List X.IdealSheafData) (h_step_35869 : L₂ ++ L₃ = E₀)
    (hsep : ∀ D ∈ L₂, aux_sym_2398 I m ∩ (D.support : Set ↥X) = ∅)
    (t : AuxNs4161 p (schemeSheafDef_39 k p I m) (auxDef_11915 m) (L₁ ++ L₃)) :
    ∃ h_step_15528 : (AuxStruct155.auxDef_8343 t.toAuxStruct71).AuxNs5738 p I m E₀,
      ∀ i ≤ t.toAuxStruct71.length,
        aux_sym_2398 ((AuxStruct155.auxDef_8343 t.toAuxStruct71).schemeSheafComapDef_4 I m i) m =
          aux_sym_2398 (t.ideal i) (auxDef_11915 m) := by
  subst h_step_35869
  have h_step_34214 := h_step_14244.fld_2868.aux_sym_7664 k X p I m hm hmax (L₁ ++ L₃)
    (AuxStruct155.auxDef_8343 t.toAuxStruct71)
  have h_step_27894 : (AuxStruct155.auxDef_8343 t.toAuxStruct71).AuxNs5738 p (schemeSheafDef_39 k p I m) (auxDef_11915 m)
      (L₁ ++ L₃) := (AuxNs3839.aux_decl_829 t).of_scheme_sheaf_lem_259
  have h_step_26226 : (AuxStruct155.auxDef_8343 t.toAuxStruct71).AuxNs5738 p I m (L₁ ++ L₃) := h_step_34214.1.mpr h_step_27894
  refine ⟨of_scheme_sheaf_lem_160 h_step_14244 L₂ h_step_26226 hsep, ?_⟩
  intro i hi
  have h2 := h_step_34214.2.1 h_step_26226 i (by rw [AuxStruct155.aux_eq_lem_3588]; exact hi)
  have h3 : (AuxStruct155.auxDef_8343 t.toAuxStruct71).schemeSheafComapDef_4 (schemeSheafDef_39 k p I m) (auxDef_11915 m) i =
      t.ideal i :=
    AuxNs3839.eq_of_scheme_sheaf_lem_193 (AuxNs3839.aux_decl_829 t) i
      (by rw [AuxNs3839.aux_eq_lem_11218]; exact hi)
  exact h2.symm.trans (congrArg (fun Z => aux_sym_2398 Z (auxDef_11915 m)) h3)

theorem of_sheaf_lem_4 (h_step_14244 : AuxNs2545.{u}) (hinv : SchemeSheafListStruct6.{u})
    (T : AuxNs6492.{u}) (P : ℕ → Prop) (A : ℕ → AuxNs588.{u})
    (B : AuxNs588.{u}) (j : ℕ) (hspec : AuxNs6162 P j (A j) B)
    (rc : (S' : AuxNs6492.{u}) → S'.dim ≤ T.dim → ℕ → S'.AuxNs274)
    (hrc : ∀ (S' : AuxNs6492.{u}) (h : S'.dim ≤ T.dim) (i : ℕ), rc S' h i = A i S')
    (S : AuxNs6492.{u}) (hV : S.AuxNs91) (hm : 1 ≤ S.mult)
    (hO : ∀ x : ↥S.scheme, aux_sym_9990 S.ideal x ≤ (S.mult : ℕ∞))
    (s : AuxNs3839 S.aux_sym_535 S.ideal S.mult S.boundary)
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535))
    (hdim : (AuxNs3509.sheafListDef_2 S s hft extra keep).dim ≤ T.dim)
    (hP : P (AuxNs3509.sheafListDef_2 S s hft extra keep).dim)
    (hVc : (AuxNs3509.sheafListDef_2 S s hft extra keep).AuxNs91)
    (hj : j < (extra ++ (s.boundary s.length).drop keep).length)
    (hsep : ∀ D ∈ (s.boundary s.length).take keep,
      aux_sym_2398 (s.ideal s.length) S.mult ∩ (D.support : Set ↥(s.obj s.length)) = ∅) :
    ∃ aux_sym_1068 :
        (AuxStruct155.auxDef_8343
            (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71).AuxNs5738
          (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult (s.boundary s.length),
      AuxNs2495.sheafDef_19 hinv T rc S s extra keep j =
          s.auxDef_279
            ((AuxStruct155.auxDef_8343
                (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71).schemeSheafListDef_44
              (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult
              (s.boundary s.length) aux_sym_1068) hinv ∧
        ∀ i ≤ (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71.length,
          aux_sym_2398
              ((AuxStruct155.auxDef_8343
                  (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71).schemeSheafComapDef_4
                (s.ideal s.length) S.mult i) S.mult =
            aux_sym_2398 ((A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).ideal i)
              (auxDef_11915 S.mult) := by
  have h_step_36362 : AuxNs2495.sheafDef_19 hinv T rc S s extra keep j =
      AuxNs2495.auxDef_511 hinv s
        (AuxStruct155.auxDef_8343 (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71) := by
    rw [AuxNs3509.of_sheaf_list_lem_56 hinv T rc S s extra keep j hft hdim,
      hrc (AuxNs3509.sheafListDef_2 S s hft extra keep) hdim j]
  have := hV.charZero
  have : IsNoetherianRing S.base := inferInstance
  have aux_sym_4595 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.aux_sym_535) := by
    have h := hVc.smooth
    rwa [AuxNs3509.eq_of_sheaf_list_lem_12 S s hft extra keep] at h
  have h_step_15081 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.aux_sym_535) := hft
  by_cases hempty : aux_sym_2398 (s.ideal s.length) S.mult = ∅
  · have hlen : (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71.length = 0 :=
      eq_zero_of_sheaf_list_lem h_step_14244 P j (A j) B hspec S hV hm hO s hft extra keep hP hVc hj hempty
    have h_step_47075 : (AuxNs3509.sheafListDef_2 S s hft extra keep).ideal = ⊤ := by
      rw [eq_of_sheaf_list_lem_25 S s hft extra keep]
      exact eq_of_scheme_sheaf_lem_146 S.base (s.proj s.length ≫ S.aux_sym_535)
        (s.ideal s.length) hm hempty
    have aux_sym_1068 : (AuxStruct155.auxDef_8343
        (A j (AuxNs3509.sheafListDef_2 S s hft extra keep)).toAuxStruct71).AuxNs5738
        (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length) S.mult (s.boundary s.length) :=
      of_scheme_sheaf_lem_116 (s.proj s.length ≫ S.aux_sym_535) (s.ideal s.length)
        S.mult (s.boundary s.length) _ ((AuxStruct155.aux_eq_lem_3588 _).trans hlen)
    exact ⟨aux_sym_1068, h_step_36362.trans (AuxNs3509.aux_lem_20430 hinv s _ aux_sym_1068),
      le_of_scheme_sheaf_lem_50
        (A j (AuxNs3509.sheafListDef_2 S s hft extra keep))
        (s.ideal s.length) S.mult (auxDef_11915 S.mult) hlen hempty h_step_47075
        (aux_le_lem_7100 S.mult)⟩
  · have aux_sym_8036 : (aux_sym_2398 (s.ideal s.length) S.mult).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hmax : SheafStruct (s.ideal s.length) S.mult :=
      aux_lem_19252 h_step_14244 S hV hO s aux_sym_8036
    obtain ⟨aux_sym_1068, hcos⟩ := le_of_scheme_sheaf_lem_102 h_step_14244 (s.proj s.length ≫ S.aux_sym_535)
      (s.ideal s.length) S.mult hm hmax extra ((s.boundary s.length).take keep)
      ((s.boundary s.length).drop keep) (s.boundary s.length)
      (List.take_append_drop keep (s.boundary s.length)) hsep
      (A j (AuxNs3509.sheafListDef_2 S s hft extra keep))
    exact ⟨aux_sym_1068, h_step_36362.trans (AuxNs3509.aux_lem_20430 hinv s _ aux_sym_1068), hcos⟩

end AuxNs1396

end AuxNs6572

end
