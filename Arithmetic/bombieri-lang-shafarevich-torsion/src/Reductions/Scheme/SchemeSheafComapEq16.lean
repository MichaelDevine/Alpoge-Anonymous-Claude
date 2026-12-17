import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeEq3
import Reductions.Scheme.SchemeSheafList10
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

noncomputable section

namespace AuxNs6572

namespace AuxNs4672

private theorem eq_of_scheme_lem_399 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (x : ↥A) :
    (f ≫ g).base x = g.base (f.base x) := by
  simp

private theorem eq_of_scheme_lem_393 {A B C : Scheme.{u}} (h : A = B) (h' : B = C)
    (x : ↥A) : (eqToHom h').base ((eqToHom h).base x) = (eqToHom (h.trans h')).base x := by
  subst h
  subst h'
  simp

private theorem eq_of_scheme_lem_487 {A : Scheme.{u}} (h : A = A) (x : ↥A) :
    (eqToHom h).base x = x := by
  simp

private theorem eq_of_scheme_lem_490 {A B : Scheme.{u}} (e : A ≅ B) (x : ↥A) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem mem_of_scheme_lem_3 {X : Scheme.{u}} (d : AuxStruct155 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a))
    (hz : z ∈ (d.center a).support) : (eqToHom h).base z ∈ (d.center b).support := by
  subst hab
  simpa using hz

private theorem eq_of_scheme_lem_226 {X : Scheme.{u}} (d : AuxStruct155 X) {a b : ℕ}
    (hab : a = b) (h : d.obj a = d.obj b) (z : ↥(d.obj a)) :
    (d.proj b).base ((eqToHom h).base z) = (d.proj a).base z := by
  subst hab
  simp

section AuxNs1782

private def schemeDef_261 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X) (t' : AuxStruct155 Y)
    (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1) :
    (j : ℕ) → j ≤ t'.auxDef_203.length → (t'.auxDef_203.auxDef_136 j ⟶ t.auxDef_203.auxDef_136 j)
  | 0, _ =>
      eqToHom (t'.aux_eq_lem_8245 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.aux_eq_lem_8245 0).symm
  | 1, _ => eqToHom (t'.aux_eq_lem_8245 1) ≫ q ≫ eqToHom (t.aux_eq_lem_8245 1).symm
  | (_ + 2), h => absurd h (by rw [AuxStruct155.aux_eq_lem_6695, ht']; omega)

private theorem eq_of_scheme_lem_104 {X Y : Scheme.{u}} (t : AuxStruct155 X) (t' : AuxStruct155 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) : t'.auxDef_203.length = t.auxDef_203.length := by
  rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_eq_lem_6695, ht', ht]

private theorem lt_of_scheme_lem_15 {X Y : Scheme.{u}} (t : AuxStruct155 X) (t' : AuxStruct155 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ j : ℕ, j < t'.auxDef_203.length → j < t.auxDef_203.length := by
  intro j hj
  rw [eq_of_scheme_lem_104 t t' ht ht'] at hj
  exact hj

private theorem lt_of_scheme_lem_26 {Y : Scheme.{u}} (t' : AuxStruct155 Y)
    (h_step_41072 : t'.length = 1) : ∀ j : ℕ, j < t'.auxDef_203.length → j < j + 1 :=
  fun j _ => Nat.lt_succ_self j

private theorem le_of_scheme_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (t' : AuxStruct155 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j ≤ t'.auxDef_203.length),
      IsPullback (schemeDef_261 g t t' ht' q j hj) (t'.auxDef_203.aux_sym_535 j) (t.auxDef_203.aux_sym_535 j) g := by
  have hlen : t'.auxDef_203.length = 1 := by rw [AuxStruct155.aux_eq_lem_6695, ht']
  have aux_sym_6647 : IsPullback (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) t'.isoZero.hom
      t.isoZero.hom g := by
    have hsq : CommSq t'.isoZero.hom (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) g t.isoZero.hom := by
      constructor
      simp
    exact (IsPullback.of_horiz_isIso hsq).flip
  have h_step_52723 : t'.auxDef_203.aux_sym_535 0 = t'.isoZero.hom := by
    rw [AuxStruct155.aux_eq_lem_9420, AuxStruct155.aux_eq_lem_45]
  have hs0 : t.auxDef_203.aux_sym_535 0 = t.isoZero.hom := by
    rw [AuxStruct155.aux_eq_lem_9420, AuxStruct155.aux_eq_lem_45]
  have h_step_28023 : t'.auxDef_203.aux_sym_535 1 = t'.map 0 ≫ t'.isoZero.hom := by
    rw [AuxStruct155.aux_eq_lem_9420]
    show t'.proj (0 + 1) = t'.map 0 ≫ t'.isoZero.hom
    rw [AuxStruct155.aux_sym_4439, AuxStruct155.aux_eq_lem_45]
  have hs1 : t.auxDef_203.aux_sym_535 1 = t.map 0 ≫ t.isoZero.hom := by
    rw [AuxStruct155.aux_eq_lem_9420]
    show t.proj (0 + 1) = t.map 0 ≫ t.isoZero.hom
    rw [AuxStruct155.aux_sym_4439, AuxStruct155.aux_eq_lem_45]
  intro j hj
  have hj1 : j = 0 ∨ j = 1 := by omega
  rcases hj1 with rfl | rfl
  · have aux_sym_5060 : schemeDef_261 g t t' ht' q 0 hj = t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
      (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
          eqToHom (t.aux_eq_lem_8245 0).symm)).trans
        (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    rw [aux_sym_5060, hs0, h_step_52723]
    exact aux_sym_6647
  · have aux_sym_5060 : schemeDef_261 g t t' ht' q 1 hj = q :=
      (Category.id_comp (q ≫ eqToHom (t.aux_eq_lem_8245 1).symm)).trans (Category.comp_id q)
    rw [aux_sym_5060, hs1, h_step_28023]
    exact hq.paste_vert aux_sym_6647

private theorem lt_of_scheme_lem_21 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (t' : AuxStruct155 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.auxDef_203.length),
      t'.auxDef_203.aux_sym_1013 j ≫ schemeDef_261 g t t' ht' q j (le_of_lt hj) =
        schemeDef_261 g t t' ht' q (j + 1) hj ≫
          t.auxDef_203.aux_decl_44 (le_of_lt (lt_of_scheme_lem_26 t' ht' j hj)) := by
  intro j hj
  have hlen : t'.auxDef_203.length = t'.length := t'.aux_eq_lem_6695
  have hj0 : j = 0 := by omega
  subst hj0
  have h1 : t'.auxDef_203.aux_sym_1013 0 = t'.map 0 := t'.aux_eq_lem_15066 0
  have h2 : t.auxDef_203.aux_decl_44 (le_of_lt (lt_of_scheme_lem_26 t' ht' 0 hj)) = t.map 0 :=
    (t.auxDef_203.aux_eq_lem_9810 0).symm.trans (t.aux_eq_lem_15066 0)
  rw [h1, h2]
  show t'.map 0 ≫ (𝟙 (t'.obj 0) ≫ (t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫ 𝟙 (t.obj 0)) =
    (𝟙 (t'.obj 1) ≫ q ≫ 𝟙 (t.obj 1)) ≫ t.map 0
  simp only [Category.id_comp, Category.comp_id]
  exact hq.w.symm

private theorem comap_lt_of_scheme_lem_3 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (t' : AuxStruct155 Y) (_ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (aux_sym_4296 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv)) :
    ∀ (j : ℕ) (hj : j < t'.auxDef_203.length),
      t'.auxDef_203.center j = (t.auxDef_203.center j).comap (schemeDef_261 g t t' ht' q j (le_of_lt hj)) := by
  have hlen : t'.auxDef_203.length = 1 := by rw [AuxStruct155.aux_eq_lem_6695, ht']
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have aux_sym_5060 : schemeDef_261 g t t' ht' q 0 (le_of_lt hj) =
      t'.isoZero.hom ≫ g ≫ t.isoZero.inv :=
    (Category.id_comp ((t'.isoZero.hom ≫ g ≫ t.isoZero.inv) ≫
        eqToHom (t.aux_eq_lem_8245 0).symm)).trans
      (Category.comp_id (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
  rw [aux_sym_5060, AuxStruct155.aux_eq_lem_7835, AuxStruct155.aux_eq_lem_7835]
  exact aux_sym_4296

private theorem lt_of_scheme_lem_20 {Y : Scheme.{u}} (t' : AuxStruct155 Y)
    (ht' : t'.length = 1) (aux_sym_8036 : t'.center 0 ≠ ⊤) :
    ∀ j : ℕ, j < t'.auxDef_203.length → t'.auxDef_203.center j ≠ ⊤ := by
  have hlen : t'.auxDef_203.length = 1 := by rw [AuxStruct155.aux_eq_lem_6695, ht']
  intro j hj
  rw [hlen] at hj
  have hj0 : j = 0 := by omega
  subst hj0
  rw [AuxStruct155.aux_eq_lem_7835]
  exact aux_sym_8036

private theorem lt_of_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (t' : AuxStruct155 Y) (ht : t.length = 1) (ht' : t'.length = 1) :
    ∀ i : ℕ, i < t.auxDef_203.length → (∀ j : ℕ, j < t'.auxDef_203.length → j ≠ i) →
      ∀ z : ↥(t.auxDef_203.auxDef_136 i), z ∈ (t.auxDef_203.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.auxDef_203.aux_sym_535 i).base z := by
  have hlen : t.auxDef_203.length = 1 := t.aux_eq_lem_6695.trans ht
  have hlen' : t'.auxDef_203.length = 1 := t'.aux_eq_lem_6695.trans ht'
  intro i hi h_step_43945
  have aux_sym_8999 : i = 0 := by omega
  have h0 : (0 : ℕ) < t'.auxDef_203.length := by omega
  exact absurd aux_sym_8999.symm (h_step_43945 0 h0)

def schemeComapDef_7 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X) (t' : AuxStruct155 Y)
    (ht : t.length = 1) (ht' : t'.length = 1) (q : t'.obj 1 ⟶ t.obj 1)
    (hq : IsPullback q (t'.map 0) (t.map 0) (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (aux_sym_4296 : t'.center 0 = (t.center 0).comap (t'.isoZero.hom ≫ g ≫ t.isoZero.inv))
    (aux_sym_8036 : t'.center 0 ≠ ⊤) :
    AuxNs4672 g t'.auxDef_203 t.auxDef_203 where
  idx := fun j => j
  map := schemeDef_261 g t t' ht' q
  fld_128 := eq_of_scheme_lem_104 t t' ht ht'
  fld_1214 := lt_of_scheme_lem_15 t t' ht ht'
  fld_1596 := lt_of_scheme_lem_26 t' ht'
  isPullback := le_of_scheme_lem_2 g t t' ht ht' q hq
  step := lt_of_scheme_lem_21 g t t' ht ht' q hq
  fld_176 := comap_lt_of_scheme_lem_3 g t t' ht ht' q aux_sym_4296
  aux_sym_3232 := lt_of_scheme_lem_20 t' ht' aux_sym_8036
  omitted := lt_of_scheme_lem g t t' ht ht'

end AuxNs1782

theorem comap_eq_of_scheme_sheaf_lem_89 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData)
    (h_step_55447 : ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z)
    (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g) : I.comap u = ⊤ := by
  have hcomm : u ≫ π = g := by
    have h := hu.w
    rwa [Category.id_comp] at h
  have hb : ∀ y : ↥Y, π.base (u.base y) = g.base y := by
    intro y
    have h1 : (u ≫ π).base y = g.base y := by rw [hcomm]
    simpa using h1
  have hsupp : (I.comap u).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine le_antisymm ?_ bot_le
    intro y hy
    have hz : u.base y ∈ I.support := hy
    exact absurd (hb y).symm (h_step_55447 (u.base y) hz y)
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hsupp

section aux_sym_8471

private def aux_sym_8471 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X) : Prop :=
  ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
    ∀ y : ↥Y, g.base y ≠ (t.proj i).base z

private theorem of_scheme_lem_428 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : IsIso (pullback.snd (t.map i) u) := by
  have hB : AuxNs5124 (t.map i) (t.center i) := t.fld_1324 i hi
  have htop : (t.center i).comap u = ⊤ :=
    comap_eq_of_scheme_sheaf_lem_89 g (t.proj i) (t.center i) (h_step_55447 i hi) u hu
  have h_step_20001 : AuxNs5008 ((t.center i).comap u) := by
    rw [htop]
    exact sheaf_of_scheme_lem_3 Y
  obtain ⟨k, hk, -⟩ := hB.eq_of_scheme_sheaf_lem Y u h_step_20001
  have hw : k ≫ t.map i = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_step_41610 : AuxNs5008 ((t.center i).comap (pullback.snd (t.map i) u ≫ u)) := by
    have hc : (t.center i).comap (pullback.snd (t.map i) u ≫ u) =
        ((t.center i).comap u).comap (pullback.snd (t.map i) u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact aux_sym_7255 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.aux_eq_lem_244 h_step_41610 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

private noncomputable def schemeDef_178 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) : Y ⟶ t.obj (i + 1) :=
  letI := of_scheme_lem_428 g t h_step_55447 i hi u hu
  inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u

private theorem of_scheme_lem_466 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) :
    IsPullback (schemeDef_178 g t h_step_55447 i hi u hu) (𝟙 Y) (t.proj (i + 1)) g := by
  have hiso : IsIso (pullback.snd (t.map i) u) := of_scheme_lem_428 g t h_step_55447 i hi u hu
  have hsq : IsPullback (inv (pullback.snd (t.map i) u) ≫ pullback.fst (t.map i) u) (𝟙 Y)
      (t.map i) u := by
    refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd (t.map i) u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  have h_step_43124 := hsq.paste_vert hu
  simp only [Category.comp_id] at h_step_43124
  rw [AuxStruct155.aux_sym_4439]
  exact h_step_43124

private theorem of_scheme_lem_86 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X) :
    IsPullback (g ≫ t.isoZero.inv) (𝟙 Y) (t.proj 0) g := by
  have hiso : IsIso (t.proj 0) := by
    rw [t.aux_eq_lem_45]
    infer_instance
  have hsq : CommSq (𝟙 Y) (g ≫ t.isoZero.inv) g (t.proj 0) := by
    constructor
    simp [t.aux_eq_lem_45]
  exact (IsPullback.of_horiz_isIso hsq).flip

private noncomputable def schemeDef_36 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) :
    (i : ℕ) → i ≤ t.length → {u : Y ⟶ t.obj i // IsPullback u (𝟙 Y) (t.proj i) g}
  | 0, _ => ⟨g ≫ t.isoZero.inv, of_scheme_lem_86 g t⟩
  | (i + 1), h =>
      let hi : i < t.length := by omega
      let aux_sym_8356 := schemeDef_36 g t h_step_55447 i hi.le
      ⟨schemeDef_178 g t h_step_55447 i hi aux_sym_8356.1 aux_sym_8356.2, of_scheme_lem_466 g t h_step_55447 i hi aux_sym_8356.1 aux_sym_8356.2⟩

private noncomputable def schemeDef_177 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) : Y ⟶ t.obj t.length :=
  (schemeDef_36 g t h_step_55447 t.length le_rfl).1

private theorem eq_of_scheme_lem_178 {Y : Scheme.{u}} (e : AuxStruct155 Y) (he : e.length = 0) (j : ℕ)
    (hj : j ≤ e.auxDef_203.length) : e.auxDef_203.auxDef_136 j = e.obj 0 := by
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  have hj0 : j = 0 := by omega
  subst hj0
  exact e.aux_eq_lem_8245 0

private noncomputable def schemeDef_51 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.auxDef_203.length) : e.auxDef_203.auxDef_136 j ⟶ t.auxDef_203.auxDef_136 t.length :=
  eqToHom (eq_of_scheme_lem_178 e he j hj) ≫ e.isoZero.hom ≫ schemeDef_177 g t h_step_55447 ≫
    eqToHom (t.aux_eq_lem_8245 t.length).symm

private theorem eq_of_scheme_lem_217 {X : Scheme.{u}} (t : AuxStruct155 X) :
    t.length = t.auxDef_203.length := (t.aux_eq_lem_6695).symm

private theorem lt_of_scheme_lem_23 {X Y : Scheme.{u}} (t : AuxStruct155 X) (e : AuxStruct155 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.auxDef_203.length → t.length < t.auxDef_203.length := by
  intro j hj
  rw [AuxStruct155.aux_eq_lem_6695, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem lt_of_scheme_lem_4 {X Y : Scheme.{u}} (t : AuxStruct155 X) (e : AuxStruct155 Y)
    (he : e.length = 0) : ∀ j : ℕ, j < e.auxDef_203.length → t.length < t.length := by
  intro j hj
  rw [AuxStruct155.aux_eq_lem_6695, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem le_of_scheme_lem_6 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.auxDef_203.length),
      IsPullback (schemeDef_51 g t h_step_55447 e he j hj) (e.auxDef_203.aux_sym_535 j)
        (t.auxDef_203.aux_sym_535 t.length) g := by
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (schemeDef_177 g t h_step_55447) (𝟙 Y) (t.proj t.length) g :=
    (schemeDef_36 g t h_step_55447 t.length le_rfl).2
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have aux_sym_5060 : schemeDef_51 g t h_step_55447 e he 0 hj = e.isoZero.hom ≫ schemeDef_177 g t h_step_55447 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ schemeDef_177 g t h_step_55447 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ schemeDef_177 g t h_step_55447
    simp
  have hs : e.auxDef_203.aux_sym_535 0 = e.isoZero.hom :=
    (e.aux_eq_lem_9420 0).trans e.aux_eq_lem_45
  have hf : t.auxDef_203.aux_sym_535 t.length = t.proj t.length := t.aux_eq_lem_9420 t.length
  rw [aux_sym_5060, hs, hf]
  exact hcomp

private theorem lt_of_scheme_lem_3 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.auxDef_203.length),
      e.auxDef_203.aux_sym_1013 j ≫ schemeDef_51 g t h_step_55447 e he j (le_of_lt hj) =
        schemeDef_51 g t h_step_55447 e he (j + 1) hj ≫
          t.auxDef_203.aux_decl_44 (le_of_lt (lt_of_scheme_lem_4 t e he j hj)) := by
  intro j hj
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem comap_lt_of_scheme_lem_5 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X) (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.auxDef_203.length),
      e.auxDef_203.center j =
        (t.auxDef_203.center t.length).comap (schemeDef_51 g t h_step_55447 e he j (le_of_lt hj)) := by
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  intro j hj
  exact absurd hj (by omega)

private theorem lt_of_scheme_lem_19 {Y : Scheme.{u}} (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ j : ℕ, j < e.auxDef_203.length → e.auxDef_203.center j ≠ ⊤ := by
  intro j hj
  rw [AuxStruct155.aux_eq_lem_6695, he] at hj
  exact absurd hj (Nat.not_lt_zero j)

private theorem lt_of_scheme_lem_22 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (h_step_23298 : e.length = 0) :
    ∀ i : ℕ, i < t.auxDef_203.length → (∀ j : ℕ, j < e.auxDef_203.length → t.length ≠ i) →
      ∀ z : ↥(t.auxDef_203.auxDef_136 i), z ∈ (t.auxDef_203.center i).support →
        ∀ x' : ↥Y, g.base x' ≠ (t.auxDef_203.aux_sym_535 i).base z := by
  intro i hi h_step_45465 z hz x'
  have hi' : i < t.length := by
    rwa [AuxStruct155.aux_eq_lem_6695] at hi
  have hz' : z ∈ (t.center i).support := by
    rwa [AuxStruct155.aux_eq_lem_7835] at hz
  have aux_sym_8036 := h_step_55447 i hi' z hz' x'
  rwa [AuxStruct155.aux_eq_lem_9420]

noncomputable def schemeDef_273 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X)
    (h_step_55447 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z)
    (e : AuxStruct155 Y) (he : e.length = 0) :
    AuxNs4672 g e.auxDef_203 t.auxDef_203 where
  idx := fun _ => t.length
  map := schemeDef_51 g t h_step_55447 e he
  fld_128 := eq_of_scheme_lem_217 t
  fld_1214 := lt_of_scheme_lem_23 t e he
  fld_1596 := lt_of_scheme_lem_4 t e he
  isPullback := le_of_scheme_lem_6 g t h_step_55447 e he
  step := lt_of_scheme_lem_3 g t h_step_55447 e he
  fld_176 := comap_lt_of_scheme_lem_5 g t h_step_55447 e he
  aux_sym_3232 := lt_of_scheme_lem_19 e he
  omitted := lt_of_scheme_lem_22 g t h_step_55447 e he

end aux_sym_8471

section Tail

private theorem eq_of_scheme_lem_112 {X' : Scheme.{u}} (s' : AuxStruct155 X')
    (n : AuxStruct155 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.auxDef_203.length) :
    s'.auxDef_203.auxDef_136 j = (s'.auxDef_279 n).auxDef_203.auxDef_136 j := by
  rw [AuxStruct155.aux_eq_lem_6695] at hj
  rw [AuxStruct155.aux_eq_lem_8245 s' j, AuxStruct155.aux_eq_lem_8245 (s'.auxDef_279 n) j,
    AuxStruct155.aux_eq_lem_461 s' n hj]

private theorem aux_le_lem_8554 {X' : Scheme.{u}} (s' : AuxStruct155 X')
    (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0) (j : ℕ) (hj : j ≤ s'.auxDef_203.length) :
    j ≤ (s'.auxDef_279 n).auxDef_203.length := by
  rw [AuxStruct155.aux_eq_lem_6695] at hj
  rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
  omega

private noncomputable def aux_sym_8047 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) (j : ℕ) (hj : j ≤ s'.auxDef_203.length) :
    s'.auxDef_203.auxDef_136 j ⟶ s.auxDef_136 (c.idx j) :=
  eqToHom (eq_of_scheme_lem_112 s' n j hj) ≫ c.map j (aux_le_lem_8554 s' n hn j hj)

private theorem eq_of_scheme_lem_54 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) : c.idx s'.auxDef_203.length = s.length := by
  have h1 : (s'.auxDef_279 n).auxDef_203.length = s'.auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
    omega
  rw [← h1]
  exact c.fld_128

private theorem lt_of_scheme_lem_18 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ j : ℕ, j < s'.auxDef_203.length → c.idx j < s.length := by
  intro j hj
  rw [AuxStruct155.aux_eq_lem_6695] at hj
  have h : j < (s'.auxDef_279 n).auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
    omega
  exact c.fld_1214 j h

private theorem lt_of_scheme_lem_6 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ j : ℕ, j < s'.auxDef_203.length → c.idx j < c.idx (j + 1) := by
  intro j hj
  rw [AuxStruct155.aux_eq_lem_6695] at hj
  refine c.fld_1596 j ?_
  rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
  omega

private theorem eq_of_scheme_lem_158 {A B C : Scheme.{u}} (h : A = B) (h' : B = A)
    (g : A ⟶ C) : eqToHom h ≫ eqToHom h' ≫ g = g := by
  subst h
  simp

private theorem eq_of_scheme_lem_45 {X' : Scheme.{u}} (s' : AuxStruct155 X')
    (n : AuxStruct155 (s'.obj s'.length)) (j : ℕ) (hj : j ≤ s'.auxDef_203.length) :
    eqToHom (eq_of_scheme_lem_112 s' n j hj) ≫ (s'.auxDef_279 n).auxDef_203.aux_sym_535 j = s'.auxDef_203.aux_sym_535 j := by
  have hjl : j ≤ s'.length := by rwa [AuxStruct155.aux_eq_lem_6695] at hj
  have h1 : (s'.auxDef_279 n).auxDef_203.aux_sym_535 j = (s'.auxDef_279 n).proj j :=
    AuxStruct155.aux_eq_lem_9420 (s'.auxDef_279 n) j
  have h2 : s'.auxDef_203.aux_sym_535 j = s'.proj j := AuxStruct155.aux_eq_lem_9420 s' j
  rw [h1, h2, AuxStruct155.aux_eq_lem_1094 s' n hjl]
  exact eq_of_scheme_lem_158 _ _ _

private theorem le_of_scheme_lem_80 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ (j : ℕ) (hj : j ≤ s'.auxDef_203.length),
      IsPullback (aux_sym_8047 φ s' s n hn c j hj) (s'.auxDef_203.aux_sym_535 j) (s.aux_sym_535 (c.idx j)) φ := by
  intro j hj
  have hc := c.isPullback j (aux_le_lem_8554 s' n hn j hj)
  have hsq : CommSq (eqToHom (eq_of_scheme_lem_112 s' n j hj)) (s'.auxDef_203.aux_sym_535 j)
      ((s'.auxDef_279 n).auxDef_203.aux_sym_535 j) (𝟙 X') := by
    constructor
    rw [Category.comp_id]
    exact eq_of_scheme_lem_45 s' n j hj
  have hiso : IsPullback (eqToHom (eq_of_scheme_lem_112 s' n j hj)) (s'.auxDef_203.aux_sym_535 j)
      ((s'.auxDef_279 n).auxDef_203.aux_sym_535 j) (𝟙 X') := IsPullback.of_horiz_isIso hsq
  have h_step_43124 := hiso.paste_horiz hc
  rw [Category.id_comp] at h_step_43124
  exact h_step_43124

private theorem eq_of_scheme_lem_218 {A B A' B' : Scheme.{u}} (f : A ⟶ B) (f' : A' ⟶ B')
    (hA : A = A') (hB : B = B') (h : f' = eqToHom hA.symm ≫ f ≫ eqToHom hB) :
    f ≫ eqToHom hB = eqToHom hA ≫ f' := by
  subst hA
  subst hB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h ⊢
  exact h.symm

private theorem aux_lem_12889 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ (j : ℕ) (hj : j < s'.auxDef_203.length),
      s'.auxDef_203.aux_sym_1013 j ≫ aux_sym_8047 φ s' s n hn c j (le_of_lt hj) =
        aux_sym_8047 φ s' s n hn c (j + 1) hj ≫
          s.aux_decl_44 (le_of_lt (lt_of_scheme_lem_6 φ s' s n hn c j hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [AuxStruct155.aux_eq_lem_6695] at hj
  have hjc : j < (s'.auxDef_279 n).auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
    omega
  have h_step_2030 : s'.auxDef_203.aux_sym_1013 j ≫ eqToHom (eq_of_scheme_lem_112 s' n j (le_of_lt hj)) =
      eqToHom (eq_of_scheme_lem_112 s' n (j + 1) hj) ≫ (s'.auxDef_279 n).auxDef_203.aux_sym_1013 j := by
    refine eq_of_scheme_lem_218 (s'.auxDef_203.aux_sym_1013 j) ((s'.auxDef_279 n).auxDef_203.aux_sym_1013 j)
      (eq_of_scheme_lem_112 s' n (j + 1) hj) (eq_of_scheme_lem_112 s' n j (le_of_lt hj)) ?_
    rw [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_15066]
    exact AuxStruct155.aux_lem_2166 s' n hjl
  have aux_sym_5024 : (s'.auxDef_279 n).auxDef_203.aux_sym_1013 j ≫ c.map j (aux_le_lem_8554 s' n hn j (le_of_lt hj)) =
      c.map (j + 1) (aux_le_lem_8554 s' n hn (j + 1) hj) ≫
        s.aux_decl_44 (le_of_lt (lt_of_scheme_lem_6 φ s' s n hn c j hj)) := c.step j hjc
  show s'.auxDef_203.aux_sym_1013 j ≫
      eqToHom (eq_of_scheme_lem_112 s' n j (le_of_lt hj)) ≫ c.map j (aux_le_lem_8554 s' n hn j (le_of_lt hj)) =
    (eqToHom (eq_of_scheme_lem_112 s' n (j + 1) hj) ≫ c.map (j + 1) (aux_le_lem_8554 s' n hn (j + 1) hj)) ≫
      s.aux_decl_44 (le_of_lt (lt_of_scheme_lem_6 φ s' s n hn c j hj))
  rw [← Category.assoc, h_step_2030, Category.assoc, aux_sym_5024, Category.assoc]

private theorem comap_eq_of_scheme_sheaf_lem_102 {A B : Scheme.{u}} (h : A = B) (h' : B = A)
    (I : A.IdealSheafData) : (I.comap (eqToHom h')).comap (eqToHom h) = I := by
  subst h
  simp

private theorem comap_lt_of_scheme_lem_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ (j : ℕ) (hj : j < s'.auxDef_203.length),
      s'.auxDef_203.center j = (s.center (c.idx j)).comap (aux_sym_8047 φ s' s n hn c j (le_of_lt hj)) := by
  intro j hj
  have hjl : j < s'.length := by rwa [AuxStruct155.aux_eq_lem_6695] at hj
  have hj' : j < (s'.auxDef_279 n).auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
    omega
  have hc : (s'.auxDef_279 n).auxDef_203.center j =
      (s.center (c.idx j)).comap (c.map j (aux_le_lem_8554 s' n hn j (le_of_lt hj))) :=
    c.fld_176 j hj'
  show s'.auxDef_203.center j =
      (s.center (c.idx j)).comap
        (eqToHom (eq_of_scheme_lem_112 s' n j (le_of_lt hj)) ≫ c.map j (aux_le_lem_8554 s' n hn j (le_of_lt hj)))
  rw [Scheme.IdealSheafData.comap_comp, ← hc, AuxStruct155.aux_eq_lem_7835 s' j,
    AuxStruct155.aux_eq_lem_7835 (s'.auxDef_279 n) j, AuxStruct155.comap_eq_lem_34 s' n hjl]
  exact (comap_eq_of_scheme_sheaf_lem_102 _ _ _).symm

private theorem lt_of_scheme_lem_2 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ j : ℕ, j < s'.auxDef_203.length → s'.auxDef_203.center j ≠ ⊤ := by
  intro j hj
  have hjl : j < s'.length := by rwa [AuxStruct155.aux_eq_lem_6695] at hj
  have hjc : j < (s'.auxDef_279 n).auxDef_203.length := by
    rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn]
    omega
  have aux_sym_8036 := c.aux_sym_3232 j hjc
  rw [AuxStruct155.aux_eq_lem_7835, AuxStruct155.comap_eq_lem_34 s' n hjl] at aux_sym_8036
  rw [AuxStruct155.aux_eq_lem_7835]
  intro htop
  rw [htop] at aux_sym_8036
  exact aux_sym_8036 (Scheme.IdealSheafData.comap_top _)

private theorem lt_of_scheme_lem_11 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    ∀ i : ℕ, i < s.length → (∀ j : ℕ, j < s'.auxDef_203.length → c.idx j ≠ i) →
      ∀ z : ↥(s.auxDef_136 i), z ∈ (s.center i).support →
        ∀ x' : ↥X', φ.base x' ≠ (s.aux_sym_535 i).base z := by
  intro i hi h_step_43945
  refine c.omitted i hi ?_
  intro j hj
  refine h_step_43945 j ?_
  rw [AuxStruct155.aux_eq_lem_6695, AuxStruct155.aux_lem_27339, hn] at hj
  rw [AuxStruct155.aux_eq_lem_6695]
  omega

noncomputable def schemeDef_266 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct71 X) (n : AuxStruct155 (s'.obj s'.length)) (hn : n.length = 0)
    (c : AuxNs4672 φ (s'.auxDef_279 n).auxDef_203 s) :
    AuxNs4672 φ s'.auxDef_203 s where
  idx := c.idx
  map := aux_sym_8047 φ s' s n hn c
  fld_128 := eq_of_scheme_lem_54 φ s' s n hn c
  fld_1214 := lt_of_scheme_lem_18 φ s' s n hn c
  fld_1596 := lt_of_scheme_lem_6 φ s' s n hn c
  isPullback := le_of_scheme_lem_80 φ s' s n hn c
  step := aux_lem_12889 φ s' s n hn c
  fld_176 := comap_lt_of_scheme_lem_2 φ s' s n hn c
  aux_sym_3232 := lt_of_scheme_lem_2 φ s' s n hn c
  omitted := lt_of_scheme_lem_11 φ s' s n hn c

end Tail

section Lifts

theorem of_scheme_sheaf_lem_106 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : AuxNs5124 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    IsIso (pullback.snd π u) := by
  have h_step_20001 : AuxNs5008 (I.comap u) := by
    rw [htop]
    exact sheaf_of_scheme_lem_3 Y
  obtain ⟨k, hk, -⟩ := hB.eq_of_scheme_sheaf_lem Y u h_step_20001
  have hw : k ≫ π = 𝟙 Y ≫ u := by rw [hk, Category.id_comp]
  have h_step_41610 : AuxNs5008 (I.comap (pullback.snd π u ≫ u)) := by
    have hc : I.comap (pullback.snd π u ≫ u) = (I.comap u).comap (pullback.snd π u) := by
      simp [Scheme.IdealSheafData.comap_comp]
    rw [hc, htop]
    exact aux_sym_7255 _
  refine ⟨⟨pullback.lift k (𝟙 Y) hw, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
      refine hB.aux_eq_lem_244 h_step_41610 ?_ pullback.condition
      rw [Category.assoc, hk]
    · rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp]
  · rw [pullback.lift_snd]

theorem eq_of_scheme_sheaf_lem_312 {Y T T' : Scheme.{u}} {π : T' ⟶ T}
    {I : T.IdealSheafData} (hB : AuxNs5124 π I) (u : Y ⟶ T) (htop : I.comap u = ⊤) :
    ∃ v : Y ⟶ T', IsPullback v (𝟙 Y) π u ∧ v ≫ π = u := by
  have hiso : IsIso (pullback.snd π u) := of_scheme_sheaf_lem_106 hB u htop
  refine ⟨inv (pullback.snd π u) ≫ pullback.fst π u, ?_, ?_⟩
  · refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso (pullback.snd π u)).symm ?_ ?_
    · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc, Category.id_comp]
    · simp
    · simp
  · rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

theorem eq_of_scheme_comap_lem {X Y : Scheme.{u}} (g : Y ⟶ X)
    (t : AuxStruct155 X) (i : ℕ) (hi : i < t.length) (u : Y ⟶ t.obj i)
    (hu : IsPullback u (𝟙 Y) (t.proj i) g) (htop : (t.center i).comap u = ⊤) :
    ∃ v : Y ⟶ t.obj (i + 1), IsPullback v (𝟙 Y) (t.proj (i + 1)) g ∧ v ≫ t.map i = u := by
  obtain ⟨v, aux_sym_6589, hvc⟩ := eq_of_scheme_sheaf_lem_312 (t.fld_1324 i hi) u htop
  refine ⟨v, ?_, hvc⟩
  have h_step_43124 := aux_sym_6589.paste_vert hu
  simp only [Category.comp_id] at h_step_43124
  rw [AuxStruct155.aux_sym_4439]
  exact h_step_43124

theorem le_of_scheme_comap_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i
  induction i with
  | zero =>
      intro _
      exact ⟨g ≫ t.isoZero.inv, of_scheme_lem_86 g t⟩
  | succ i ih =>
      intro hi
      have hi' : i < t.length := by omega
      obtain ⟨u, hu⟩ := ih (le_of_lt hi')
      obtain ⟨v, aux_sym_6589, -⟩ :=
        eq_of_scheme_comap_lem g t i hi' u hu (h i hi' u hu)
      exact ⟨v, aux_sym_6589⟩

theorem le_of_scheme_lem_7 {X Y : Scheme.{u}} (g : Y ⟶ X) [AlgebraicGeometry.Flat g]
    (t : AuxStruct155 X)
    (h_step_55447 : ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z) :
    ∀ i : ℕ, i ≤ t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g := by
  intro i hi
  exact ⟨(schemeDef_36 g t h_step_55447 i hi).1, (schemeDef_36 g t h_step_55447 i hi).2⟩

theorem ne_of_scheme_sheaf_lem_9 {X Y T : Scheme.{u}} (g : Y ⟶ X) (π : T ⟶ X)
    (I : T.IdealSheafData) (u : Y ⟶ T) (hu : IsPullback u (𝟙 Y) π g)
    (htop : I.comap u = ⊤) :
    ∀ z : ↥T, z ∈ I.support → ∀ y : ↥Y, g.base y ≠ π.base z := by
  intro z hz y hy
  obtain ⟨w, hw1, -⟩ := Scheme.Pullback.exists_preimage_pullback z y hy.symm
  have h5 : (hu.isoPullback.inv ≫ u).base w = (pullback.fst π g).base w :=
    congrArg (fun f : pullback π g ⟶ T => f.base w) hu.isoPullback_inv_fst
  have h4 : u.base (hu.isoPullback.inv.base w) = z :=
    ((eq_of_scheme_lem_399 hu.isoPullback.inv u w).symm.trans h5).trans hw1
  have hmem : hu.isoPullback.inv.base w ∈ (I.comap u).support :=
    Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr (by rw [h4]; exact hz)
  have hsupp : (I.comap u).support = ⊥ :=
    (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
  rw [hsupp] at hmem
  have h_step_25680 : hu.isoPullback.inv.base w ∈ ((⊥ : TopologicalSpace.Closeds ↥Y) : Set ↥Y) := hmem
  rw [TopologicalSpace.Closeds.coe_bot] at h_step_25680
  simp at h_step_25680

theorem lt_of_scheme_comap_lem_3 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h : ∀ i : ℕ, i < t.length → ∃ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g ∧
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  intro i hi
  obtain ⟨u, hu, htop⟩ := h i hi
  exact ne_of_scheme_sheaf_lem_9 g (t.proj i) (t.center i) u hu htop

theorem lt_of_scheme_comap_lem_2 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h : ∀ i : ℕ, i < t.length → ∀ u : Y ⟶ t.obj i, IsPullback u (𝟙 Y) (t.proj i) g →
      (t.center i).comap u = ⊤) :
    ∀ i : ℕ, i < t.length → ∀ z : ↥(t.obj i), z ∈ (t.center i).support →
      ∀ y : ↥Y, g.base y ≠ (t.proj i).base z := by
  refine lt_of_scheme_comap_lem_3 g t ?_
  intro i hi
  obtain ⟨u, hu⟩ := le_of_scheme_comap_lem g t h i (le_of_lt hi)
  exact ⟨u, hu, h i hi u hu⟩

end Lifts

section h_step_23290

private theorem mem_of_scheme_lem_17 {X : Scheme.{u}} (s : AuxStruct155 X)
    (n : AuxStruct155 (s.obj s.length)) :
    ∀ (i : ℕ) (z : ↥(n.obj i)), z ∈ (n.center i).support →
      ∃ z' : ↥((s.auxDef_279 n).obj (s.length + i)),
        z' ∈ ((s.auxDef_279 n).center (s.length + i)).support ∧
          ((s.auxDef_279 n).proj (s.length + i)).base z' =
            (s.proj s.length).base ((n.proj i).base z) := by
  intro i
  rcases Nat.eq_zero_or_pos i with rfl | h_step_32819
  · intro z hz
    simp only [Nat.add_zero]
    have hh : (s.auxDef_279 n).obj s.length = s.obj s.length :=
      AuxStruct155.aux_eq_lem_461 s n (le_refl s.length)
    refine ⟨(eqToHom hh.symm).base (n.isoZero.hom.base z), ?_, ?_⟩
    · rw [AuxStruct155.comap_lem_33]
      refine Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr ?_
      rw [eq_of_scheme_lem_393, eq_of_scheme_lem_487]
      refine Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr ?_
      rw [eq_of_scheme_lem_490]
      exact hz
    · rw [AuxStruct155.aux_eq_lem_1094 s n (le_refl s.length), eq_of_scheme_lem_399,
        eq_of_scheme_lem_393, eq_of_scheme_lem_487, AuxStruct155.aux_eq_lem_45]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨i - 1, by omega⟩
    intro z hz
    have hgt : s.length < s.length + (k + 1) := by omega
    have h1 : (s.auxDef_279 n).obj (s.length + (k + 1)) =
        n.obj (s.length + (k + 1) - s.length) := AuxStruct155.aux_lem_5087 s n hgt
    have hsub : s.length + (k + 1) - s.length = k + 1 := by omega
    have hobj : n.obj (k + 1) = (s.auxDef_279 n).obj (s.length + (k + 1)) := by
      rw [h1, hsub]
    refine ⟨(eqToHom hobj).base z, ?_, ?_⟩
    · rw [AuxStruct155.comap_lem_29 s n hgt]
      refine Scheme.IdealSheafData.comap_of_sheaf_lem_21.mpr ?_
      rw [eq_of_scheme_lem_393]
      exact mem_of_scheme_lem_3 n hsub.symm _ z hz
    · rw [AuxStruct155.aux_lem_6845 s n hgt, eq_of_scheme_lem_399, eq_of_scheme_lem_399,
        eq_of_scheme_lem_393, eq_of_scheme_lem_226 n hsub.symm]

private theorem of_scheme_lem_261 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct155 X) (n : AuxStruct155 (s.obj s.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (h_step_43945 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.auxDef_279 n).obj i), z ∈ ((s.auxDef_279 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.auxDef_279 n).proj i).base z) :
    aux_sym_8471 c.auxDef_109 n := by
  intro i hi z hz y h_step_42552
  obtain ⟨z', hz', hp⟩ := mem_of_scheme_lem_17 s n i z hz
  have hst : s.auxDef_203.aux_sym_535 s.auxDef_203.length = s.proj s.length :=
    AuxStruct155.aux_eq_lem_9420 s s.length
  have hw : c.auxDef_109 ≫ s.auxDef_203.aux_sym_535 s.auxDef_203.length
      = s'.auxDef_203.aux_sym_535 s'.auxDef_203.length ≫ φ := c.aux_lem_13384.w
  have h0 := congrArg (fun f : s'.auxDef_203.auxDef_136 s'.auxDef_203.length ⟶ X => f.base y) hw
  have hA := eq_of_scheme_lem_399 c.auxDef_109 (s.auxDef_203.aux_sym_535 s.auxDef_203.length) y
  have hB := eq_of_scheme_lem_399 (s'.auxDef_203.aux_sym_535 s'.auxDef_203.length) φ y
  have h1 : (s.auxDef_203.aux_sym_535 s.auxDef_203.length).base (c.auxDef_109.base y)
      = φ.base ((s'.auxDef_203.aux_sym_535 s'.auxDef_203.length).base y) :=
    hA.symm.trans (h0.trans hB)
  have h3 : (s.auxDef_203.aux_sym_535 s.auxDef_203.length).base (c.auxDef_109.base y)
      = (s.proj s.length).base (c.auxDef_109.base y) :=
    congrArg (fun f : s.obj s.length ⟶ X => f.base (c.auxDef_109.base y)) hst
  refine h_step_43945 (s.length + i) (Nat.le_add_right _ _) (by omega) z' hz'
      ((s'.auxDef_203.aux_sym_535 s'.auxDef_203.length).base y) ?_
  exact (h1.symm.trans h3).trans
    ((congrArg (fun w : ↥(s.obj s.length) => (s.proj s.length).base w) h_step_42552).trans hp.symm)

private theorem exists_of_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) :
    ∃ u : Y ⟶ t.obj t.length, IsPullback u (𝟙 Y) (t.proj t.length) g :=
  le_of_scheme_comap_lem g t
    (fun i hi u hu => comap_eq_of_scheme_sheaf_lem_89 g (t.proj i) (t.center i) (h_step_55447 i hi) u hu)
    t.length le_rfl

private noncomputable def schemeDef_203 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) : Y ⟶ t.obj t.length :=
  (exists_of_scheme_lem g t h_step_55447).choose

private theorem of_scheme_lem_210 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) :
    IsPullback (schemeDef_203 g t h_step_55447) (𝟙 Y) (t.proj t.length) g :=
  (exists_of_scheme_lem g t h_step_55447).choose_spec

private noncomputable def schemeDef_41 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0)
    (j : ℕ) (hj : j ≤ e.auxDef_203.length) : e.auxDef_203.auxDef_136 j ⟶ t.auxDef_203.auxDef_136 t.length :=
  eqToHom (eq_of_scheme_lem_178 e he j hj) ≫ e.isoZero.hom ≫ schemeDef_203 g t h_step_55447 ≫
    eqToHom (t.aux_eq_lem_8245 t.length).symm

private theorem le_of_scheme_lem_8 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j ≤ e.auxDef_203.length),
      IsPullback (schemeDef_41 g t h_step_55447 e he j hj) (e.auxDef_203.aux_sym_535 j)
        (t.auxDef_203.aux_sym_535 t.length) g := by
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  intro j hj
  have hj0 : j = 0 := by omega
  subst hj0
  have hpb : IsPullback (schemeDef_203 g t h_step_55447) (𝟙 Y) (t.proj t.length) g :=
    of_scheme_lem_210 g t h_step_55447
  have hiso : IsPullback e.isoZero.hom e.isoZero.hom (𝟙 Y) (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  have hcomp := hiso.paste_horiz hpb
  simp only [Category.id_comp] at hcomp
  have aux_sym_5060 : schemeDef_41 g t h_step_55447 e he 0 hj =
      e.isoZero.hom ≫ schemeDef_203 g t h_step_55447 := by
    show 𝟙 (e.obj 0) ≫ e.isoZero.hom ≫ schemeDef_203 g t h_step_55447 ≫ 𝟙 (t.obj t.length) =
      e.isoZero.hom ≫ schemeDef_203 g t h_step_55447
    simp
  have hs : e.auxDef_203.aux_sym_535 0 = e.isoZero.hom :=
    (e.aux_eq_lem_9420 0).trans e.aux_eq_lem_45
  have hf : t.auxDef_203.aux_sym_535 t.length = t.proj t.length := t.aux_eq_lem_9420 t.length
  rw [aux_sym_5060, hs, hf]
  exact hcomp

private theorem lt_of_scheme_lem_14 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.auxDef_203.length),
      e.auxDef_203.aux_sym_1013 j ≫ schemeDef_41 g t h_step_55447 e he j (le_of_lt hj) =
        schemeDef_41 g t h_step_55447 e he (j + 1) hj ≫
          t.auxDef_203.aux_decl_44 (le_of_lt (lt_of_scheme_lem_4 t e he j hj)) := by
  intro j hj
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  exact absurd hj (by rw [hlen]; exact Nat.not_lt_zero j)

private theorem comap_lt_of_scheme_lem {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    ∀ (j : ℕ) (hj : j < e.auxDef_203.length),
      e.auxDef_203.center j =
        (t.auxDef_203.center t.length).comap (schemeDef_41 g t h_step_55447 e he j (le_of_lt hj)) := by
  have hlen : e.auxDef_203.length = 0 := e.aux_eq_lem_6695.trans he
  intro j hj
  exact absurd hj (by omega)

private noncomputable def schemeDef_206 {X Y : Scheme.{u}} (g : Y ⟶ X) (t : AuxStruct155 X)
    (h_step_55447 : aux_sym_8471 g t) (e : AuxStruct155 Y) (he : e.length = 0) :
    AuxNs4672 g e.auxDef_203 t.auxDef_203 where
  idx := fun _ => t.length
  map := schemeDef_41 g t h_step_55447 e he
  fld_128 := eq_of_scheme_lem_217 t
  fld_1214 := lt_of_scheme_lem_23 t e he
  fld_1596 := lt_of_scheme_lem_4 t e he
  isPullback := le_of_scheme_lem_8 g t h_step_55447 e he
  step := lt_of_scheme_lem_14 g t h_step_55447 e he
  fld_176 := comap_lt_of_scheme_lem g t h_step_55447 e he
  aux_sym_3232 := lt_of_scheme_lem_19 e he
  omitted := lt_of_scheme_lem_22 g t h_step_55447 e he

theorem nonempty_of_scheme_lem_5 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct155 X) (n : AuxStruct155 (s.obj s.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (h_step_43945 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.auxDef_279 n).obj i), z ∈ ((s.auxDef_279 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.auxDef_279 n).proj i).base z) :
    Nonempty (AuxNs4672 φ s'.auxDef_203 (s.auxDef_279 n).auxDef_203) := by
  have h_step_55447 : aux_sym_8471 c.auxDef_109 n := of_scheme_lem_261 φ s' s n c h_step_43945
  have hE : (schemeDef_34 (s'.obj s'.length)).length = 0 :=
    eq_zero_of_scheme_lem_7 (s'.obj s'.length)
  have e₀ : AuxNs4672 c.auxDef_109 (schemeDef_34 (s'.obj s'.length)).auxDef_203 n.auxDef_203 :=
    schemeDef_206 c.auxDef_109 n h_step_55447 (schemeDef_34 (s'.obj s'.length)) hE
  exact ⟨schemeDef_266 φ s' (s.auxDef_279 n).auxDef_203 (schemeDef_34 (s'.obj s'.length)) hE
    (AuxNs4672.auxDef_279 s n s' (schemeDef_34 (s'.obj s'.length)) c e₀)⟩

noncomputable def schemeDef_72 {X X' : Scheme.{u}} (φ : X' ⟶ X) (s' : AuxStruct155 X')
    (s : AuxStruct155 X) (n : AuxStruct155 (s.obj s.length))
    (c : AuxNs4672 φ s'.auxDef_203 s.auxDef_203)
    (h_step_43945 : ∀ i : ℕ, s.length ≤ i → i < s.length + n.length →
      ∀ z : ↥((s.auxDef_279 n).obj i), z ∈ ((s.auxDef_279 n).center i).support →
        ∀ x' : ↥X', φ.base x' ≠ ((s.auxDef_279 n).proj i).base z) :
    AuxNs4672 φ s'.auxDef_203 (s.auxDef_279 n).auxDef_203 :=
  (nonempty_of_scheme_lem_5 φ s' s n c h_step_43945).some

end h_step_23290

end AuxNs4672

end AuxNs6572

end
