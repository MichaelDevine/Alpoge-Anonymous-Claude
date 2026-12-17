import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeComapEq
import Reductions.Scheme.SchemeSheafListDefs
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafList4
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealIff4
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxStruct155

theorem of_scheme_comap_lem_7 {X : Scheme.{u}} (d d' : AuxStruct155 X)
    (hlen : d.length = d'.length)
    (e : ∀ i : ℕ, i ≤ d.length → (d.obj i ≅ d'.obj i))
    (aux_sym_6647 : (e 0 (Nat.zero_le _)).hom ≫ d'.isoZero.hom = d.isoZero.hom)
    (aux_sym_5060 : ∀ (i : ℕ) (hi : i < d.length),
      (e (i + 1) hi).hom ≫ d'.map i = d.map i ≫ (e i hi.le).hom)
    (h_step_12407 : ∀ (i : ℕ) (hi : i < d.length),
      (d'.center i).comap (e i hi.le).hom = d.center i) :
    d.auxDef_203.AuxNs202 d'.auxDef_203 := by
  refine ⟨?_, fun i hi => e i (hi.trans_eq d.aux_eq_lem_6695), ?_, ?_, ?_⟩
  · rw [d.aux_eq_lem_6695, d'.aux_eq_lem_6695]
    exact hlen
  · rw [d'.aux_eq_lem_10791, d.aux_eq_lem_10791]
    exact aux_sym_6647
  · intro i hi
    rw [d'.aux_eq_lem_15066, d.aux_eq_lem_15066]
    exact aux_sym_5060 i (lt_of_lt_of_eq hi d.aux_eq_lem_6695)
  · intro i hi
    rw [d'.aux_eq_lem_7835, d.aux_eq_lem_7835]
    exact h_step_12407 i (lt_of_lt_of_eq hi d.aux_eq_lem_6695)

theorem of_scheme_lem_515 {X : Scheme.{u}} (s : AuxStruct71 X) :
    (auxDef_8343 s).auxDef_203.AuxNs202 s := by
  refine ⟨(aux_eq_lem_6695 (auxDef_8343 s)).trans (aux_eq_lem_3588 s), fun i _ => Iso.refl _, ?_, ?_, ?_⟩
  · have h_step_18726 : (auxDef_8343 s).auxDef_203.isoZero = s.isoZero :=
      (aux_eq_lem_10791 (auxDef_8343 s)).trans (aux_eq_lem_14280 s)
    have hz : (auxDef_8343 s).auxDef_203.isoZero.hom = s.isoZero.hom :=
      congrArg (fun e : (auxDef_8343 s).auxDef_203.auxDef_136 0 ≅ X => e.hom) h_step_18726
    exact (Category.id_comp s.isoZero.hom).trans hz.symm
  · intro i _
    have hb : (auxDef_8343 s).auxDef_203.aux_sym_1013 i = s.aux_sym_1013 i :=
      (aux_eq_lem_15066 (auxDef_8343 s) i).trans (aux_eq_lem_8336 s i)
    exact (Category.id_comp (s.aux_sym_1013 i)).trans
      ((Category.comp_id ((auxDef_8343 s).auxDef_203.aux_sym_1013 i)).trans hb).symm
  · intro i _
    have hc : (auxDef_8343 s).auxDef_203.center i = s.center i :=
      (aux_eq_lem_7835 (auxDef_8343 s) i).trans (aux_eq_lem_15711 s i)
    rw [hc]
    show (s.center i).comap (𝟙 (s.auxDef_136 i)) = s.center i
    simp

@[reducible]
def empty (X : Scheme.{u}) : AuxStruct155 X := schemeDef_34 X

@[simp]
theorem eq_zero_of_scheme_lem_2 (X : Scheme.{u}) : (empty X).length = 0 :=
  eq_zero_of_scheme_lem_7 X

@[simp]
theorem eq_of_scheme_lem_205 (X : Scheme.{u}) (i : ℕ) : (empty X).obj i = X :=
  eq_of_scheme_lem_337 X i

@[simp]
theorem eq_of_scheme_lem_480 (X : Scheme.{u}) : (empty X).isoZero = Iso.refl X :=
  eq_of_scheme_lem_84 X

theorem eq_of_scheme_lem_248 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) {j : ℕ} (h : j = s.length) :
    (s.auxDef_279 t).obj j = s.obj s.length := by
  subst h
  exact aux_eq_lem_461 s t le_rfl

theorem eq_of_scheme_lem_336 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) {i j : ℕ} (hi : 0 < i) (h : j = s.length + i) :
    (s.auxDef_279 t).obj j = t.obj i := by
  have h2 : j - s.length = i := by omega
  rw [aux_lem_5087 s t (by omega), h2]

def schemeDef_106 {X : Scheme.{u}} (s : AuxStruct155 X) (t : AuxStruct155 (s.obj s.length))
    (i j : ℕ) (h : j = s.length + i) : (s.auxDef_279 t).obj j ≅ t.obj i :=
  if hi : 0 < i then eqToIso (eq_of_scheme_lem_336 s t hi h)
  else
    eqToIso (eq_of_scheme_lem_248 s t (by omega)) ≪≫ t.isoZero.symm ≪≫
      eqToIso (congrArg (fun n => t.obj n) (show (0 : ℕ) = i by omega))

theorem of_scheme_lem_420 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) :
    (s.schemeDef_106 t 0 s.length (Nat.add_zero s.length).symm).hom ≫ t.isoZero.hom =
      eqToHom (eq_of_scheme_lem_248 s t rfl) := by
  unfold schemeDef_106
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem eq_of_scheme_lem_113 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.schemeDef_106 t i j h).hom = eqToHom (eq_of_scheme_lem_336 s t hi h) := by
  unfold schemeDef_106
  rw [dif_pos hi, eqToIso.hom]

private theorem of_scheme_lem_362 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (i j : ℕ) (h : j + 1 = s.length + (i + 1)) :
    (s.schemeDef_106 t (i + 1) (j + 1) h).hom =
      eqToHom (eq_of_scheme_lem_336 s t (Nat.succ_pos i) h) :=
  eq_of_scheme_lem_113 s t (i + 1) (j + 1) (Nat.succ_pos i) h

private theorem eq_of_scheme_lem_70 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (j : ℕ) (h : j = s.length + 0) :
    (s.schemeDef_106 t 0 j h).hom =
      eqToHom (eq_of_scheme_lem_248 s t (show j = s.length by omega)) ≫ t.isoZero.inv := by
  unfold schemeDef_106
  rw [dif_neg (Nat.lt_irrefl 0)]
  simp

private theorem eq_of_scheme_lem_24 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ}
    (hab : a = b) :
    d.map a = eqToHom (congrArg d.obj (congrArg (fun n => n + 1) hab)) ≫ d.map b ≫
      eqToHom (congrArg d.obj hab.symm) := by
  subst hab
  simp

theorem of_scheme_lem_448 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.auxDef_279 t).map j ≫ (s.schemeDef_106 t i j h).hom =
      (s.schemeDef_106 t (i + 1) (j + 1) (by omega)).hom ≫ t.map i := by
  by_cases hi : 0 < i
  · have hgt : s.length < j := by omega
    rw [eq_of_scheme_lem_113 s                  t i j hi h,
      of_scheme_lem_362 s t i                j (by omega),
      aux_lem_32554 s t hgt,
      eq_of_scheme_lem_24 t (show j -          s.length = i by omega)]
    simp
  · have aux_sym_8999 : i = 0 := by omega
    subst aux_sym_8999
    have hj : j = s.length :=   by omega
    subst hj
    rw [eq_of_scheme_lem_70                 s t s.length h,
      of_scheme_lem_362                   s t 0 s.length (by omega),
      aux_lem_3199 s                 t]
    simp

private theorem comap_eq_of_scheme_lem_25 {Z Y : Scheme.{u}} (t : AuxStruct155 Z)
    {a b : ℕ} (e : a = b) (h1 : Y = t.obj a) (h2 : Y = t.obj b) :
    (t.center a).comap (eqToHom h1) = (t.center b).comap (eqToIso h2).hom := by
  subst e
  rfl

private theorem comap_eq_of_scheme_sheaf_lem_155 {A B C : Scheme.{u}} (e : A = B)
    (f : B ⟶ C) (I : C.IdealSheafData) (e' : A = B) :
    (I.comap f).comap (eqToHom e') = I.comap (eqToHom e ≫ f) := by
  subst e
  simp

theorem comap_eq_of_scheme_lem_29 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (i j : ℕ) (h : j = s.length + i) :
    (s.auxDef_279 t).center j = (t.center i).comap (s.schemeDef_106 t i j h).hom := by
  rcases Nat.eq_zero_or_pos i with hi | hi
  · subst hi
    obtain rfl : j = s.length := by omega
    have hiso : (s.schemeDef_106 t 0 s.length h).hom =
        eqToHom (eq_of_scheme_lem_248 s t rfl) ≫ t.isoZero.inv := by
      unfold schemeDef_106
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp
    rw [comap_lem_33, hiso]
    exact comap_eq_of_scheme_sheaf_lem_155 _ _ _ _
  · have hj : s.length < j := by omega
    have hiso : s.schemeDef_106 t       i j h = eqToIso (eq_of_scheme_lem_336 s t hi h) := by
      unfold schemeDef_106
      exact dif_pos hi
    rw [comap_lem_29 s t hj, hiso]
    exact comap_eq_of_scheme_lem_25                 t (show j - s.length = i by omega) _ _

def schemeDef_218 {X' X : Scheme.{u}} (d' : AuxStruct155 X') (d : AuxStruct155 X)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i)) (i : ℕ)
    (hi : i ≤ d'.auxDef_203.length) : d'.auxDef_203.auxDef_136 i ⟶ d.auxDef_203.auxDef_136 i :=
  eqToHom (aux_eq_lem_8245 d' i) ≫ c i (hi.trans_eq (aux_eq_lem_6695 d')) ≫
    eqToHom (aux_eq_lem_8245 d i).symm

private theorem eq_of_scheme_lem_392 {X' X : Scheme.{u}} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (hlen : d'.length = d.length) : d'.auxDef_203.length = d.auxDef_203.length := by
  rw [aux_eq_lem_6695, aux_eq_lem_6695]
  exact hlen

private theorem eq_of_scheme_lem_401 {X' X : Scheme.{u}} {g : X' ⟶ X} {d' : AuxStruct155 X'}
    {d : AuxStruct155 X} (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (aux_sym_6647 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g) :
    schemeDef_218 d' d c 0 (Nat.zero_le _) ≫ d.auxDef_203.isoZero.hom = d'.auxDef_203.isoZero.hom ≫ g := by
  have hp : schemeDef_218 d' d c 0 (Nat.zero_le _) = c 0 (Nat.zero_le _) :=
    (Category.id_comp (c 0 (Nat.zero_le _) ≫ 𝟙 (d.obj 0))).trans (Category.comp_id _)
  have hz : d.auxDef_203.isoZero.hom = d.isoZero.hom :=
    congrArg (fun e : d.auxDef_203.auxDef_136 0 ≅ X => e.hom) (aux_eq_lem_10791 d)
  have hz' : d'.auxDef_203.isoZero.hom = d'.isoZero.hom :=
    congrArg (fun e : d'.auxDef_203.auxDef_136 0 ≅ X' => e.hom) (aux_eq_lem_10791 d')
  rw [hp, hz, hz']
  exact aux_sym_6647

private theorem of_scheme_lem_287 {X' X : Scheme.{u}} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (i : ℕ) (hi : i < d'.auxDef_203.length) :
    IsPullback (schemeDef_218 d' d c (i + 1) hi) (d'.auxDef_203.aux_sym_1013 i) (d.auxDef_203.aux_sym_1013 i)
      (schemeDef_218 d' d c i hi.le) := by
  have hi' : i < d'.length := hi.trans_eq (aux_eq_lem_6695 d')
  have h1 : schemeDef_218 d' d c (i + 1) hi = c (i + 1) hi' := by
    show 𝟙 (d'.obj (i + 1)) ≫ c (i + 1) hi' ≫ 𝟙 (d.obj (i + 1)) = c (i + 1) hi'
    rw [Category.id_comp, Category.comp_id]
  have h2 : schemeDef_218 d' d c i hi.le = c i hi'.le := by
    show 𝟙 (d'.obj i) ≫ c i hi'.le ≫ 𝟙 (d.obj i) = c i hi'.le
    rw [Category.id_comp, Category.comp_id]
  rw [h1, h2, aux_eq_lem_15066, aux_eq_lem_15066]
  exact hpb i hi'

private theorem comap_eq_of_scheme_sheaf_lem_79 {A A' B B' : Scheme.{u}} (e1 : A = A') (e2 : B = B')
    (f : A' ⟶ B') (I : B.IdealSheafData) (I' : B'.IdealSheafData)
    (J : A.IdealSheafData) (J' : A'.IdealSheafData)
    (hI : HEq I I') (aux_sym_5952 : HEq J J') (h : J' = I'.comap f) :
    J = I.comap (eqToHom e1 ≫ f ≫ eqToHom e2.symm) := by
  subst e1
  subst e2
  have hI2 : I = I' := eq_of_heq hI
  have hJ2 : J = J' := eq_of_heq aux_sym_5952
  rw [hI2, hJ2, h]
  simp

private theorem comap_eq_of_scheme_lem_18 {X' X : Scheme.{u}} {d' : AuxStruct155 X'} {d : AuxStruct155 X}
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le))
    (i : ℕ) (hi : i < d'.auxDef_203.length) :
    d'.auxDef_203.center i = (d.auxDef_203.center i).comap (schemeDef_218 d' d c i hi.le) := by
  have h1 : i < d'.length := lt_of_lt_of_eq hi (aux_eq_lem_6695 d')
  have key := comap_eq_of_scheme_sheaf_lem_79 (aux_eq_lem_8245 d' i) (aux_eq_lem_8245 d i) (c i h1.le)
    (d.auxDef_203.center i) (d.center i) (d'.auxDef_203.center i) (d'.center i)
    (heq_of_eq (aux_eq_lem_7835 d i)) (heq_of_eq (aux_eq_lem_7835 d' i)) (hc i h1)
  exact key

def schemeDef_24 {X' X : Scheme.{u}} (g : X' ⟶ X) (d' : AuxStruct155 X')
    (d : AuxStruct155 X) (hlen : d'.length = d.length)
    (c : ∀ i : ℕ, i ≤ d'.length → (d'.obj i ⟶ d.obj i))
    (aux_sym_6647 : c 0 (Nat.zero_le _) ≫ d.isoZero.hom = d'.isoZero.hom ≫ g)
    (hpb : ∀ (i : ℕ) (hi : i < d'.length),
      IsPullback (c (i + 1) hi) (d'.map i) (d.map i) (c i hi.le))
    (hc : ∀ (i : ℕ) (hi : i < d'.length), d'.center i = (d.center i).comap (c i hi.le)) :
    AuxNs3524 g d'.auxDef_203 d.auxDef_203 where
  comp := schemeDef_218 d' d c
  comp_zero := eq_of_scheme_lem_401 c aux_sym_6647
  pullback := of_scheme_lem_287 c hpb
  length_eq := eq_of_scheme_lem_392 hlen
  center_eq := comap_eq_of_scheme_lem_18 c hc

end AuxStruct155

namespace AuxNs3524

def auxDef_109 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (D : AuxNs3524 g t s) : t.auxDef_136 t.length ⟶ s.auxDef_136 s.length :=
  D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.auxDef_136 n) D.length_eq)

theorem eq_of_scheme_lem_501 {X' X : Scheme.{u}} {g : X' ⟶ X} {t : AuxStruct71 X'} {s : AuxStruct71 X}
    (D : AuxNs3524 g t s) :
    D.auxDef_109 = D.comp t.length le_rfl ≫ eqToHom (congrArg (fun n => s.auxDef_136 n) D.length_eq) :=
  rfl

end AuxNs3524

namespace AuxStruct155

def schemeDef_209 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i : ℕ) (hi : i ≤ (s'.auxDef_279 t').length) :
    (s'.auxDef_279 t').obj i ⟶ (s.auxDef_279 t).obj i :=
  have hlen : s'.length = s.length :=
    (aux_eq_lem_6695 s').symm.trans (D.length_eq.trans (aux_eq_lem_6695 s))
  have aux_sym_3241 : i ≤ s'.length + t'.length := hi
  if h : i ≤ s'.length then
    eqToHom (aux_eq_lem_461 s' t' h) ≫ eqToHom (aux_eq_lem_8245 s' i).symm ≫
      D.comp i (h.trans_eq (aux_eq_lem_6695 s').symm) ≫ eqToHom (aux_eq_lem_8245 s i) ≫
        eqToHom (aux_eq_lem_461 s t (show i ≤ s.length by omega)).symm
  else
    (s'.schemeDef_106 t' (i - s'.length) i (by omega)).hom ≫
      eqToHom (aux_eq_lem_8245 t' (i - s'.length)).symm ≫
        D'.comp (i - s'.length)
            ((show i - s'.length ≤ t'.length by omega).trans_eq (aux_eq_lem_6695 t').symm) ≫
          eqToHom (aux_eq_lem_8245 t (i - s'.length)) ≫
            (s.schemeDef_106 t (i - s'.length) i (by omega)).inv

theorem eq_of_scheme_lem_252 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    (s'.auxDef_279 t').length = (s.auxDef_279 t).length := by
  have h1 : s'.length = s.length :=
    (aux_eq_lem_6695 s').symm.trans (D.length_eq.trans (aux_eq_lem_6695 s))
  have h2 : t'.length = t.length :=
    (aux_eq_lem_6695 t').symm.trans (D'.length_eq.trans (aux_eq_lem_6695 t))
  show s'.length + t'.length = s.length + t.length
  omega

private theorem of_scheme_lem_405 {P Q Q' R R' S X' X : Scheme.{u}}
    (a₁ : P = Q) (a₂ : Q = Q') (a₃ : R' = R) (a₄ : R = S) (a₅ : S = R)
    (u : Q' ⟶ R') (h_step_48251 : R ⟶ X) (h_step_33879 : R' ⟶ X) (h_step_9381 : Q ⟶ X') (h_step_16922 : Q' ⟶ X')
    (g : X' ⟶ X) (h1 : HEq h_step_33879 h_step_48251) (h2 : HEq h_step_16922 h_step_9381)
    (key : u ≫ h_step_33879 = h_step_16922 ≫ g) :
    (eqToHom a₁ ≫ eqToHom a₂ ≫ u ≫ eqToHom a₃ ≫ eqToHom a₄) ≫ eqToHom a₅ ≫ h_step_48251 =
      (eqToHom a₁ ≫ h_step_9381) ≫ g := by
  subst a₄
  subst a₃
  subst a₂
  subst a₁
  have e1 : h_step_33879 = h_step_48251 := eq_of_heq h1
  have e2 : h_step_16922 = h_step_9381 := eq_of_heq h2
  subst e1
  subst e2
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact key

private theorem of_scheme_lem_114 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    schemeDef_209 g s t s' t' D D' 0 (Nat.zero_le _) ≫ (s.auxDef_279 t).isoZero.hom =
      (s'.auxDef_279 t').isoZero.hom ≫ g := by
  rw [aux_eq_lem_4964 s t, aux_eq_lem_4964 s' t']
  refine of_scheme_lem_405 (aux_eq_lem_461 s' t' (Nat.zero_le _))
    (aux_eq_lem_8245 s' 0).symm (aux_eq_lem_8245 s 0) (aux_eq_lem_461 s t (Nat.zero_le _)).symm
    (aux_eq_lem_13217 s t) (D.comp 0 (Nat.zero_le _)) s.isoZero.hom s.auxDef_203.isoZero.hom
    s'.isoZero.hom s'.auxDef_203.isoZero.hom g ?_ ?_ D.comp_zero
  · exact heq_of_eq (congrArg (fun e : s.auxDef_203.auxDef_136 0 ≅ X => e.hom) (aux_eq_lem_10791 s))
  · exact heq_of_eq (congrArg (fun e : s'.auxDef_203.auxDef_136 0 ≅ X' => e.hom) (aux_eq_lem_10791 s'))

private theorem of_scheme_lem_427 {aux_sym_6463 aux_sym_8820 aux_sym_2453 aux_sym_10208 aux_sym_5800 aux_sym_7894 aux_sym_5393 aux_sym_924 : Scheme.{u}}
    {fst : aux_sym_6463 ⟶ aux_sym_8820} {snd : aux_sym_6463 ⟶ aux_sym_2453} {f : aux_sym_8820 ⟶ aux_sym_10208} {gg : aux_sym_2453 ⟶ aux_sym_10208}
    (h : IsPullback fst snd f gg)
    (aux_sym_2418 : aux_sym_6463 ≅ aux_sym_5800) (eA : aux_sym_8820 ≅ aux_sym_7894) (eB : aux_sym_2453 ≅ aux_sym_5393) (aux_sym_2158 : aux_sym_10208 ≅ aux_sym_924)
    {h_step_45401 : aux_sym_5800 ⟶ aux_sym_7894} {h_step_34040 : aux_sym_5800 ⟶ aux_sym_5393} {f' : aux_sym_7894 ⟶ aux_sym_924} {h_step_17185 : aux_sym_5393 ⟶ aux_sym_924}
    (h1 : h_step_45401 = aux_sym_2418.inv ≫ fst ≫ eA.hom) (h2 : h_step_34040 = aux_sym_2418.inv ≫ snd ≫ eB.hom)
    (h3 : f' = eA.inv ≫ f ≫ aux_sym_2158.hom) (h4 : h_step_17185 = eB.inv ≫ gg ≫ aux_sym_2158.hom) :
    IsPullback h_step_45401 h_step_34040 f' h_step_17185 := by
  subst h1
  subst h2
  subst h3
  subst h4
  refine h.of_iso aux_sym_2418 eA eB aux_sym_2158 ?_ ?_ ?_ ?_ <;> simp

private theorem of_scheme_lem_472 {aux_sym_6463 aux_sym_8820 aux_sym_2453 aux_sym_10208 aux_sym_5800 aux_sym_7894 aux_sym_5393 aux_sym_924 : Scheme.{u}}
    {fst : aux_sym_6463 ⟶ aux_sym_8820} {snd : aux_sym_6463 ⟶ aux_sym_2453} {f : aux_sym_8820 ⟶ aux_sym_10208} {gg : aux_sym_2453 ⟶ aux_sym_10208}
    (h : IsPullback fst snd f gg)
    (aux_sym_2 : aux_sym_5800 = aux_sym_6463) (ex : aux_sym_8820 = aux_sym_7894) (aux_sym_5223 : aux_sym_2453 = aux_sym_5393) (aux_sym_3994 : aux_sym_10208 = aux_sym_924)
    {h_step_45401 : aux_sym_5800 ⟶ aux_sym_7894} {h_step_34040 : aux_sym_5800 ⟶ aux_sym_5393} {f' : aux_sym_7894 ⟶ aux_sym_924} {h_step_17185 : aux_sym_5393 ⟶ aux_sym_924}
    (h1 : h_step_45401 = eqToHom aux_sym_2 ≫ fst ≫ eqToHom ex)
    (h2 : h_step_34040 = eqToHom aux_sym_2 ≫ snd ≫ eqToHom aux_sym_5223)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ eqToHom aux_sym_3994)
    (h4 : h_step_17185 = eqToHom aux_sym_5223.symm ≫ gg ≫ eqToHom aux_sym_3994) :
    IsPullback h_step_45401 h_step_34040 f' h_step_17185 := by
  subst aux_sym_2
  subst ex
  subst aux_sym_5223
  subst aux_sym_3994
  subst h1
  subst h2
  subst h3
  subst h4
  simpa using h

private theorem of_scheme_lem_485 {aux_sym_6463 aux_sym_8820 aux_sym_2453 aux_sym_10208 aux_sym_5800 aux_sym_7894 aux_sym_5393 aux_sym_924 : Scheme.{u}}
    {fst : aux_sym_6463 ⟶ aux_sym_8820} {snd : aux_sym_6463 ⟶ aux_sym_2453} {f : aux_sym_8820 ⟶ aux_sym_10208} {gg : aux_sym_2453 ⟶ aux_sym_10208}
    (h : IsPullback fst snd f gg)
    (aux_sym_2 : aux_sym_5800 = aux_sym_6463) (ex : aux_sym_8820 = aux_sym_7894) (aux_sym_5223 : aux_sym_2453 ≅ aux_sym_5393) (aux_sym_3994 : aux_sym_10208 ≅ aux_sym_924)
    {h_step_45401 : aux_sym_5800 ⟶ aux_sym_7894} {h_step_34040 : aux_sym_5800 ⟶ aux_sym_5393} {f' : aux_sym_7894 ⟶ aux_sym_924} {h_step_17185 : aux_sym_5393 ⟶ aux_sym_924}
    (h1 : h_step_45401 = eqToHom aux_sym_2 ≫ fst ≫ eqToHom ex)
    (h2 : h_step_34040 = eqToHom aux_sym_2 ≫ snd ≫ aux_sym_5223.hom)
    (h3 : f' = eqToHom ex.symm ≫ f ≫ aux_sym_3994.hom)
    (h4 : h_step_17185 = aux_sym_5223.inv ≫ gg ≫ aux_sym_3994.hom) :
    IsPullback h_step_45401 h_step_34040 f' h_step_17185 := by
  subst aux_sym_2
  subst ex
  subst h1
  subst h2
  subst h3
  subst h4
  refine of_scheme_lem_427 h (Iso.refl _) (Iso.refl _) aux_sym_5223 aux_sym_3994 ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · simp

private theorem eq_of_scheme_lem_172 {A B aux_sym_6736 h_step_7118 aux_sym_7689 h_step_17537 C aux_sym_4596 : Scheme.{u}} (f : aux_sym_6736 ⟶ aux_sym_7689)
    (a1 : A = B) (a2 : B = h_step_7118) (e1 : h_step_7118 = aux_sym_6736) (e2 : aux_sym_7689 = h_step_17537) (aux_sym_8407 : h_step_17537 = C) (aux_sym_6691 : C = aux_sym_4596)
    (c1 : A = aux_sym_6736) (c2 : aux_sym_7689 = aux_sym_4596) :
    eqToHom a1 ≫ eqToHom a2 ≫ (eqToHom e1 ≫ f ≫ eqToHom e2) ≫ eqToHom aux_sym_8407 ≫ eqToHom aux_sym_6691
      = eqToHom c1 ≫ f ≫ eqToHom c2 := by
  subst a1
  subst a2
  subst e1
  subst e2
  subst aux_sym_8407
  subst aux_sym_6691
  simp

private theorem eq_of_scheme_lem_233 {P Q aux_sym_6736 aux_sym_7689 S1 aux_sym_7370 : Scheme.{u}}
    (tm : aux_sym_6736 ⟶ aux_sym_7689) (aux_sym_7014 : S1 ≅ aux_sym_6736) (aux_sym_619 : aux_sym_7370 ≅ aux_sym_7689) (u : S1 ⟶ aux_sym_7370)
    (hz : u ≫ aux_sym_619.hom = aux_sym_7014.hom ≫ tm)
    (c1 : aux_sym_6736 = P) (c2 : aux_sym_7689 = Q) (lhs : P ⟶ Q)
    (hl : lhs = eqToHom c1.symm ≫ tm ≫ eqToHom c2) :
    lhs = (aux_sym_7014 ≪≫ eqToIso c1).inv ≫ u ≫ (aux_sym_619 ≪≫ eqToIso c2).hom := by
  subst c1
  subst c2
  subst hl
  simp only [Iso.trans_inv, Iso.trans_hom, eqToIso.inv, eqToIso.hom, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  rw [hz]
  simp

private theorem of_scheme_lem_135 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : AuxStruct155 Y'}
    {d : AuxStruct155 Y} (E : AuxNs3524 gg d'.auxDef_203 d.auxDef_203) (i : ℕ)
    (hi : i < d'.auxDef_203.length) (h1 : i + 1 ≤ d'.auxDef_203.length) (h2 : i ≤ d'.auxDef_203.length) :
    IsPullback ((E.comp (i + 1) h1 : d'.obj (i + 1) ⟶ d.obj (i + 1))) (d'.map i) (d.map i)
      ((E.comp i h2 : d'.obj i ⟶ d.obj i)) := by
  rw [← aux_eq_lem_15066 d' i, ← aux_eq_lem_15066 d i]
  exact E.pullback i hi

private theorem of_scheme_lem_372 {Y' Y : Scheme.{u}} {gg : Y' ⟶ Y} {d' : AuxStruct155 Y'}
    {d : AuxStruct155 Y} (E : AuxNs3524 gg d'.auxDef_203 d.auxDef_203)
    (hi : 0 < d'.auxDef_203.length) (h1 : 1 ≤ d'.auxDef_203.length) (h2 : 0 ≤ d'.auxDef_203.length) :
    IsPullback ((E.comp 1 h1 : d'.obj 1 ⟶ d.obj 1)) (d'.map 0) (d.map 0)
      ((E.comp 0 h2 : d'.obj 0 ⟶ d.obj 0)) :=
  of_scheme_lem_135 E 0 hi h1 h2

private theorem eq_of_scheme_lem_358 {Y : Scheme.{u}} (d : AuxStruct155 Y) {a b : ℕ} (hab : a = b)
    {A B : Scheme.{u}} (e1 : A = d.obj (a + 1)) (e2 : d.obj a = B)
    (f1 : A = d.obj (b + 1)) (f2 : d.obj b = B) :
    eqToHom e1 ≫ d.map a ≫ eqToHom e2 = eqToHom f1 ≫ d.map b ≫ eqToHom f2 := by
  subst hab
  rfl

private theorem eq_of_scheme_lem_154 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : AuxStruct71 X'}
    {v : AuxStruct71 X} (D : AuxNs3524 g u v) {a b : ℕ} (hab : a = b)
    (ha : a ≤ u.length) (hb : b ≤ u.length)
    {A A2 aux_sym_7296 B : Scheme.{u}} (e1 : A = A2) (e2 : A2 = u.auxDef_136 a) (aux_sym_7858 : v.auxDef_136 a = aux_sym_7296) (aux_sym_755 : aux_sym_7296 = B)
    (f1 : A = u.auxDef_136 b) (f2 : v.auxDef_136 b = B) :
    eqToHom e1 ≫ eqToHom e2 ≫ D.comp a ha ≫ eqToHom aux_sym_7858 ≫ eqToHom aux_sym_755
      = eqToHom f1 ≫ D.comp b hb ≫ eqToHom f2 := by
  subst hab
  subst e1
  subst e2
  subst aux_sym_7858
  subst aux_sym_755
  simp

private theorem eq_of_scheme_lem_123 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (i j : ℕ) (hi : 0 < i) (h : j = s.length + i) :
    (s.schemeDef_106 t i j h).inv = eqToHom (eq_of_scheme_lem_336 s t hi h).symm := by
  unfold schemeDef_106
  rw [dif_pos hi, eqToIso.inv]

private theorem eq_of_scheme_lem_512 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (j : ℕ) (hj : j = s.length)
    (f1 : (s.auxDef_279 t).obj (j + 1) = t.obj 1) (f2 : s.obj s.length = (s.auxDef_279 t).obj j) :
    (s.auxDef_279 t).map j = eqToHom f1 ≫ t.map 0 ≫ t.isoZero.hom ≫ eqToHom f2 := by
  subst hj
  exact aux_lem_3199 s t

private theorem eq_of_scheme_lem_467 {A B C : Scheme.{u}} {u : A ⟶ B} {p p' : B ⟶ C}
    {q q' : A ⟶ C} (h : u ≫ p = q) (hp : p = p') (hq : q = q') : u ≫ p' = q' := by
  subst hp
  subst hq
  exact h

private theorem eq_of_scheme_lem_225 {X' X : Scheme.{u}} {g : X' ⟶ X} {u : AuxStruct71 X'}
    {v : AuxStruct71 X} (D : AuxNs3524 g u v) (a : ℕ) (ha : a ≤ u.length)
    (h : a = u.length) :
    D.comp a ha = eqToHom (congrArg u.auxDef_136 h) ≫ D.auxDef_109 ≫
      eqToHom (congrArg v.auxDef_136 (h.trans D.length_eq)).symm := by
  subst h
  rw [AuxNs3524.eq_of_scheme_lem_501]
  simp

private theorem of_scheme_lem_456 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i : ℕ) (hi : i ≤ (s'.auxDef_279 t').length) (h : i ≤ s'.length) (h2 : i ≤ s.length)
    (h3 : i ≤ s'.auxDef_203.length) :
    schemeDef_209 g s t s' t' D D' i hi =
      eqToHom (aux_eq_lem_461 s' t' h) ≫ eqToHom (aux_eq_lem_8245 s' i).symm ≫
        D.comp i h3 ≫ eqToHom (aux_eq_lem_8245 s i) ≫ eqToHom (aux_eq_lem_461 s t h2).symm := by
  unfold schemeDef_209
  exact dif_pos h

private theorem of_scheme_lem_248 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i a : ℕ) (hi : i ≤ (s'.auxDef_279 t').length) (h : ¬ i ≤ s'.length)
    (ha : i - s'.length = a) (aux_sym_3516 : i = s'.length + a) (pf2 : a ≤ t'.auxDef_203.length)
    (h_step_52150 : i = s.length + a) :
    schemeDef_209 g s t s' t' D D' i hi =
      (s'.schemeDef_106 t' a i aux_sym_3516).hom ≫ eqToHom (aux_eq_lem_8245 t' a).symm ≫
        D'.comp a pf2 ≫ eqToHom (aux_eq_lem_8245 t a) ≫ (s.schemeDef_106 t a i h_step_52150).inv := by
  subst ha
  unfold schemeDef_209
  exact dif_neg h

private theorem of_scheme_lem_365 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i : ℕ) (hi : i < (s'.auxDef_279 t').length) :
    IsPullback (schemeDef_209 g s t s' t' D D' (i + 1) hi) ((s'.auxDef_279 t').map i)
      ((s.auxDef_279 t).map i) (schemeDef_209 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (aux_eq_lem_6695 s').symm.trans (D.length_eq.trans (aux_eq_lem_6695 s))
  have h_step_20847 : t'.length = t.length :=
    (aux_eq_lem_6695 t').symm.trans (D'.length_eq.trans (aux_eq_lem_6695 t))
  have aux_sym_8119 : s'.auxDef_203.length = s'.length := aux_eq_lem_6695 s'
  have aux_sym_3877 : t'.auxDef_203.length = t'.length := aux_eq_lem_6695 t'
  have hlt : i < s'.length + t'.length := hi
  rcases lt_trichotomy i s'.length with hc | hc | hc
  · have hiS : i < s.length := by omega
    have h_step_9762 : i + 1 ≤ s'.length := hc
    have h_step_6345 : i + 1 ≤ s.length := by omega
    have h_step_34619 : i ≤ s'.length := hc.le
    have h_step_52549 : i ≤ s.length := by omega
    have h_step_48771 : i + 1 ≤ s'.auxDef_203.length := by omega
    have h_step_18343 : i ≤ s'.auxDef_203.length := by omega
    have hlt' : i < s'.auxDef_203.length := by omega
    have hpb := of_scheme_lem_135            D i hlt' h_step_48771 h_step_18343
    refine of_scheme_lem_472                 hpb (aux_eq_lem_461 s' t' h_step_9762)
      (aux_eq_lem_461 s t h_step_6345).symm   (aux_eq_lem_461 s' t' h_step_34619).symm
      (aux_eq_lem_461 s t h_step_52549).symm   ?_ ?_ ?_ ?_
    · rw [of_scheme_lem_456 g s t s'         t' D D' (i + 1) hi h_step_9762 h_step_6345 h_step_48771]
      exact eq_of_scheme_lem_154 D (rfl         : i + 1 = i + 1) h_step_48771 h_step_48771 _ _ _ _ _ _
    · exact aux_lem_2166 s' t' hc
    · exact aux_lem_2166 s t hiS
    · rw [of_scheme_lem_456 g s t s'         t' D D' i hi.le h_step_34619 h_step_52549 h_step_18343]
      exact eq_of_scheme_lem_154 D (rfl         : i = i) h_step_18343 h_step_18343 _ _ _ _ _ _
  · have aux_sym_9449 : 0 < t'.length := by omega
    have aux_sym_10764 : ¬ (i + 1 ≤ s'.length) := by omega
    have aux_sym_4153 : i + 1 - s'.length = 1 := by omega
    have aux_sym_537 : i + 1 = s'.length + 1 := by omega
    have aux_sym_7176 : i + 1 = s.length + 1 := by omega
    have h_step_79 : (1 : ℕ) ≤ t'.auxDef_203.length := by omega
    have h_step_44196 : (0 : ℕ) ≤ t'.auxDef_203.length := Nat.zero_le _
    have h_step_53248 : (0 : ℕ) < t'.auxDef_203.length := by omega
    have h_step_7185 : i ≤ s'.auxDef_203.length := by omega
    have h_step_46516 : i ≤ s.length := by   omega
    have hpb := of_scheme_lem_372                 D' h_step_53248 h_step_79 h_step_44196
    have h_step_16013 : t.auxDef_203.isoZero.hom = t.isoZero.hom :=
      congrArg (fun e : t.auxDef_203.auxDef_136 0 ≅ s.obj s.length => e.hom) (aux_eq_lem_10791 t)
    have h_step_16666 : t'.auxDef_203.isoZero.hom = t'.isoZero.hom :=
      congrArg (fun e : t'.auxDef_203.auxDef_136 0 ≅ s'.obj s'.length => e.hom) (aux_eq_lem_10791 t')
    have hz : D'.comp 0 h_step_44196 ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.auxDef_109 :=
      eq_of_scheme_lem_467 D'.comp_zero              h_step_16013 (congrArg (fun x => x ≫ D.auxDef_109) h_step_16666)
    have hcomp : D.comp i h_step_7185
        = eqToHom (congrArg s'.auxDef_203.auxDef_136 (hc.trans aux_sym_8119.symm)) ≫ D.auxDef_109 ≫
          eqToHom (congrArg s.auxDef_203.auxDef_136 ((hc.trans aux_sym_8119.symm).trans D.length_eq)).symm :=
      eq_of_scheme_lem_225 D i h_step_7185               (hc.trans aux_sym_8119.symm)
    refine of_scheme_lem_485                      hpb
      (eq_of_scheme_lem_336 s' t' Nat.one_pos        aux_sym_537)
      (eq_of_scheme_lem_336 s t Nat.one_pos          aux_sym_7176).symm
      (t'.isoZero ≪≫ eqToIso (eq_of_scheme_lem_248   s' t' hc).symm)
      (t.isoZero ≪≫ eqToIso (eq_of_scheme_lem_248    s t (hc.trans hlen)).symm) ?_ ?_ ?_ ?_
    · rw [of_scheme_lem_248 g s t                 s' t' D D' (i + 1) 1 hi aux_sym_10764 aux_sym_4153 aux_sym_537 h_step_79 aux_sym_7176,
        eq_of_scheme_lem_113 s'                      t' 1 (i + 1) Nat.one_pos aux_sym_537,
        eq_of_scheme_lem_123 s                       t 1 (i + 1) Nat.one_pos aux_sym_7176]
      exact eq_of_scheme_lem_154 D' (rfl             : (1 : ℕ) = 1) h_step_79 h_step_79 _ _ _ _ _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact eq_of_scheme_lem_512 s'                  t' i hc _ _
    · rw [Iso.trans_hom, eqToIso.hom]
      exact eq_of_scheme_lem_512 s                   t i (hc.trans hlen) _ _
    · have hl : schemeDef_209 g s t s'        t' D D' i hi.le =
          eqToHom (eq_of_scheme_lem_248              s' t' hc) ≫ D.auxDef_109 ≫
            eqToHom (eq_of_scheme_lem_248            s t (hc.trans hlen)).symm := by
        rw [of_scheme_lem_456 g s t s'            t' D D' i hi.le hc.le h_step_46516 h_step_7185, hcomp]
        exact eq_of_scheme_lem_172 D.auxDef_109         _ _ _ _ _ _ _ _
      exact eq_of_scheme_lem_233 D.auxDef_109           t'.isoZero t.isoZero (D'.comp 0 h_step_44196) hz
        (eq_of_scheme_lem_248 s' t'                  hc).symm (eq_of_scheme_lem_248 s t (hc.trans hlen)).symm _ hl
  · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = s'.length + (a + 1) := ⟨i - s'.length - 1, by omega⟩
    have h_step_33970 : s'.length < s'.length + (a + 1) := by omega
    have h_step_21344 : s.length < s'.length + (a + 1) := by omega
    have aux_sym_8036 : ¬ (s'.length + (a + 1) ≤ s'.length) := by omega
    have hne1 : ¬ (s'.length + (a + 1) + 1 ≤ s'.length) := by omega
    have hA : s'.length + (a + 1) - s'.length = a + 1 := by omega
    have hA2 : s'.length + (a + 1) + 1 - s'.length = a + 1 + 1 := by omega
    have hB : s'.length + (a + 1) - s.length = a + 1 := by omega
    have h_step_54708 : s'.length + (a + 1) = s'.length + (a + 1) := rfl
    have h_step_46935 : s'.length + (a + 1) + 1 = s'.length + (a + 1 + 1) := by omega
    have h_step_13167 : s'.length + (a + 1) = s.length + (a + 1) := by omega
    have h_step_47124 : s'.length + (a + 1) + 1 = s.length + (a + 1 + 1) := by omega
    have pfT : a + 1 ≤ t'.auxDef_203.length := by omega
    have h_step_38581 : a + 1 + 1 ≤ t'.auxDef_203.length := by omega
    have halt : a + 1 < t'.auxDef_203.length := by omega
    have hpb := of_scheme_lem_135 D' (a + 1) halt h_step_38581 pfT
    refine of_scheme_lem_472 hpb
      (eq_of_scheme_lem_336 s' t' (Nat.succ_pos (a + 1)) h_step_46935)
      (eq_of_scheme_lem_336 s t (Nat.succ_pos (a + 1)) h_step_47124).symm
      (eq_of_scheme_lem_336 s' t' (Nat.succ_pos a) h_step_54708).symm
      (eq_of_scheme_lem_336 s t (Nat.succ_pos a) h_step_13167).symm ?_ ?_ ?_ ?_
    · rw [of_scheme_lem_248 g s t s' t' D D' (s'.length + (a + 1) + 1) (a + 1 + 1) hi hne1
          hA2 h_step_46935 h_step_38581 h_step_47124,
        eq_of_scheme_lem_113 s' t' (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_step_46935,
        eq_of_scheme_lem_123 s t (a + 1 + 1) (s'.length + (a + 1) + 1)
          (Nat.succ_pos (a + 1)) h_step_47124]
      exact eq_of_scheme_lem_154 D' (rfl : a + 1 + 1 = a + 1 + 1) h_step_38581 h_step_38581 _ _ _ _ _ _
    · rw [aux_lem_32554 s' t' h_step_33970]
      exact eq_of_scheme_lem_358 t' hA _ _ _ _
    · rw [aux_lem_32554 s t h_step_21344]
      exact eq_of_scheme_lem_358 t hB _ _ _ _
    · rw [of_scheme_lem_248 g s t s' t' D D' (s'.length + (a + 1)) (a + 1) hi.le aux_sym_8036 hA h_step_54708
          pfT h_step_13167,
        eq_of_scheme_lem_113 s' t' (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_step_54708,
        eq_of_scheme_lem_123 s t (a + 1) (s'.length + (a + 1)) (Nat.succ_pos a) h_step_13167]
      exact eq_of_scheme_lem_154 D' (rfl : a + 1 = a + 1) pfT pfT _ _ _ _ _ _

private theorem of_scheme_lem_22 {A A₁ A₂ B₂ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (aux_sym_8407 : B₂ = B₁) (aux_sym_6691 : B₁ = B)
    (a : A = A₂) (b : B₂ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom aux_sym_8407 ≫ eqToHom aux_sym_6691 =
      eqToHom a ≫ c ≫ eqToHom b := by
  subst a1
  subst a2
  subst aux_sym_8407
  subst aux_sym_6691
  simp

private theorem of_scheme_lem_380 {A A₁ A₂ B₂ B₃ B₁ B : Scheme.{u}}
    (a1 : A = A₁) (a2 : A₁ = A₂) (aux_sym_8407 : B₂ = B₁) (aux_sym_6691 : B₁ = B)
    (a : A = A₂) (aux_sym_5404 : B₂ = B₃) (aux_sym_9087 : B₃ = B) (c : A₂ ⟶ B₂) :
    eqToHom a1 ≫ eqToHom a2 ≫ c ≫ eqToHom aux_sym_8407 ≫ eqToHom aux_sym_6691 =
      eqToHom a ≫ (c ≫ eqToHom aux_sym_5404) ≫ eqToHom aux_sym_9087 := by
  subst a1
  subst a2
  subst aux_sym_8407
  subst aux_sym_6691
  subst aux_sym_5404
  simp

private theorem comap_eq_of_scheme_sheaf_lem_38 {A A₁ B B₁ : Scheme.{u}} (e1 : A = A₁) (e2 : B = B₁)
    (c : A₁ ⟶ B₁) (f : A ⟶ B) (hf : f = eqToHom e1 ≫ c ≫ eqToHom e2.symm)
    (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (aux_sym_5952 : J = K.comap c) :
    J.comap (eqToHom e1) = (K.comap (eqToHom e2)).comap f := by
  subst hf
  subst aux_sym_5952
  subst e1
  subst e2
  simp

private theorem comap_eq_of_scheme_sheaf_lem_164 {A A₁ B B₁ : Scheme.{u}} (u : A ⟶ A₁) (β : B ≅ B₁)
    (c : A₁ ⟶ B₁) (J : A₁.IdealSheafData) (K : B₁.IdealSheafData) (aux_sym_5952 : J = K.comap c)
    (p1 : A₁ = A₁) (p2 : B₁ = B₁) :
    J.comap u = (K.comap β.hom).comap (u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv) := by
  subst aux_sym_5952
  have hb : u ≫ eqToHom p1 ≫ c ≫ eqToHom p2 ≫ β.inv = u ≫ c ≫ β.inv := by simp
  have hb2 : (u ≫ c ≫ β.inv) ≫ β.hom = u ≫ c := by simp
  rw [hb, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, hb2]

private theorem comap_eq_of_scheme_sheaf_lem_19 {P Q A B : Scheme.{u}} (u : P ⟶ Q)
    (α : P ≅ A) (β : Q ≅ B) (G : A ⟶ B)
    (hz : u ≫ β.hom = α.hom ≫ G)
    (J : P.IdealSheafData) (K : Q.IdealSheafData) (aux_sym_5952 : J = K.comap u) :
    J.comap α.inv = (K.comap β.inv).comap G := by
  have h1 : α.inv ≫ u ≫ β.hom = G := by
    rw [hz, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have h_step_2030 : α.inv ≫ u = G ≫ β.inv := by
    rw [← h1, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  subst aux_sym_5952
  rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, h_step_2030]

private theorem comap_of_scheme_lem_4 {X : Scheme.{u}} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (j : ℕ) (hj : j = s.length) :
    (s.auxDef_279 t).center j =
      ((t.center 0).comap t.isoZero.inv).comap (eqToHom (eq_of_scheme_lem_248 s t hj)) := by
  subst hj
  exact comap_lem_33 s t

private theorem le_of_scheme_lem_58 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i : ℕ) (hi : i ≤ (s'.auxDef_279 t').length)
    (hlen : s'.length = s.length) (aux_sym_3241 : i ≤ s'.length + t'.length) :
    schemeDef_209 g s t s' t' D D' i hi =
      (if h : i ≤ s'.length then
        eqToHom (aux_eq_lem_461 s' t' h) ≫ eqToHom (aux_eq_lem_8245 s' i).symm ≫
          D.comp i (h.trans_eq (aux_eq_lem_6695 s').symm) ≫ eqToHom (aux_eq_lem_8245 s i) ≫
            eqToHom (aux_eq_lem_461 s t (show i ≤ s.length by omega)).symm
      else
        (s'.schemeDef_106 t' (i - s'.length) i (by omega)).hom ≫
          eqToHom (aux_eq_lem_8245 t' (i - s'.length)).symm ≫
            D'.comp (i - s'.length)
                ((show i - s'.length ≤ t'.length by omega).trans_eq (aux_eq_lem_6695 t').symm) ≫
              eqToHom (aux_eq_lem_8245 t (i - s'.length)) ≫
                (s.schemeDef_106 t (i - s'.length) i (by omega)).inv) :=
  rfl

private theorem comap_of_scheme_lem_6 {X' X : Scheme.{u}} (g : X' ⟶ X) (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203)
    (i : ℕ) (hi : i < (s'.auxDef_279 t').length) :
    (s'.auxDef_279 t').center i =
      ((s.auxDef_279 t).center i).comap (schemeDef_209 g s t s' t' D D' i hi.le) := by
  have hlen : s'.length = s.length :=
    (aux_eq_lem_6695 s').symm.trans (D.length_eq.trans (aux_eq_lem_6695 s))
  have hilt : i < s'.length + t'.length := hi
  rw [le_of_scheme_lem_58 g s t s' t' D D' i hi.le hlen hilt.le]
  by_cases h : i ≤ s'.length
  · rw [dif_pos h]
    rcases h.lt_or_eq with hlt | heq
    · have hs : i < s.length := hlt.trans_eq hlen
      have hlt' : i < s'.auxDef_203.length := hlt.trans_eq (aux_eq_lem_6695 s').symm
      have aux_sym_5952 : s'.center i = (s.center i).comap (D.comp i hlt'.le) :=
        (aux_eq_lem_7835 s' i).symm.trans
          ((D.center_eq i hlt').trans
            (congrArg (fun I : (s.auxDef_203.auxDef_136 i).IdealSheafData => I.comap (D.comp i hlt'.le))
              (aux_eq_lem_7835 s i)))
      rw [comap_eq_lem_34 s' t' hlt, comap_eq_lem_34 s t hs]
      refine comap_eq_of_scheme_sheaf_lem_38 (aux_eq_lem_461 s' t' hlt.le)
        (aux_eq_lem_461 s t hs.le) (D.comp i hlt'.le) _ ?_ _ _ aux_sym_5952
      exact of_scheme_lem_22 _ _ _ _ _ _ _
    · subst heq
      have h0 : (0 : ℕ) < t'.auxDef_203.length := by
        rw [aux_eq_lem_6695]
        omega
      have aux_sym_10234 : t.auxDef_203.isoZero.hom = t.isoZero.hom :=
        congrArg (fun e : t.auxDef_203.auxDef_136 0 ≅ s.obj s.length => e.hom) (aux_eq_lem_10791 t)
      have hz2 : t'.auxDef_203.isoZero.hom = t'.isoZero.hom :=
        congrArg (fun e : t'.auxDef_203.auxDef_136 0 ≅ s'.obj s'.length => e.hom) (aux_eq_lem_10791 t')
      have hz : D'.comp 0 h0.le ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.auxDef_109 := by
        rw [← aux_sym_10234, ← hz2]
        exact D'.comp_zero
      have hc0 : t'.center 0 = (t.center 0).comap (D'.comp 0 h0.le) :=
        (aux_eq_lem_7835 t' 0).symm.trans
          ((D'.center_eq 0 h0).trans
            (congrArg (fun I : (t.auxDef_203.auxDef_136 0).IdealSheafData => I.comap (D'.comp 0 h0.le))
              (aux_eq_lem_7835 t 0)))
      obtain ⟨u, hzu, hcu⟩ : ∃ u : t'.obj 0 ⟶ t.obj 0,
          u ≫ t.isoZero.hom = t'.isoZero.hom ≫ D.auxDef_109 ∧
            t'.center 0 = (t.center 0).comap u :=
        ⟨D'.comp 0 h0.le, hz, hc0⟩
      have aux_sym_5952 : (t'.center 0).comap t'.isoZero.inv =
          ((t.center 0).comap t.isoZero.inv).comap D.auxDef_109 :=
        comap_eq_of_scheme_sheaf_lem_19 u t'.isoZero t.isoZero D.auxDef_109 hzu (t'.center 0)
          (t.center 0) hcu
      rw [comap_of_scheme_lem_4 s' t' s'.length rfl,
        comap_of_scheme_lem_4 s t s'.length hlen]
      refine comap_eq_of_scheme_sheaf_lem_38 (eq_of_scheme_lem_248 s' t' rfl)
        (eq_of_scheme_lem_248 s t hlen) D.auxDef_109 _ ?_ _ _ aux_sym_5952
      rw [AuxNs3524.eq_of_scheme_lem_501]
      exact of_scheme_lem_380 _ _ _ _ _ _ _ _
  · rw [dif_neg h]
    have aux_sym_6640 : i = s'.length + (i - s'.length) := by omega
    have aux_sym_969 : i = s.length + (i - s'.length) := by omega
    have hk : i - s'.length < t'.auxDef_203.length := by
      rw [aux_eq_lem_6695]
      omega
    have aux_sym_5952 : t'.center (i - s'.length) =
        (t.center (i - s'.length)).comap (D'.comp (i - s'.length) hk.le) :=
      (aux_eq_lem_7835 t' (i - s'.length)).symm.trans
        ((D'.center_eq (i - s'.length) hk).trans
          (congrArg
            (fun I : (t.auxDef_203.auxDef_136 (i - s'.length)).IdealSheafData =>
              I.comap (D'.comp (i - s'.length) hk.le))
            (aux_eq_lem_7835 t (i - s'.length))))
    rw [comap_eq_of_scheme_lem_29 s' t' (i - s'.length) i aux_sym_6640,
      comap_eq_of_scheme_lem_29 s t (i - s'.length) i aux_sym_969]
    exact comap_eq_of_scheme_sheaf_lem_164 (s'.schemeDef_106 t' (i - s'.length) i aux_sym_6640).hom
      (s.schemeDef_106 t (i - s'.length) i aux_sym_969) (D'.comp (i - s'.length) hk.le)
      (t'.center (i - s'.length)) (t.center (i - s'.length)) aux_sym_5952
      (aux_eq_lem_8245 t' (i - s'.length)).symm (aux_eq_lem_8245 t (i - s'.length))

end AuxStruct155

namespace AuxNs3524

def auxDef_279 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    AuxNs3524 g (s'.auxDef_279 t').auxDef_203 (s.auxDef_279 t).auxDef_203 :=
  AuxStruct155.schemeDef_24 g (s'.auxDef_279 t') (s.auxDef_279 t)
    (AuxStruct155.eq_of_scheme_lem_252 g s t s' t' D D')
    (AuxStruct155.schemeDef_209 g s t s' t' D D')
    (AuxStruct155.of_scheme_lem_114 g s t s' t' D D')
    (AuxStruct155.of_scheme_lem_365 g s t s' t' D D')
    (AuxStruct155.comap_of_scheme_lem_6 g s t s' t' D D')

end AuxNs3524

theorem of_scheme_lem_459 {X' X : Scheme.{u}} {g : X' ⟶ X} (s : AuxStruct155 X)
    (t : AuxStruct155 (s.obj s.length)) (s' : AuxStruct155 X')
    (t' : AuxStruct155 (s'.obj s'.length))
    (D : AuxNs3524 g s'.auxDef_203 s.auxDef_203)
    (D' : AuxNs3524 D.auxDef_109 t'.auxDef_203 t.auxDef_203) :
    AuxNs1146 g (s'.auxDef_279 t').auxDef_203 (s.auxDef_279 t).auxDef_203 :=
  (AuxNs3524.auxDef_279 s t s' t' D D').aux_sym_4903

theorem eq_of_scheme_sheaf_lem_359 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData) :
    (schemeSheafListDef_45 p I m E).toAuxStruct155 = AuxStruct155.empty X :=
  eq_of_scheme_sheaf_lem_87 p I m E

namespace AuxNs3839

theorem of_scheme_sheaf_lem_173 {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (I : X.IdealSheafData) (m : ℕ)
    (E : List X.IdealSheafData)
    (t : AuxNs3839
      ((schemeSheafListDef_45 p I m E).proj (schemeSheafListDef_45 p I m E).toAuxStruct155.length ≫ p)
      ((schemeSheafListDef_45 p I m E).ideal (schemeSheafListDef_45 p I m E).toAuxStruct155.length) m
      ((schemeSheafListDef_45 p I m E).boundary (schemeSheafListDef_45 p I m E).toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u}) :
    ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv).auxDef_2183.toAuxStruct71.AuxNs202
      t.auxDef_2183.toAuxStruct71 := by
  have h0 : (schemeSheafListDef_45 p I m E).toAuxStruct155.length = 0 :=
    eq_zero_of_scheme_sheaf_lem_2 p I m E
  have hpf : ∀ i : ℕ, i = (schemeSheafListDef_45 p I m E).toAuxStruct155.length + i := by
    intro i
    omega
  have hlen : ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv).toAuxStruct155.length
      = t.toAuxStruct155.length := by
    have h1 : ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv).toAuxStruct155.length
        = (schemeSheafListDef_45 p I m E).toAuxStruct155.length + t.toAuxStruct155.length :=
      AuxNs3839.aux_lem_27339 _ _ hinv
    omega
  have aux_sym_6647 : ((schemeSheafListDef_45 p I m E).toAuxStruct155.schemeDef_106 t.toAuxStruct155 0 0
        (hpf 0)).hom ≫ t.toAuxStruct155.isoZero.hom
      = eqToHom (AuxStruct155.eq_of_scheme_lem_248 (schemeSheafListDef_45 p I m E).toAuxStruct155
          t.toAuxStruct155 h0.symm) := by
    rw [AuxStruct155.eq_of_scheme_lem_70, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  refine AuxStruct155.of_scheme_comap_lem_7
    ((schemeSheafListDef_45 p I m E).auxDef_279 t hinv).toAuxStruct155 t.toAuxStruct155 hlen
    (fun i _ => (schemeSheafListDef_45 p I m E).toAuxStruct155.schemeDef_106 t.toAuxStruct155 i i
      (hpf i)) ?_ ?_ ?_
  · exact aux_sym_6647.trans (Category.comp_id _).symm
  · intro i _
    exact (AuxStruct155.of_scheme_lem_448 (schemeSheafListDef_45 p I m E).toAuxStruct155 t.toAuxStruct155
      i i (hpf i)).symm
  · intro i _
    exact (AuxStruct155.comap_eq_of_scheme_lem_29 (schemeSheafListDef_45 p I m E).toAuxStruct155
      t.toAuxStruct155 i i (hpf i)).symm

theorem of_scheme_sheaf_lem_251 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} (S : AuxNs3839 p I m E)
    (T : AuxNs3839 (S.proj S.toAuxStruct155.length ≫ p) (S.ideal S.toAuxStruct155.length) m
      (S.boundary S.toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u}) (h : T.toAuxStruct155.length = 0) :
    ((S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71).AuxNs202 S.auxDef_2183.toAuxStruct71 := by
  have hlen : (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).length = S.toAuxStruct155.length := by
    rw [AuxStruct155.aux_lem_27339, h, Nat.add_zero]
  have key : (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203.AuxNs202 S.toAuxStruct155.auxDef_203 := by
    refine AuxStruct155.of_scheme_comap_lem_7 (S.toAuxStruct155.auxDef_279 T.toAuxStruct155) S.toAuxStruct155
      hlen
      (fun i hi => eqToIso (AuxStruct155.aux_eq_lem_461 S.toAuxStruct155 T.toAuxStruct155
        (hi.trans_eq hlen))) ?_ ?_ ?_
    · simp only [eqToIso.hom]
      rw [AuxStruct155.aux_eq_lem_4964]
    · intro i hi
      have hilt : i < S.toAuxStruct155.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [AuxStruct155.aux_lem_2166 S.toAuxStruct155 T.toAuxStruct155 hilt]
      simp
    · intro i hi
      have hilt : i < S.toAuxStruct155.length := lt_of_lt_of_eq hi hlen
      simp only [eqToIso.hom]
      rw [AuxStruct155.comap_eq_lem_34 S.toAuxStruct155 T.toAuxStruct155 hilt]
  have e1 : (S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71
      = (S.toAuxStruct155.auxDef_279 T.toAuxStruct155).auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 (S.auxDef_279 T hinv)
  have e2 : S.auxDef_2183.toAuxStruct71 = S.toAuxStruct155.auxDef_203 :=
    AuxNs3839.aux_eq_lem_1731 S
  rw [e1, e2]
  exact key

theorem of_scheme_lem_459 {k : Type u} [Field k] {X' X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {p' : X' ⟶ Spec (CommRingCat.of k)}
    {I : X.IdealSheafData} {I' : X'.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {E' : List X'.IdealSheafData} (g : X' ⟶ X)
    (S : AuxNs3839 p I m E)
    (T : AuxNs3839 (S.proj S.toAuxStruct155.length ≫ p) (S.ideal S.toAuxStruct155.length) m
      (S.boundary S.toAuxStruct155.length))
    (S' : AuxNs3839 p' I' m E')
    (T' : AuxNs3839 (S'.proj S'.toAuxStruct155.length ≫ p')
      (S'.ideal S'.toAuxStruct155.length) m (S'.boundary S'.toAuxStruct155.length))
    (hinv : SchemeSheafListStruct6.{u})
    (D : AuxNs3524 g S'.auxDef_2183.toAuxStruct71 S.auxDef_2183.toAuxStruct71)
    (D' : AuxNs3524 D.auxDef_109 T'.auxDef_2183.toAuxStruct71 T.auxDef_2183.toAuxStruct71) :
    AuxNs1146 g ((S'.auxDef_279 T' hinv).auxDef_2183.toAuxStruct71)
      ((S.auxDef_279 T hinv).auxDef_2183.toAuxStruct71) := by
  exact _root_.AuxNs6572.of_scheme_lem_459 (g := g) S.toAuxStruct155 T.toAuxStruct155
    S'.toAuxStruct155 T'.toAuxStruct155 D D'

end AuxNs3839

end AuxNs6572

end
