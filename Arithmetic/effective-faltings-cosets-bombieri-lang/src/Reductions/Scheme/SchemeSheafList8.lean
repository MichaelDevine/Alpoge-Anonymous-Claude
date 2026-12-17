import Mathlib
import Reductions.Scheme.SchemeSheafIdealMem3
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafList57
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

open scoped Classical

noncomputable section

namespace AuxNs6572

namespace AuxStruct155

def schemeDef_150 {X : Scheme.{u}} (d : AuxStruct155 X) : ℕ → Scheme.{u}
  | 0 => X
  | (n + 1) => d.obj n

def schemeDef {X : Scheme.{u}} (d : AuxStruct155 X) :
    (i : ℕ) → d.schemeDef_150 (i + 1) ⟶ d.schemeDef_150 i
  | 0 => d.isoZero.hom
  | (n + 1) => d.map n

def schemeSheafDef_66 {X : Scheme.{u}} (d : AuxStruct155 X) (Z : X.IdealSheafData) :
    (i : ℕ) → (d.schemeDef_150 i).IdealSheafData
  | 0 => Z
  | (n + 1) => d.center n

theorem of_scheme_sheaf_lem_198 {X : Scheme.{u}} (Z : X.IdealSheafData)
    (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (d : AuxStruct155 X) (i : ℕ) (hi : i < d.length + 1) :
    AuxNs5124 (d.schemeDef i) (d.schemeSheafDef_66 Z i) := by
  cases i with
  | zero =>
      have h := aux_sym_5944.of_scheme_lem_190 d.isoZero
      rw [Category.comp_id] at h
      exact h
  | succ n =>
      exact d.fld_1324 n (by omega)

def sheaf_aux {X : Scheme.{u}} (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z)
    (d : AuxStruct155 X) : AuxStruct155 X where
  length := d.length + 1
  obj := d.schemeDef_150
  map := d.schemeDef
  isoZero := Iso.refl X
  center := d.schemeSheafDef_66 Z
  fld_1324 := fun i hi => of_scheme_sheaf_lem_198 Z aux_sym_5944 d i hi

section h_step_50185

variable {X : Scheme.{u}} (Z : X.IdealSheafData) (aux_sym_5944 : AuxNs5124 (𝟙 X) Z) (d : AuxStruct155 X)

@[simp] theorem aux_eq_lem_6169 : (sheaf_aux Z aux_sym_5944 d).length = d.length + 1 := rfl

@[simp] theorem aux_eq_lem_6963 : (sheaf_aux Z aux_sym_5944 d).obj 0 = X := rfl

@[simp] theorem aux_eq_lem_2143 (n : ℕ) : (sheaf_aux Z aux_sym_5944 d).obj (n + 1) = d.obj n := rfl

@[simp] theorem aux_eq_lem_16526 : (sheaf_aux Z aux_sym_5944 d).map 0 = d.isoZero.hom := rfl

@[simp] theorem aux_eq_lem_8395 (n : ℕ) : (sheaf_aux Z aux_sym_5944 d).map (n + 1) = d.map n := rfl

@[simp] theorem aux_eq_lem_14726 : (sheaf_aux Z aux_sym_5944 d).isoZero = Iso.refl X := rfl

@[simp] theorem aux_eq_lem_579 : (sheaf_aux Z aux_sym_5944 d).center 0 = Z := rfl

@[simp] theorem aux_eq_lem_362 (n : ℕ) : (sheaf_aux Z aux_sym_5944 d).center (n + 1) = d.center n := rfl

end h_step_50185

def schemeDef_140 {S : Scheme.{u}} (d : AuxStruct155 S) : Prop :=
  ∀ i, i < d.length → ∀ W ∈ irreducibleComponents ↥(d.obj i),
    ¬ W ⊆ ((d.center i).support : Set ↥(d.obj i))

end AuxStruct155

namespace aux_sym_694

def auxDef_9589 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    Set ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
  {x | connectedComponent x ⊆
    ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}

noncomputable def schemeSheafDef_33 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.scheme.IdealSheafData :=
  if h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult} then
    Scheme.Hom.ker
      (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
          ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
              connectedComponent x ⊆
                ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}, h⟩ ≫
        (T.boundary.get ⟨j, hj⟩).subschemeι)
  else ⊤

theorem scheme_subset_lem_3 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}) :
    schemeSheafDef_33 T j hj =
      Scheme.Hom.ker
        (@AlgebraicGeometry.Scheme.Opens.ι (T.boundary.get ⟨j, hj⟩).subscheme
            ⟨{x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
                connectedComponent x ⊆
                  ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}, h⟩ ≫
          (T.boundary.get ⟨j, hj⟩).subschemeι) := dif_pos h

theorem aux_eq_lem_3235 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (h : ¬ IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult}) :
    schemeSheafDef_33 T j hj = ⊤ := by
  exact dif_neg h

noncomputable def sheafListComapDef (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) : AuxNs6492.{u} :=
  T.subst (T.boundary.get ⟨j, hj⟩).subscheme
    ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535)
    (I₀.comap (T.boundary.get ⟨j, hj⟩).subschemeι)
    (((E₀.eraseIdx j).take (T.boundary.length - 1)).map
      (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))

noncomputable def aux_sym_188 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : AuxStruct155 T.scheme → AuxStruct155 T.scheme) : T.AuxNs274 :=
  if hdn : (sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme then
    letI := hdn.2
    if hpr : (AuxNs3839.aux_decl_829
        (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155.schemeDef_140 then
      if aux_sym_1068 : (pre (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155
          hres hno hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary then
        ((pre (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
            (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155
            hres hno hpr)).schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183
      else schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary
    else schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary
  else schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary

theorem of_sheaf_list_lem_31 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : AuxStruct155 T.scheme → AuxStruct155 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (sheafListComapDef T j hj I₀ E₀).dim < T.dim)
    (hpr : (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : (pre (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155
        hres hno hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    aux_sym_188 hres hno T alg j hj I₀ E₀ pre =
      ((pre (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
          (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155
          hres hno hpr)).schemeSheafListDef_44 T.aux_sym_535 T.ideal T.mult T.boundary aux_sym_1068).auxDef_2183 := by
  have h1 : (sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_pos aux_sym_1068))

theorem of_sheaf_list_lem_7 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : AuxStruct155 T.scheme → AuxStruct155 T.scheme)
    (h : ¬ ((sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme)) :
    aux_sym_188 hres hno T alg j hj I₀ E₀ pre =
      schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  unfold aux_sym_188
  exact dif_neg h

theorem of_sheaf_list_lem_44 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : AuxStruct155 T.scheme → AuxStruct155 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (sheafListComapDef T j hj I₀ E₀).dim < T.dim)
    (hpr : ¬ (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155.schemeDef_140) :
    aux_sym_188 hres hno T alg j hj I₀ E₀ pre =
      schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  have hdn : (sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  have h_step_40243 : ¬ (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj I₀ E₀) hdn.1)).toAuxStruct155.schemeDef_140 := hpr
  unfold aux_sym_188
  rw [dif_pos hdn, dif_neg h_step_40243]

theorem of_sheaf_list_lem_50 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (pre : AuxStruct155 T.scheme → AuxStruct155 T.scheme)
    [AlgebraicGeometry.IsNoetherian T.scheme]
    (hdim : (sheafListComapDef T j hj I₀ E₀).dim < T.dim)
    (hpr : (AuxNs3839.aux_decl_829
      (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155.schemeDef_140)
    (aux_sym_1068 : ¬ (pre (schemeDef_43 (T.boundary.get ⟨j, hj⟩).subschemeι
        (AuxNs3839.aux_decl_829 (alg (sheafListComapDef T j hj I₀ E₀) hdim)).toAuxStruct155
        hres hno hpr)).AuxNs5738 T.aux_sym_535 T.ideal T.mult T.boundary) :
    aux_sym_188 hres hno T alg j hj I₀ E₀ pre =
      schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  have h1 : (sheafListComapDef T j hj I₀ E₀).dim < T.dim ∧
      AlgebraicGeometry.IsNoetherian T.scheme := ⟨hdim, inferInstance⟩
  exact (dif_pos h1).trans ((dif_pos hpr).trans (dif_neg aux_sym_1068))

noncomputable def aux_sym_302 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) : T.AuxNs274 :=
  if hj : j < T.boundary.length then
    if aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme) then
      schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary
    else
      if schemeSheafDef_33 T j hj = ⊤ then
        aux_sym_188 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
          (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id
      else
        if hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj) then
          aux_sym_188 hres hno T alg j hj
            (aux_decl_96 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
              (schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.mult)
            ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
                (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) ++
              [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)])
            (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb)
        else schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary
  else schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary

theorem aux_eq_lem_12551 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ)
    (hj : ¬ j < T.boundary.length) :
    aux_sym_302 hres hno T alg j = schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  unfold aux_sym_302
  exact dif_neg hj

theorem aux_eq_lem_8611 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : aux_sym_2398 T.ideal T.mult = (∅ : Set ↥T.scheme)) :
    aux_sym_302 hres hno T alg j = schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  unfold aux_sym_302
  rw [dif_pos hj, if_pos hcs]

theorem comap_lem_22 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (aux_sym_5944 : schemeSheafDef_33 T j hj = ⊤) :
    aux_sym_302 hres hno T alg j =
      aux_sym_188 hres hno T alg j hj (T.ideal.comap (𝟙 T.scheme))
        (T.boundary.map (fun D => D.comap (𝟙 T.scheme))) id := by
  unfold aux_sym_302
  rw [dif_pos hj, if_neg hcs, if_pos aux_sym_5944]

theorem comap_lem_26 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤) (hb : AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) :
    aux_sym_302 hres hno T alg j =
      aux_sym_188 hres hno T alg j hj
        (aux_decl_96 ((T.ideal.comap (𝟙 T.scheme)).comap (𝟙 T.scheme))
          (schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) T.mult)
        ((T.boundary.map (fun D => D.comap (𝟙 T.scheme))).map
            (schemeSheafDef_9 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) ++
          [schemeSheafComapDef_21 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)])
        (AuxStruct155.sheaf_aux (schemeSheafDef_33 T j hj) hb) := by
  unfold aux_sym_302
  rw [dif_pos hj, if_neg hcs, if_neg aux_sym_5944, dif_pos hb]

theorem aux_eq_lem_2666 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ)
    (hj : j < T.boundary.length) (hcs : aux_sym_2398 T.ideal T.mult ≠ (∅ : Set ↥T.scheme))
    (aux_sym_5944 : schemeSheafDef_33 T j hj ≠ ⊤) (hb : ¬ AuxNs5124 (𝟙 T.scheme) (schemeSheafDef_33 T j hj)) :
    aux_sym_302 hres hno T alg j = schemeSheafListDef_2 T.aux_sym_535 T.ideal T.mult T.boundary := by
  unfold aux_sym_302
  rw [dif_pos hj, if_neg hcs, if_neg aux_sym_5944, dif_neg hb]

noncomputable def auxDef_5220 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) : T.AuxNs274 :=
  aux_sym_302 hres hno T alg j

theorem aux_eq_lem_367 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    (alg : ∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) (j : ℕ) :
    auxDef_5220 hres hno T alg j = aux_sym_302 hres hno T alg j := rfl

end aux_sym_694

end AuxNs6572
