import Mathlib
import Reductions.Scheme.SchemeSheafIdealEq16
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def schemeSheafDef_62 : Prop :=
  ∀ (X X' : Scheme.{u}) [AlgebraicGeometry.IsNoetherian X] (π : X' ⟶ X)
    (Z : X.IdealSheafData), AuxNs5124 π Z → AlgebraicGeometry.IsNoetherian X'

structure SchemeStruct12 {S : Scheme.{u}} (s : AuxStruct155 S) (n : ℕ) : Type (u + 1) where
  aux_sym_7690 : Scheme.{u}
  emb : s.obj n ⟶ aux_sym_7690
  fld_1980 : AlgebraicGeometry.IsClosedImmersion emb
  fld_2340 : n ≤ s.length → AlgebraicGeometry.IsNoetherian aux_sym_7690

private theorem of_scheme_lem_462 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] (s : AuxStruct155 S) :
    AlgebraicGeometry.IsClosedImmersion (s.isoZero.hom ≫ ι) := by
  have : AlgebraicGeometry.IsClosedImmersion s.isoZero.hom := inferInstance
  infer_instance

private theorem of_scheme_sheaf_lem_307 (hno : schemeSheafDef_62.{u})
    {A : Scheme.{u}} (hA : AlgebraicGeometry.IsNoetherian A) (Z : A.IdealSheafData) :
    AlgebraicGeometry.IsNoetherian (AuxNs4921 Z) := by
  have := hA
  exact hno A (AuxNs4921 Z) (AuxNs4921.proj Z) Z (AuxNs4921.of_scheme_sheaf_lem_57 Z)

private theorem comap_eq_of_scheme_sheaf_lem_82 {S' A : Scheme.{u}} (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) :
    (schemeSheafDef_75 σ J).comap σ = J := by
  have h : schemeSheafDef_75 σ J = J.map σ := rfl
  rw [h]
  exact comap_eq_of_scheme_sheaf_lem_158 σ J

private theorem comap_subset_of_scheme_sheaf_lem {S' A : Scheme.{u}} (σ : S' ⟶ A) (Z : A.IdealSheafData) :
    σ.base ⁻¹' (Z.support : Set ↥A) ⊆ ((Z.comap σ).support : Set ↥S') := by
  simp [Scheme.IdealSheafData.support_comap]

private theorem eq_of_scheme_sheaf_lem_380 (hres : AuxNs5746.{u})
    {S' A : Scheme.{u}} [AlgebraicGeometry.IsLocallyNoetherian A] (σ : S' ⟶ A)
    [AlgebraicGeometry.IsClosedImmersion σ] (J : S'.IdealSheafData) {S'' : Scheme.{u}}
    (f : S'' ⟶ S') (hf : AuxNs5124 f J)
    (hc : ∀ T ∈ irreducibleComponents ↥S', ¬ T ⊆ (J.support : Set ↥S')) :
    ∃ τ : S'' ⟶ AuxNs4921 (schemeSheafDef_75 σ J),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ AuxNs4921.proj (schemeSheafDef_75 σ J) = f ≫ σ ∧
      τ.ker = schemeSheafDef_9 (AuxNs4921.proj (schemeSheafDef_75 σ J)) (schemeSheafDef_75 σ J) σ.ker := by
  have hπ : AuxNs5124 (AuxNs4921.proj (schemeSheafDef_75 σ J)) (schemeSheafDef_75 σ J) :=
    AuxNs4921.of_scheme_sheaf_lem_57 _
  have hcomap : (schemeSheafDef_75 σ J).comap σ = J := comap_eq_of_scheme_sheaf_lem_82 σ J
  have hsupp : ∀ T ∈ irreducibleComponents ↥S',
      ¬ (σ.base '' T) ⊆ ((schemeSheafDef_75 σ J).support : Set ↥A) := by
    intro T hT hsub
    refine hc T hT ?_
    have h2 := (Set.image_subset_iff.mp hsub).trans (comap_subset_of_scheme_sheaf_lem σ (schemeSheafDef_75 σ J))
    rwa [hcomap] at h2
  obtain ⟨ψ, h_step_20810, h_step_5535⟩ := hres A (AuxNs4921 (schemeSheafDef_75 σ J)) S' σ
    (AuxNs4921.proj (schemeSheafDef_75 σ J)) (schemeSheafDef_75 σ J) hπ hsupp
  rw [hcomap] at h_step_5535
  have hab : h_step_5535.lift f hf.1 ≫ ψ = f := h_step_5535.aux_eq_lem_187 f hf.1
  have hba : hf.lift ψ h_step_5535.1 ≫ f = ψ := hf.aux_eq_lem_187 ψ h_step_5535.1
  have h_step_36811 : h_step_5535.lift f hf.1 ≫ hf.lift ψ h_step_5535.1 = 𝟙 S'' := by
    refine hf.aux_eq_lem_64 hf.1 ?_ (Category.id_comp f)
    rw [Category.assoc, hba, hab]
  have h_step_53198 : hf.lift ψ h_step_5535.1 ≫ h_step_5535.lift f hf.1 = 𝟙 _ := by
    refine h_step_5535.aux_eq_lem_64 h_step_5535.1 ?_ (Category.id_comp ψ)
    rw [Category.assoc, hab, hba]
  have : IsIso (h_step_5535.lift f hf.1) := ⟨⟨hf.lift ψ h_step_5535.1, h_step_36811, h_step_53198⟩⟩
  refine ⟨h_step_5535.lift f hf.1 ≫
      (schemeSheafDef_9 (AuxNs4921.proj (schemeSheafDef_75 σ J)) (schemeSheafDef_75 σ J) σ.ker).subschemeι,
    inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ← h_step_20810, ← Category.assoc, hab]
  · rw [Scheme.Hom.ker_comp_of_isIso]
    exact Scheme.IdealSheafData.ker_subschemeι _

private theorem eq_of_scheme_lem_190 (hres : AuxNs5746.{u})
    (h_step_23678 : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    ∃ τ : s.obj (n + 1) ⟶ AuxNs4921 (schemeSheafDef_75 σ (s.center n)),
      AlgebraicGeometry.IsClosedImmersion τ ∧
      τ ≫ AuxNs4921.proj (schemeSheafDef_75 σ (s.center n)) = s.map n ≫ σ ∧
      τ.ker = schemeSheafDef_9 (AuxNs4921.proj (schemeSheafDef_75 σ (s.center n)))
          (schemeSheafDef_75 σ (s.center n)) σ.ker := by
  have := hσ
  have := hA
  have : AlgebraicGeometry.IsLocallyNoetherian A := inferInstance
  exact eq_of_scheme_sheaf_lem_380 hres σ (s.center n) (s.map n) (s.fld_1324 n hn) hc

private def schemeDef_162 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    s.obj (n + 1) ⟶ AuxNs4921 (schemeSheafDef_75 σ (s.center n)) :=
  (eq_of_scheme_lem_190 hres hno s n hn A σ hσ hA hc).choose

private theorem of_scheme_lem_37 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_162 hres hno s n hn A σ hσ hA hc) :=
  (eq_of_scheme_lem_190 hres hno s n hn A σ hσ hA hc).choose_spec.1

private theorem of_scheme_lem_213 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    schemeDef_162 hres hno s n hn A σ hσ hA hc ≫ AuxNs4921.proj (schemeSheafDef_75 σ (s.center n)) =
      s.map n ≫ σ :=
  (eq_of_scheme_lem_190 hres hno s n hn A σ hσ hA hc).choose_spec.2.1

private theorem of_scheme_lem_223 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (n : ℕ) (hn : n < s.length) (A : Scheme.{u}) (σ : s.obj n ⟶ A)
    (hσ : AlgebraicGeometry.IsClosedImmersion σ) (hA : AlgebraicGeometry.IsNoetherian A)
    (hc : ∀ T ∈ irreducibleComponents ↥(s.obj n),
        ¬ T ⊆ ((s.center n).support : Set ↥(s.obj n))) :
    (schemeDef_162 hres hno s n hn A σ hσ hA hc).ker =
      schemeSheafDef_9 (AuxNs4921.proj (schemeSheafDef_75 σ (s.center n)))
        (schemeSheafDef_75 σ (s.center n)) σ.ker :=
  (eq_of_scheme_lem_190 hres hno s n hn A σ hσ hA hc).choose_spec.2.2

private def schemeDef_50 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) : SchemeStruct12 s 0 where
  aux_sym_7690 := X
  emb := s.isoZero.hom ≫ ι
  fld_1980 := of_scheme_lem_462 ι s
  fld_2340 := fun _ => inferInstance

private def schemeDef_25 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : SchemeStruct12 s n) :
    Σ t : SchemeStruct12 s (n + 1), (t.aux_sym_7690 ⟶ st.aux_sym_7690) :=
  if h : n < s.length then
    ⟨{ aux_sym_7690 := AuxNs4921 (schemeSheafDef_75 st.emb (s.center n))
       emb := schemeDef_162 hres hno s n h st.aux_sym_7690 st.emb st.fld_1980
         (st.fld_2340 (Nat.le_of_lt h)) (aux_sym_4296 n h)
       fld_1980 := of_scheme_lem_37 hres hno s n h st.aux_sym_7690 st.emb
         st.fld_1980 (st.fld_2340 (Nat.le_of_lt h)) (aux_sym_4296 n h)
       fld_2340 := fun _ =>
         of_scheme_sheaf_lem_307 hno (st.fld_2340 (Nat.le_of_lt h))
           (schemeSheafDef_75 st.emb (s.center n)) },
     AuxNs4921.proj (schemeSheafDef_75 st.emb (s.center n))⟩
  else
    ⟨{ aux_sym_7690 := s.obj (n + 1)
       emb := 𝟙 (s.obj (n + 1))
       fld_1980 := inferInstance
       fld_2340 := fun hle => absurd (Nat.lt_of_succ_le hle) h },
     s.map n ≫ st.emb⟩

private theorem of_scheme_lem_504 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : SchemeStruct12 s n) (h : n < s.length) :
    AuxNs5124 (schemeDef_25 hres hno s aux_sym_4296 n st).2 (schemeSheafDef_75 st.emb (s.center n)) := by
  unfold schemeDef_25
  rw [dif_pos h]
  exact AuxNs4921.of_scheme_sheaf_lem_57 _

private theorem of_scheme_lem_159 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : SchemeStruct12 s n) :
    (schemeDef_25 hres hno s aux_sym_4296 n st).1.emb ≫ (schemeDef_25 hres hno s aux_sym_4296 n st).2 =
      s.map n ≫ st.emb := by
  unfold schemeDef_25
  by_cases h : n < s.length
  · rw [dif_pos h]
    exact of_scheme_lem_213 hres hno s n h st.aux_sym_7690 st.emb st.fld_1980
      (st.fld_2340 (Nat.le_of_lt h)) (aux_sym_4296 n h)
  · rw [dif_neg h]
    exact Category.id_comp _

private theorem of_scheme_lem_436 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) {S : Scheme.{u}} (s : AuxStruct155 S)
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i)))
    (n : ℕ) (st : SchemeStruct12 s n) (h : n < s.length) :
    (schemeDef_25 hres hno s aux_sym_4296 n st).1.emb.ker =
      schemeSheafDef_9 (schemeDef_25 hres hno s aux_sym_4296 n st).2
        (schemeSheafDef_75 st.emb (s.center n)) st.emb.ker := by
  unfold schemeDef_25
  rw [dif_pos h]
  exact of_scheme_lem_223 hres hno s n h st.aux_sym_7690 st.emb st.fld_1980
    (st.fld_2340 (Nat.le_of_lt h)) (aux_sym_4296 n h)

private def schemeDef_215 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    ∀ n : ℕ, SchemeStruct12 s n := fun n =>
  Nat.rec (motive := fun n => SchemeStruct12 s n) (schemeDef_50 ι s)
    (fun m st => (schemeDef_25 hres hno s aux_sym_4296 m st).1) n

private def schemeDef_164 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (schemeDef_215 ι s hres hno aux_sym_4296 (n + 1)).aux_sym_7690 ⟶ (schemeDef_215 ι s hres hno aux_sym_4296 n).aux_sym_7690 :=
  (schemeDef_25 hres hno s aux_sym_4296 n (schemeDef_215 ι s hres hno aux_sym_4296 n)).2

private theorem of_scheme_lem_98 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    AuxNs5124 (schemeDef_164 ι s hres hno aux_sym_4296 n)
      (schemeSheafDef_75 (schemeDef_215 ι s hres hno aux_sym_4296 n).emb (s.center n)) :=
  of_scheme_lem_504 hres hno s aux_sym_4296 n (schemeDef_215 ι s hres hno aux_sym_4296 n) hn

def schemeDef_43 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) : AuxStruct155 X where
  length := s.length
  obj := fun n => (schemeDef_215 ι s hres hno aux_sym_4296 n).aux_sym_7690
  map := fun n => schemeDef_164 ι s hres hno aux_sym_4296 n
  isoZero := Iso.refl X
  center := fun n => schemeSheafDef_75 (schemeDef_215 ι s hres hno aux_sym_4296 n).emb (s.center n)
  fld_1324 := fun n hn => of_scheme_lem_98 ι s hres hno aux_sym_4296 n hn

def schemeDef_104 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    s.obj n ⟶ (schemeDef_43 ι s hres hno aux_sym_4296).obj n :=
  (schemeDef_215 ι s hres hno aux_sym_4296 n).emb

@[simp]
theorem eq_of_scheme_lem_520 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (schemeDef_43 ι s hres hno aux_sym_4296).length = s.length := rfl

theorem eq_of_scheme_lem_409 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (schemeDef_43 ι s hres hno aux_sym_4296).obj 0 = X := rfl

theorem eq_of_scheme_lem_290 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    (schemeDef_43 ι s hres hno aux_sym_4296).isoZero = Iso.refl X := rfl

@[simp]
theorem of_scheme_lem_295 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    (schemeDef_43 ι s hres hno aux_sym_4296).center n =
      schemeSheafDef_75 (schemeDef_104 ι s hres hno aux_sym_4296 n) (s.center n) := rfl

theorem of_scheme_lem_423 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n ≤ s.length) :
    AlgebraicGeometry.IsNoetherian ((schemeDef_43 ι s hres hno aux_sym_4296).obj n) :=
  (schemeDef_215 ι s hres hno aux_sym_4296 n).fld_2340 hn

theorem of_scheme_lem_12 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    AlgebraicGeometry.IsClosedImmersion (schemeDef_104 ι s hres hno aux_sym_4296 n) :=
  (schemeDef_215 ι s hres hno aux_sym_4296 n).fld_1980

theorem eq_of_scheme_lem_436 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    schemeDef_104 ι s hres hno aux_sym_4296 0 = s.isoZero.hom ≫ ι := rfl

theorem of_scheme_lem_102 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) :
    schemeDef_104 ι s hres hno aux_sym_4296 (n + 1) ≫ (schemeDef_43 ι s hres hno aux_sym_4296).map n =
      s.map n ≫ schemeDef_104 ι s hres hno aux_sym_4296 n :=
  of_scheme_lem_159 hres hno s aux_sym_4296 n (schemeDef_215 ι s hres hno aux_sym_4296 n)

theorem of_scheme_lem_81 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) (n : ℕ) (hn : n < s.length) :
    (schemeDef_104 ι s hres hno aux_sym_4296 (n + 1)).ker =
      schemeSheafDef_9 ((schemeDef_43 ι s hres hno aux_sym_4296).map n)
        ((schemeDef_43 ι s hres hno aux_sym_4296).center n)
        (schemeDef_104 ι s hres hno aux_sym_4296 n).ker :=
  of_scheme_lem_436 hres hno s aux_sym_4296 n (schemeDef_215 ι s hres hno aux_sym_4296 n) hn

theorem of_scheme_lem_489 {S X : Scheme.{u}} (ι : S ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion ι] [AlgebraicGeometry.IsNoetherian X]
    (s : AuxStruct155 S) (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u})
    (aux_sym_4296 : ∀ i, i < s.length → ∀ T ∈ irreducibleComponents ↥(s.obj i),
        ¬ T ⊆ ((s.center i).support : Set ↥(s.obj i))) :
    AuxNs6746 ι s.auxDef_203 (schemeDef_43 ι s hres hno aux_sym_4296).auxDef_203 := by
  refine ⟨rfl, ⟨fun i _ => schemeDef_104 ι s hres hno aux_sym_4296 i,
    fun i _ => of_scheme_lem_12 ι s hres hno aux_sym_4296 i, ?_, ?_, ?_, ?_⟩⟩
  · show (s.isoZero.hom ≫ ι) ≫ 𝟙 X = s.isoZero.hom ≫ ι
    exact Category.comp_id _
  · intro i hi
    show schemeDef_104 ι s hres hno aux_sym_4296 (i + 1) ≫
        (schemeDef_43 ι s hres hno aux_sym_4296).auxDef_203.aux_sym_1013 i =
      s.auxDef_203.aux_sym_1013 i ≫ schemeDef_104 ι s hres hno aux_sym_4296 i
    rw [AuxStruct155.aux_eq_lem_15066, AuxStruct155.aux_eq_lem_15066]
    exact of_scheme_lem_102 ι s hres hno aux_sym_4296 i
  · intro i _
    rfl
  · intro i hi
    show (schemeDef_104 ι s hres hno aux_sym_4296 (i + 1)).ker =
      schemeSheafDef_9 ((schemeDef_43 ι s hres hno aux_sym_4296).auxDef_203.aux_sym_1013 i)
        ((schemeDef_43 ι s hres hno aux_sym_4296).auxDef_203.center i)
        (schemeDef_104 ι s hres hno aux_sym_4296 i).ker
    rw [AuxStruct155.aux_eq_lem_15066]
    exact of_scheme_lem_81 ι s hres hno aux_sym_4296 i hi

end AuxNs6572
