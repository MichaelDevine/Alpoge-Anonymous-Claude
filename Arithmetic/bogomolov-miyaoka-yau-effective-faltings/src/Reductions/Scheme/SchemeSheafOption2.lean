import Mathlib
import Reductions.Scheme.SchemeMvpolyMatrixEq
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafIdealLe4
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeSheafOptionLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

noncomputable def schemeSheafComapDef {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    (D.comap f).subscheme ⟶ D.subscheme :=
  Scheme.IdealSheafData.subschemeMap (D.comap f) D f (D.le_map_comap f)

theorem comap_eq_of_scheme_sheaf_lem_49 {V W : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData) :
    schemeSheafComapDef f D ≫ D.subschemeι = (D.comap f).subschemeι ≫ f := by
  simp [schemeSheafComapDef]

theorem comap_eq_of_scheme_sheaf_lem_66 {V W T : Scheme.{u}} (f : V ⟶ W) (D : W.IdealSheafData)
    (g : W ⟶ T) :
    schemeSheafComapDef f D ≫ D.subschemeι ≫ g = (D.comap f).subschemeι ≫ f ≫ g := by
  rw [← Category.assoc, comap_eq_of_scheme_sheaf_lem_49, Category.assoc]

structure SchemeSheafComapStruct4 (k : Type u) [Field k] : Prop where
  h_step_7993 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (J : W.IdealSheafData),
      AuxNs2963 J → AuxNs2963 (J.comap f)
  h_step_11038 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (D : W.IdealSheafData),
      IsOpenImmersion (schemeSheafComapDef f D)
  h_step_4080 :
    ∀ {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f]
      (p : W ⟶ Spec (CommRingCat.of k)) (D : W.IdealSheafData),
      schemeSheafDef_14 p D → schemeSheafDef_14 (f ≫ p) (D.comap f)

private theorem comap_eq_of_scheme_sheaf_lem_187 {V W : Scheme.{u}} (f : V ⟶ W) (Z : W.IdealSheafData) :
    ((Z.comap f).support : Set ↥V) = ⇑f.base ⁻¹' ((Z.support : Set ↥W)) := by
  rw [Scheme.IdealSheafData.support_comap]; rfl

private theorem eq_of_scheme_lem_211 {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (S : Set ↥C) :
    ⇑(a ≫ b).base ⁻¹' S = ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) := by
  ext w
  exact Iff.rfl

private theorem eq_of_scheme_lem_435 {A B C D : Scheme.{u}} {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C}
    {d : C ⟶ D} (e : a ≫ b = c ≫ d) (S : Set ↥D) :
    ⇑a.base ⁻¹' (⇑b.base ⁻¹' S) = ⇑c.base ⁻¹' (⇑d.base ⁻¹' S) := by
  rw [← eq_of_scheme_lem_211, ← eq_of_scheme_lem_211, e]

private theorem of_scheme_sheaf_lem_176 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : A.IdealSheafData} {m : ℕ}
    {h_step_6609 h_step_8906 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : AuxNs3813 A p₁ I₁ m h_step_6609 Z₁) (hp : p₁ = p₂) (hI : I₁ = I₂) (hM : h_step_6609 = h_step_8906)
    (aux_sym_5944 : Z₁ = Z₂) : AuxNs3813 A p₂ I₂ m h_step_8906 Z₂ := by
  subst hp; subst hI; subst hM; subst aux_sym_5944; exact h

private theorem of_scheme_sheaf_lem_301 {k : Type u} [Field k] {A : Scheme.{u}}
    {p₁ p₂ : A ⟶ Spec (CommRingCat.of k)} {N₁ N₂ : A.IdealSheafData} {μ : ℕ}
    {h_step_6609 h_step_8906 : Set ↥A} {Z₁ Z₂ : A.IdealSheafData}
    (h : AuxNs1066 A p₁ N₁ μ h_step_6609 Z₁) (hp : p₁ = p₂) (hN : N₁ = N₂) (hM : h_step_6609 = h_step_8906)
    (aux_sym_5944 : Z₁ = Z₂) : AuxNs1066 A p₂ N₂ μ h_step_8906 Z₂ := by
  subst hp; subst hN; subst hM; subst aux_sym_5944; exact h

private def schemeSheafComapDef_20 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    AuxNs3813 V (f ≫ p) (I.comap f) m (⇑f.base ⁻¹' Mem) (Z.comap f)

private def schemeSheafComapDef_10 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) : Prop :=
  ∀ (V : Scheme.{u}) (f : V ⟶ W), IsOpenImmersion f →
    AuxNs1066 V (f ≫ p) (N.comap f) μ (⇑f.base ⁻¹' Mem) (Z.comap f)

private theorem of_scheme_sheaf_lem_97 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    schemeSheafComapDef_20 W p I m Mem Z := by
  intro V f _hf
  refine AuxNs3813.ctorSchemeSheaf_3 ?_
  rw [comap_eq_of_scheme_sheaf_lem_187]
  exact Set.preimage_mono h

private theorem of_scheme_sheaf_lem_121 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : ((Z.support : Set ↥W)) ⊆ Mem) :
    schemeSheafComapDef_10 W p N μ Mem Z := by
  intro V f _hf
  refine AuxNs1066.ctorSchemeSheaf_3 ?_
  rw [comap_eq_of_scheme_sheaf_lem_187]
  exact Set.preimage_mono h

private theorem of_scheme_sheaf_lem_247 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (hm : 2 ≤ m) : schemeSheafComapDef_20 W p I m Mem Z := by
  intro V f _hf
  exact AuxNs3813.aux_sym_9646 hm

private theorem of_scheme_sheaf_lem_203 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h_step_53620 : 2 ≤ μ) : schemeSheafComapDef_10 W p N μ Mem Z := by
  intro V f _hf
  exact AuxNs1066.aux_sym_9646 h_step_53620

private theorem of_scheme_sheaf_lem_69 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (M N : W.IdealSheafData) (μ : ℕ) (hI : I = M * N)
    (hM : ((M.support : Set ↥W)) ⊆ Mem) (h_step_53620 : m ≤ μ)
    (aux_sym_5944 : ((Z.support : Set ↥W)) ⊆ aux_sym_2398 N μ) (ih : schemeSheafComapDef_10 W p N μ Mem Z) :
    schemeSheafComapDef_20 W p I m Mem Z := by
  intro V f hf
  refine AuxNs3813.ctorSchemeSheaf_2 (M.comap f) (N.comap f) μ ?_ ?_ h_step_53620 ?_ (ih V f hf)
  · rw [hI, Scheme.IdealSheafData.aux_sym_10190]
  · rw [comap_eq_of_scheme_sheaf_lem_187]
    exact Set.preimage_mono hM
  · rw [comap_eq_of_scheme_sheaf_lem_187]
    intro y hy
    rw [iff_of_sheaf_lem_16]
    exact le_trans ((iff_of_sheaf_lem_16 N μ (f.base y)).mp (aux_sym_5944 hy))
      (comap_le_of_scheme_sheaf_lem_20 f N y)

private theorem of_scheme_sheaf_lem_102 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      schemeSheafComapDef_20 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    schemeSheafComapDef_20 W p I m Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_eq_of_scheme_sheaf_lem_187] at h1
    exact h1
  refine AuxNs3813.localize (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine of_scheme_sheaf_lem_176 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact eq_of_scheme_lem_435 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem of_scheme_sheaf_lem_206 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support),
      schemeSheafComapDef_10 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
        (⇑(U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
    schemeSheafComapDef_10 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_eq_of_scheme_sheaf_lem_187] at h1
    exact h1
  refine AuxNs1066.ctorSchemeSheaf (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _) ?_
  intro y hy
  have e1 : (f ∣_ U (f.base y) (hsup y hy)) ≫ (U (f.base y) (hsup y hy)).ι
      = (f ⁻¹ᵁ U (f.base y) (hsup y hy)).ι ≫ f := morphismRestrict_ι ..
  refine of_scheme_sheaf_lem_301 (ih (f.base y) (hsup y hy) _ (f ∣_ U (f.base y) (hsup y hy))
    inferInstance) ?_ ?_ ?_ ?_
  · rw [← Category.assoc, e1, Category.assoc]
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  · exact eq_of_scheme_lem_435 e1 Mem
  · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]

private theorem comap_of_scheme_sheaf_lem_100 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (aux_sym_8701 : U'.toScheme.IdealSheafData)
    (h : schemeSheafDef_14 (U'.ι ≫ p) aux_sym_8701) :
    schemeSheafDef_14 ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)) (aux_sym_8701.comap (f ∣_ U')) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have h2 := aux_sym_7472.h_step_4080 (f ∣_ U') (U'.ι ≫ p) aux_sym_8701 h
  have aux_sym_755 : (f ∣_ U') ≫ (U'.ι ≫ p) = (f ⁻¹ᵁ U').ι ≫ (f ≫ p) := by
    rw [← Category.assoc, e1, Category.assoc]
  rwa [aux_sym_755] at h2

private theorem comap_subset_of_scheme_sheaf_lem_2 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (aux_sym_8701 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : ((K.comap U'.ι).support : Set ↥U'.toScheme) ⊆ ((aux_sym_8701.support : Set ↥U'.toScheme))) :
    ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme)) ⊆
      (((aux_sym_8701.comap (f ∣_ U')).support : Set ↥(f ⁻¹ᵁ U').toScheme)) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have aux_sym_6595 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [aux_sym_6595, comap_eq_of_scheme_sheaf_lem_187 (f ∣_ U') (K.comap U'.ι), comap_eq_of_scheme_sheaf_lem_187 (f ∣_ U') aux_sym_8701]
  exact Set.preimage_mono h

private theorem comap_of_scheme_sheaf_lem_90 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (aux_sym_8701 : U'.toScheme.IdealSheafData) (K : W.IdealSheafData)
    (h : IsOpen (⇑aux_sym_8701.subschemeι.base ⁻¹'
      (((K.comap U'.ι).support : Set ↥U'.toScheme)))) :
    IsOpen (⇑(aux_sym_8701.comap (f ∣_ U')).subschemeι.base ⁻¹'
      ((((K.comap f).comap (f ⁻¹ᵁ U').ι).support : Set ↥(f ⁻¹ᵁ U').toScheme))) := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have aux_sym_6595 : (K.comap f).comap (f ⁻¹ᵁ U').ι = (K.comap U'.ι).comap (f ∣_ U') := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, e1]
  rw [aux_sym_6595, comap_eq_of_scheme_sheaf_lem_187 (f ∣_ U') (K.comap U'.ι),
    eq_of_scheme_lem_435 (comap_eq_of_scheme_sheaf_lem_49 (f ∣_ U') aux_sym_8701).symm
      (((K.comap U'.ι).support : Set ↥U'.toScheme))]
  exact h.preimage (schemeSheafComapDef (f ∣_ U') aux_sym_8701).base.hom.continuous

private theorem comap_of_scheme_sheaf_lem_5 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {V W : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] (U' : W.Opens)
    (aux_sym_8701 : U'.toScheme.IdealSheafData) (aux_sym_1383 : aux_sym_8701.subscheme.IdealSheafData)
    (h : AuxNs2963 aux_sym_1383) :
    AuxNs2963 (aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U') aux_sym_8701)) := by
  have : IsOpenImmersion (schemeSheafComapDef (f ∣_ U') aux_sym_8701) :=
    aux_sym_7472.h_step_11038 (f ∣_ U') aux_sym_8701
  exact aux_sym_7472.h_step_7993 (schemeSheafComapDef (f ∣_ U') aux_sym_8701) aux_sym_1383 h

private theorem comap_mem_of_scheme_sheaf_lem_3 {V W : Scheme.{u}} (f : V ⟶ W) (U' : W.Opens)
    (aux_sym_8701 : U'.toScheme.IdealSheafData) (N : W.IdealSheafData) (Mem : Set ↥W)
    (aux_sym_1383 : aux_sym_8701.subscheme.IdealSheafData)
    (h : ∀ x : ↥aux_sym_8701.subscheme, (aux_sym_8701.subschemeι ≫ U'.ι).base x ∉ Mem →
      ∃ V₀ : aux_sym_8701.subscheme.Opens, x ∈ V₀ ∧
        aux_sym_1383.comap V₀.ι = ((N.comap U'.ι).comap aux_sym_8701.subschemeι).comap V₀.ι)
    (x : ↥(aux_sym_8701.comap (f ∣_ U')).subscheme)
    (hx : ((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x ∉ ⇑f.base ⁻¹' Mem) :
    ∃ V₁ : (aux_sym_8701.comap (f ∣_ U')).subscheme.Opens, x ∈ V₁ ∧
      (aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U') aux_sym_8701)).comap V₁.ι =
        (((N.comap f).comap (f ⁻¹ᵁ U').ι).comap
          (aux_sym_8701.comap (f ∣_ U')).subschemeι).comap V₁.ι := by
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : schemeSheafComapDef (f ∣_ U') aux_sym_8701 ≫ aux_sym_8701.subschemeι
      = (aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_eq_of_scheme_sheaf_lem_49 ..
  have aux_sym_7858 : schemeSheafComapDef (f ∣_ U') aux_sym_8701 ≫ aux_sym_8701.subschemeι ≫ U'.ι
      = (aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_step_256 : (aux_sym_8701.subschemeι ≫ U'.ι).base ((schemeSheafComapDef (f ∣_ U') aux_sym_8701).base x)
      = f.base (((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) :=
    congrArg (fun t : (aux_sym_8701.comap (f ∣_ U')).subscheme ⟶ W => t.base x) aux_sym_7858
  have hx' : (aux_sym_8701.subschemeι ≫ U'.ι).base ((schemeSheafComapDef (f ∣_ U') aux_sym_8701).base x) ∉ Mem := by
    intro hmem
    apply hx
    show f.base (((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base x) ∈ Mem
    rw [← h_step_256]
    exact hmem
  obtain ⟨V₀, h_step_13058, h_step_47763⟩ := h _ hx'
  refine ⟨(schemeSheafComapDef (f ∣_ U') aux_sym_8701) ⁻¹ᵁ V₀, h_step_13058, ?_⟩
  have hc := congrArg (fun K => Scheme.IdealSheafData.comap K
      ((schemeSheafComapDef (f ∣_ U') aux_sym_8701) ∣_ V₀)) h_step_47763
  have h_step_33036 : ((schemeSheafComapDef (f ∣_ U') aux_sym_8701) ⁻¹ᵁ V₀).ι ≫ schemeSheafComapDef (f ∣_ U') aux_sym_8701
      = ((schemeSheafComapDef (f ∣_ U') aux_sym_8701) ∣_ V₀) ≫ V₀.ι := (morphismRestrict_ι ..).symm
  have aux_sym_8291 : ((schemeSheafComapDef (f ∣_ U') aux_sym_8701) ⁻¹ᵁ V₀).ι ≫ (aux_sym_8701.comap (f ∣_ U')).subschemeι ≫
        (f ⁻¹ᵁ U').ι ≫ f
      = ((schemeSheafComapDef (f ∣_ U') aux_sym_8701) ∣_ V₀) ≫ V₀.ι ≫ aux_sym_8701.subschemeι ≫ U'.ι := by
    rw [← aux_sym_7858, ← Category.assoc, h_step_33036, Category.assoc]
  simp only [← Scheme.IdealSheafData.comap_comp] at hc ⊢
  rw [h_step_33036, aux_sym_8291]
  exact hc

private theorem comap_of_scheme_sheaf_lem_81 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {V W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} (f : V ⟶ W) [IsOpenImmersion f]
    (U' : W.Opens) (aux_sym_8701 : U'.toScheme.IdealSheafData) (Z : W.IdealSheafData) (μ : ℕ)
    (Mem : Set ↥W) (aux_sym_1383 : aux_sym_8701.subscheme.IdealSheafData)
    (h : schemeSheafComapDef_20 aux_sym_8701.subscheme (aux_sym_8701.subschemeι ≫ (U'.ι ≫ p)) aux_sym_1383 μ
      (⇑(aux_sym_8701.subschemeι ≫ U'.ι).base ⁻¹' Mem) ((Z.comap U'.ι).comap aux_sym_8701.subschemeι)) :
    AuxNs3813 (aux_sym_8701.comap (f ∣_ U')).subscheme
      ((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ ((f ⁻¹ᵁ U').ι ≫ (f ≫ p)))
      (aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U') aux_sym_8701)) μ
      (⇑((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι).base ⁻¹' (⇑f.base ⁻¹' Mem))
      (((Z.comap f).comap (f ⁻¹ᵁ U').ι).comap (aux_sym_8701.comap (f ∣_ U')).subschemeι) := by
  have hq : IsOpenImmersion (schemeSheafComapDef (f ∣_ U') aux_sym_8701) :=
    aux_sym_7472.h_step_11038 (f ∣_ U') aux_sym_8701
  have e1 : (f ∣_ U') ≫ U'.ι = (f ⁻¹ᵁ U').ι ≫ f := morphismRestrict_ι ..
  have e2 : schemeSheafComapDef (f ∣_ U') aux_sym_8701 ≫ aux_sym_8701.subschemeι
      = (aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ∣_ U') := comap_eq_of_scheme_sheaf_lem_49 ..
  have aux_sym_7858 : schemeSheafComapDef (f ∣_ U') aux_sym_8701 ≫ aux_sym_8701.subschemeι ≫ U'.ι
      = (aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι ≫ f := by
    rw [← Category.assoc, e2, Category.assoc, e1]
  have h_step_25258 : schemeSheafComapDef (f ∣_ U') aux_sym_8701 ≫ (aux_sym_8701.subschemeι ≫ U'.ι)
      = ((aux_sym_8701.comap (f ∣_ U')).subschemeι ≫ (f ⁻¹ᵁ U').ι) ≫ f := by
    rw [Category.assoc]; exact aux_sym_7858
  refine of_scheme_sheaf_lem_176 (h _ (schemeSheafComapDef (f ∣_ U') aux_sym_8701) hq) ?_ rfl ?_ ?_
  · have h5 := congrArg (fun t : (aux_sym_8701.comap (f ∣_ U')).subscheme ⟶ W => t ≫ p) aux_sym_7858
    simpa only [Category.assoc] using h5
  · exact eq_of_scheme_lem_435 h_step_25258 Mem
  · simp only [← Scheme.IdealSheafData.comap_comp]
    rw [aux_sym_7858]

private theorem of_scheme_sheaf_lem_258 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData}
    (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
    (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
    (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
    (hH : ∀ (z : ↥W) (hz : z ∈ Z.support), schemeSheafDef_14 ((U z hz).ι ≫ p) (H z hz))
    (h_step_3066 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (h_step_11640 : ∀ (z : ↥W) (hz : z ∈ Z.support),
      (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
        (((H z hz).support : Set ↥(U z hz).toScheme)))
    (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option (H z hz).subscheme.IdealSheafData)
    (h_step_55074 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
      IsOpen (⇑(H z hz).subschemeι.base ⁻¹'
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
    (h_step_53375 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = some aux_sym_1383 → AuxNs2963 aux_sym_1383)
    (h_step_12252 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = some aux_sym_1383 → ∀ x : ↥(H z hz).subscheme,
        ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
        ∃ V₀ : (H z hz).subscheme.Opens, x ∈ V₀ ∧
          aux_sym_1383.comap V₀.ι = ((N.comap (U z hz).ι).comap (H z hz).subschemeι).comap V₀.ι)
    (ih : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
      J z hz = some aux_sym_1383 →
      schemeSheafComapDef_20 (H z hz).subscheme ((H z hz).subschemeι ≫ ((U z hz).ι ≫ p)) aux_sym_1383 μ
        (⇑((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
        ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
    schemeSheafComapDef_10 W p N μ Mem Z := by
  intro V f hf
  have : IsOpenImmersion f := hf
  have hsup : ∀ (y : ↥V), y ∈ (Z.comap f).support → f.base y ∈ Z.support := by
    intro y hy
    have h1 : y ∈ ((Z.comap f).support : Set ↥V) := hy
    rw [comap_eq_of_scheme_sheaf_lem_187] at h1
    exact h1
  refine AuxNs1066.aux_sym_188 (fun y hy => f ⁻¹ᵁ U (f.base y) (hsup y hy))
    (fun y hy => hU _ _)
    (fun y hy => (H (f.base y) (hsup y hy)).comap (f ∣_ U (f.base y) (hsup y hy)))
    (fun y hy => comap_of_scheme_sheaf_lem_100 aux_sym_7472 f (U (f.base y) (hsup y hy))
      (H (f.base y) (hsup y hy)) (hH _ _))
    (fun y hy => comap_subset_of_scheme_sheaf_lem_2 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N
      (h_step_3066 _ _))
    (fun y hy => comap_subset_of_scheme_sheaf_lem_2 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_step_11640 _ _))
    (fun y hy => (J (f.base y) (hsup y hy)).map (fun aux_sym_1383 =>
      aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)))))
    ?_ ?_ ?_ ?_
  · intro y hy hnone
    have h_step_6023 : J (f.base y) (hsup y hy) = none := by
      cases aux_sym_5952 : J (f.base y) (hsup y hy) with
      | none => rfl
      | some aux_sym_1383 =>
          rw [aux_sym_5952] at hnone
          simp at hnone
    exact comap_of_scheme_sheaf_lem_90 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z
      (h_step_55074 _ _ h_step_6023)
  · intro y hy h_step_16579 hsome
    cases aux_sym_5952 : J (f.base y) (hsup y hy) with
    | none =>
        rw [aux_sym_5952] at hsome
        simp at hsome
    | some aux_sym_1383 =>
        rw [aux_sym_5952] at hsome
        have h_step_15536 : aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_16579 := Option.some.inj hsome
        subst h_step_15536
        exact comap_of_scheme_sheaf_lem_5 aux_sym_7472 f (U (f.base y) (hsup y hy))
          (H (f.base y) (hsup y hy)) aux_sym_1383 (h_step_53375 _ _ aux_sym_1383 aux_sym_5952)
  · intro y hy h_step_16579 hsome x hx
    cases aux_sym_5952 : J (f.base y) (hsup y hy) with
    | none =>
        rw [aux_sym_5952] at hsome
        simp at hsome
    | some aux_sym_1383 =>
        rw [aux_sym_5952] at hsome
        have h_step_15536 : aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_16579 := Option.some.inj hsome
        subst h_step_15536
        exact comap_mem_of_scheme_sheaf_lem_3 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) N Mem aux_sym_1383
          (h_step_12252 _ _ aux_sym_1383 aux_sym_5952) x hx
  · intro y hy h_step_16579 hsome
    cases aux_sym_5952 : J (f.base y) (hsup y hy) with
    | none =>
        rw [aux_sym_5952] at hsome
        simp at hsome
    | some aux_sym_1383 =>
        rw [aux_sym_5952] at hsome
        have h_step_15536 : aux_sym_1383.comap (schemeSheafComapDef (f ∣_ U (f.base y) (hsup y hy))
            (H (f.base y) (hsup y hy))) = h_step_16579 := Option.some.inj hsome
        subst h_step_15536
        exact comap_of_scheme_sheaf_lem_81 aux_sym_7472 f (U (f.base y) (hsup y hy)) (H (f.base y) (hsup y hy)) Z μ Mem
          aux_sym_1383 (ih _ _ aux_sym_1383 aux_sym_5952)

private theorem of_scheme_sheaf_lem_86 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) :
    schemeSheafComapDef_20 W p I m Mem Z :=
  AuxNs3813.rec (motive_1 := fun W p I m Mem Z _ => schemeSheafComapDef_20 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => schemeSheafComapDef_10 W p N μ Mem Z)
    (fun h => of_scheme_sheaf_lem_97 h)
    (fun hm => of_scheme_sheaf_lem_247 hm)
    (fun M N μ hI hM h_step_53620 aux_sym_5944 _ ih => of_scheme_sheaf_lem_69 M N μ hI hM h_step_53620 aux_sym_5944 ih)
    (fun U hU _ ih => of_scheme_sheaf_lem_102 U hU ih)
    (fun h => of_scheme_sheaf_lem_121 h)
    (fun h_step_53620 => of_scheme_sheaf_lem_203 h_step_53620)
    (fun U hU _ ih => of_scheme_sheaf_lem_206 U hU ih)
    (fun U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 _ ih =>
      of_scheme_sheaf_lem_258 aux_sym_7472 U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 ih)
    h

private theorem of_scheme_sheaf_lem_14 {k : Type u} [Field k] (aux_sym_7472 : SchemeSheafComapStruct4 k)
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs1066 W p N μ Mem Z) :
    schemeSheafComapDef_10 W p N μ Mem Z :=
  AuxNs1066.rec (motive_1 := fun W p I m Mem Z _ => schemeSheafComapDef_20 W p I m Mem Z)
    (motive_2 := fun W p N μ Mem Z _ => schemeSheafComapDef_10 W p N μ Mem Z)
    (fun h => of_scheme_sheaf_lem_97 h)
    (fun hm => of_scheme_sheaf_lem_247 hm)
    (fun M N μ hI hM h_step_53620 aux_sym_5944 _ ih => of_scheme_sheaf_lem_69 M N μ hI hM h_step_53620 aux_sym_5944 ih)
    (fun U hU _ ih => of_scheme_sheaf_lem_102 U hU ih)
    (fun h => of_scheme_sheaf_lem_121 h)
    (fun h_step_53620 => of_scheme_sheaf_lem_203 h_step_53620)
    (fun U hU _ ih => of_scheme_sheaf_lem_206 U hU ih)
    (fun U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 _ ih =>
      of_scheme_sheaf_lem_258 aux_sym_7472 U hU H hH h_step_3066 h_step_11640 J h_step_55074 h_step_53375 h_step_12252 ih)
    h

theorem AuxNs3813.comap_of_scheme_sheaf_lem_82 {k : Type u} [Field k]
    (aux_sym_7472 : SchemeSheafComapStruct4 k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    AuxNs3813 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  of_scheme_sheaf_lem_86 aux_sym_7472 h V f inferInstance

theorem AuxNs1066.comap_of_scheme_sheaf_lem_82 {k : Type u} [Field k]
    (aux_sym_7472 : SchemeSheafComapStruct4 k) {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs1066 W p N μ Mem Z)
    {V : Scheme.{u}} (f : V ⟶ W) [IsOpenImmersion f] :
    AuxNs1066 V (f ≫ p) (N.comap f) μ (f.base ⁻¹' Mem) (Z.comap f) :=
  of_scheme_sheaf_lem_14 aux_sym_7472 h V f inferInstance

theorem AuxNs3813.aux_decl_105 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z)
    (aux_sym_7472 : SchemeSheafComapStruct4 k) (U : W.Opens) :
    AuxNs3813 U.toScheme (U.ι ≫ p) (I.comap U.ι) m (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.comap_of_scheme_sheaf_lem_82 aux_sym_7472 U.ι

theorem AuxNs1066.aux_decl_105 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs1066 W p N μ Mem Z)
    (aux_sym_7472 : SchemeSheafComapStruct4 k) (U : W.Opens) :
    AuxNs1066 U.toScheme (U.ι ≫ p) (N.comap U.ι) μ (U.ι.base ⁻¹' Mem) (Z.comap U.ι) :=
  h.comap_of_scheme_sheaf_lem_82 aux_sym_7472 U.ι

end AuxNs6572
