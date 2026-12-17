import Mathlib
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_212 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    I.comap f = (I.subschemeι ≫ inv f).ker := by
  have : IsIso (Limits.pullback.snd f I.subschemeι) :=
    (IsPullback.of_hasPullback f I.subschemeι).flip.isIso_fst_of_isIso
  have hw : Limits.pullback.fst f I.subschemeι
      = Limits.pullback.snd f I.subschemeι ≫ I.subschemeι ≫ inv f := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id]
  unfold AlgebraicGeometry.Scheme.IdealSheafData.comap
  rw [hw, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem comap_eq_of_scheme_sheaf_lem_161 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    schemeSheafDef_75 f J = J.comap (inv f) := by
  rw [eq_of_scheme_sheaf_lem_244, comap_eq_of_scheme_sheaf_lem_212 (inv f) J, IsIso.inv_inv]

theorem comap_eq_of_scheme_sheaf_lem_14 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (I : B.IdealSheafData) :
    schemeSheafDef_75 f (I.comap f) = I := by
  rw [comap_eq_of_scheme_sheaf_lem_161, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.inv_hom_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem comap_eq_of_scheme_sheaf_lem_82 {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f]
    (J : A.IdealSheafData) :
    (schemeSheafDef_75 f J).comap f = J := by
  rw [comap_eq_of_scheme_sheaf_lem_161, ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
    IsIso.hom_inv_id, AlgebraicGeometry.Scheme.IdealSheafData.comap_id]

theorem eq_of_scheme_lem_69 {W A B : Scheme.{u}} (g : W ⟶ A) (w : A ⟶ B) :
    (g ≫ w).ker = schemeSheafDef_75 w g.ker := by
  rw [eq_of_scheme_sheaf_lem_244, AlgebraicGeometry.Scheme.Hom.ker_comp,
    AlgebraicGeometry.Scheme.Hom.ker_comp, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι]

private theorem comap_eq_of_scheme_sheaf_lem_71 {A B : Scheme.{u}} (w : A ⟶ B) [IsIso w]
    (I : B.IdealSheafData) :
    ∃ θ : (I.comap w).subscheme ≅ I.subscheme,
      θ.hom ≫ I.subschemeι = (I.comap w).subschemeι ≫ w := by
  have e1 : ((I.comap w).subschemeι ≫ w).ker = I := by
    rw [eq_of_scheme_lem_69, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      comap_eq_of_scheme_sheaf_lem_14]
  have e2 : (I.subschemeι ≫ inv w).ker = I.comap w := by
    rw [eq_of_scheme_lem_69, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι,
      comap_eq_of_scheme_sheaf_lem_161, IsIso.inv_inv]
  have h1 : I.subschemeι.ker ≤ ((I.comap w).subschemeι ≫ w).ker :=
    le_of_eq (by rw [e1, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  have h2 : (I.comap w).subschemeι.ker ≤ (I.subschemeι ≫ inv w).ker :=
    le_of_eq (by rw [e2, AlgebraicGeometry.Scheme.IdealSheafData.ker_subschemeι])
  refine ⟨⟨IsClosedImmersion.lift I.subschemeι ((I.comap w).subschemeι ≫ w) h1,
    IsClosedImmersion.lift (I.comap w).subschemeι (I.subschemeι ≫ inv w) h2, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono (I.comap w).subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · rw [← cancel_mono I.subschemeι, Category.assoc, IsClosedImmersion.lift_fac,
      ← Category.assoc, IsClosedImmersion.lift_fac, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id, Category.id_comp]
  · exact IsClosedImmersion.lift_fac ..

theorem comap_eq_of_scheme_sheaf_lem_150 {A B C : Scheme.{u}} (w : A ⟶ B) [IsIso w] (g : B ⟶ C)
    (I : B.IdealSheafData) :
    schemeSheafDef_75 (w ≫ g) (I.comap w) = schemeSheafDef_75 g I := by
  obtain ⟨θ, hθ⟩ := comap_eq_of_scheme_sheaf_lem_71 w I
  rw [eq_of_scheme_sheaf_lem_244 (w ≫ g) (I.comap w), eq_of_scheme_sheaf_lem_244 g I, ← Category.assoc, ← hθ,
    Category.assoc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

private theorem comap_eq_of_scheme_sheaf_lem_99 {A B : Scheme.{u}} (v : A ⟶ B) (I : B.IdealSheafData) :
    (I.comap v).support.compl = (TopologicalSpace.Opens.map v.base).obj I.support.compl := by
  ext x
  simp [AlgebraicGeometry.Scheme.IdealSheafData.support_comap]

private theorem eq_of_scheme_lem_315 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) (U : C.Opens) :
    (TopologicalSpace.Opens.map (f ≫ g).base).obj U
      = (TopologicalSpace.Opens.map f.base).obj ((TopologicalSpace.Opens.map g.base).obj U) := by
  ext x
  simp

private theorem eq_of_scheme_lem_476 {B : Scheme.{u}} (W : B.Opens) :
    (TopologicalSpace.Opens.map (𝟙 B : B ⟶ B).base).obj W = W := by
  ext x
  exact Iff.rfl

private theorem scheme_eq_lem_30 {A B : Scheme.{u}} (θ : A ≅ B) (V' : A.Opens) (V : B.Opens)
    (h_step_14616 : V' = (TopologicalSpace.Opens.map θ.hom.base).obj V) :
    ∃ c : (↑V' : Scheme.{u}) ≅ (↑V : Scheme.{u}), c.hom ≫ V.ι = V'.ι ≫ θ.hom := by
  have hcomp : (TopologicalSpace.Opens.map θ.inv.base).obj V'
      = (TopologicalSpace.Opens.map (θ.inv ≫ θ.hom).base).obj V := by
    rw [h_step_14616, eq_of_scheme_lem_315]
  have hle : V ≤ (TopologicalSpace.Opens.map θ.inv.base).obj V' :=
    le_of_eq (by rw [hcomp, Iso.inv_hom_id, eq_of_scheme_lem_476])
  refine ⟨⟨Scheme.Hom.resLE θ.hom V V' (le_of_eq h_step_14616),
    Scheme.Hom.resLE θ.inv V' V hle, ?_, ?_⟩, ?_⟩
  · rw [← cancel_mono V'.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Scheme.Hom.resLE_comp_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  · exact Scheme.Hom.resLE_comp_ι ..

private theorem eq_of_scheme_lem_56 {P Q T : Scheme.{u}} (c : Q ≅ P) (h₁ : P ⟶ T) (h₂ : Q ⟶ T)
    (hc : c.hom ≫ h₁ = h₂) : h₁.ker = h₂.ker := by
  rw [← hc, AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]

theorem eq_of_scheme_sheaf_lem_363 {X X₁ Y Y₁ : Scheme.{u}}
    (φ : X₁ ⟶ X) (ψ : Y₁ ⟶ Y) (u : X ⟶ Y) (u₁ : X₁ ⟶ Y₁) [IsIso u] [IsIso u₁]
    (hsq : u₁ ≫ ψ = φ ≫ u) (Z D : X.IdealSheafData) :
    schemeSheafDef_75 u₁ (schemeSheafDef_9 φ Z D)
      = schemeSheafDef_9 ψ (schemeSheafDef_75 u Z) (schemeSheafDef_75 u D) := by
  have hψ : ψ = inv u₁ ≫ φ ≫ u := by
    rw [← hsq, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  have hmaps : ψ ≫ inv u = inv u₁ ≫ φ := by
    rw [hψ, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  have aux_sym_7610 : ∀ I : X.IdealSheafData,
      (schemeSheafDef_75 u I).comap ψ = (I.comap φ).comap (inv u₁) := by
    intro I
    rw [comap_eq_of_scheme_sheaf_lem_161,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp,
      ← AlgebraicGeometry.Scheme.IdealSheafData.comap_comp, hmaps]
  obtain ⟨θ, hθ⟩ := comap_eq_of_scheme_sheaf_lem_71 (inv u₁) (D.comap φ)
  have h_step_14616 : (TopologicalSpace.Opens.map ((D.comap φ).comap (inv u₁)).subschemeι.base).obj
        ((Z.comap φ).comap (inv u₁)).support.compl
      = (TopologicalSpace.Opens.map θ.hom.base).obj
        ((TopologicalSpace.Opens.map (D.comap φ).subschemeι.base).obj
          (Z.comap φ).support.compl) := by
    rw [comap_eq_of_scheme_sheaf_lem_99, ← eq_of_scheme_lem_315, ← eq_of_scheme_lem_315, hθ]
  obtain ⟨c, hc⟩ := scheme_eq_lem_30 θ _ _ h_step_14616
  rw [eq_of_scheme_sheaf_lem_95, eq_of_scheme_sheaf_lem_95, comap_of_scheme_sheaf_lem_108,
    comap_of_scheme_sheaf_lem_108, comap_of_scheme_sheaf_lem_27, comap_of_scheme_sheaf_lem_27,
    aux_sym_7610 Z, aux_sym_7610 D, ← eq_of_scheme_lem_69]
  refine eq_of_scheme_lem_56 c _ _ ?_
  simp only [Category.assoc]
  rw [← Category.assoc c.hom, hc, Category.assoc, reassoc_of% hθ]
  simp

namespace AuxNs6746

theorem aux_lem_132 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (h : AuxNs6746 j aux_sym_2288 B) (he : B.AuxNs202 B') :
    AuxNs6746 j aux_sym_2288 B' := by
  obtain ⟨hlen, σ, hci, h0, aux_sym_5024, h_step_53513, aux_sym_5181⟩ := h
  obtain ⟨h_step_20847, e, he0, h_step_6548, h_step_17781⟩ := he
  have h_step_41013 : ∀ (i : ℕ) (hp : i + 1 ≤ B.length) (hq : i ≤ B.length),
      (e (i + 1) hp).hom ≫ B'.aux_sym_1013 i = B.aux_sym_1013 i ≫ (e i hq).hom :=
    fun i hp _ => h_step_6548 i hp
  have h_step_24587 : ∀ (i : ℕ) (hp : i < B.length) (hq : i ≤ B.length),
      (B'.center i).comap (e i hq).hom = B.center i := fun i hp _ => h_step_17781 i hp
  refine ⟨by omega, fun i hi => σ i hi ≫ (e i (by omega)).hom, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hci i hi
    infer_instance
  · have hgoal : (σ 0 (Nat.zero_le _) ≫ (e 0 (Nat.zero_le _)).hom) ≫ B'.isoZero.hom
        = aux_sym_2288.isoZero.hom ≫ j := by
      rw [Category.assoc, he0, h0]
    exact hgoal
  · intro i hi
    have h_step_16162 : i < B.length := by omega
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_step_16162).hom) ≫ B'.aux_sym_1013 i
        = aux_sym_2288.aux_sym_1013 i ≫ (σ i hi.le ≫ (e i h_step_16162.le).hom) := by
      rw [Category.assoc, h_step_41013 i h_step_16162 h_step_16162.le, ← Category.assoc, aux_sym_5024 i hi, Category.assoc]
    exact hgoal
  · intro i hi
    have h_step_16162 : i < B.length := by omega
    have hgoal : schemeSheafDef_75 (σ i hi.le ≫ (e i h_step_16162.le).hom) (aux_sym_2288.center i) = B'.center i := by
      rw [eq_of_scheme_sheaf_lem_282, ← h_step_53513 i hi, ← h_step_24587 i h_step_16162 h_step_16162.le,
        comap_eq_of_scheme_sheaf_lem_14]
    exact hgoal.symm
  · intro i hi
    have h_step_16162 : i < B.length := by omega
    have aux_sym_4296 : schemeSheafDef_75 (e i h_step_16162.le).hom (B.center i) = B'.center i := by
      rw [← h_step_24587 i h_step_16162 h_step_16162.le, comap_eq_of_scheme_sheaf_lem_14]
    have hgoal : (σ (i + 1) hi ≫ (e (i + 1) h_step_16162).hom).ker
        = schemeSheafDef_9 (B'.aux_sym_1013 i) (B'.center i)
            ((σ i hi.le ≫ (e i h_step_16162.le).hom).ker) := by
      rw [eq_of_scheme_lem_69, aux_sym_5181 i hi,
        eq_of_scheme_sheaf_lem_363 (B.aux_sym_1013 i) (B'.aux_sym_1013 i)
          (e i h_step_16162.le).hom (e (i + 1) h_step_16162).hom (h_step_41013 i h_step_16162 h_step_16162.le) (B.center i)
          ((σ i hi.le).ker),
        aux_sym_4296, eq_of_scheme_lem_69]
    exact hgoal

theorem of_scheme_lem_190 {S' S X : Scheme.{u}} (e : S' ⟶ S) [IsIso e]
    (j : S ⟶ X) [IsClosedImmersion j] (j' : S' ⟶ X) [IsClosedImmersion j']
    (hj : j' = e ≫ j)
    {h_step_41362 : AuxStruct71 S'} {aux_sym_2288 : AuxStruct71 S} {B : AuxStruct71 X}
    (hpb : AuxNs1146 e h_step_41362 aux_sym_2288) (h : AuxNs6746 j aux_sym_2288 B) :
    AuxNs6746 j' h_step_41362 B := by
  obtain ⟨h_step_20847, τ, h_step_31128, h_step_6604, h_step_5754⟩ := hpb
  obtain ⟨hlen, σ, hci, h0, aux_sym_5024, h_step_53513, aux_sym_5181⟩ := h
  have h_step_30010 : ∀ hp : (0 : ℕ) ≤ h_step_41362.length,
      τ 0 hp ≫ aux_sym_2288.isoZero.hom = h_step_41362.isoZero.hom ≫ e := fun _ => h_step_31128
  have hiso : ∀ (i : ℕ) (hi : i ≤ h_step_41362.length), IsIso (τ i hi) := by
    intro i
    induction i with
    | zero =>
        intro hi
        have h_step_45611 : τ 0 hi = h_step_41362.isoZero.hom ≫ e ≫ aux_sym_2288.isoZero.inv := by
          rw [← Category.assoc, ← h_step_30010 hi]
          simp
        rw [h_step_45611]
        infer_instance
    | succ n ih =>
        intro hi
        have hn : n < h_step_41362.length := by omega
        have := ih (by omega)
        exact (h_step_6604 n hn).isIso_fst_of_isIso
  refine ⟨by omega, fun i hi => τ i hi ≫ σ i (by omega), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := hiso i hi
    have := hci i (by omega)
    infer_instance
  · have hgoal : (τ 0 (Nat.zero_le _) ≫ σ 0 (Nat.zero_le _)) ≫ B.isoZero.hom
        = h_step_41362.isoZero.hom ≫ j' := by
      rw [hj, Category.assoc, h0, ← Category.assoc, h_step_31128, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < aux_sym_2288.length := by omega
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS) ≫ B.aux_sym_1013 i
        = h_step_41362.aux_sym_1013 i ≫ (τ i hi.le ≫ σ i hiS.le) := by
      rw [Category.assoc, aux_sym_5024 i hiS, ← Category.assoc, (h_step_6604 i hi).w, Category.assoc]
    exact hgoal
  · intro i hi
    have hiS : i < aux_sym_2288.length := by omega
    have := hiso i hi.le
    have hgoal : schemeSheafDef_75 (τ i hi.le ≫ σ i hiS.le) (h_step_41362.center i) = B.center i := by
      rw [h_step_5754 i hi, h_step_53513 i hiS]
      exact comap_eq_of_scheme_sheaf_lem_150 (τ i hi.le) (σ i hiS.le) (aux_sym_2288.center i)
    exact hgoal.symm
  · intro i hi
    have hiS : i < aux_sym_2288.length := by omega
    have := hiso (i + 1) hi
    have := hiso i hi.le
    have hgoal : (τ (i + 1) hi ≫ σ (i + 1) hiS).ker
        = schemeSheafDef_9 (B.aux_sym_1013 i) (B.center i) ((τ i hi.le ≫ σ i hiS.le).ker) := by
      rw [AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso,
        AlgebraicGeometry.Scheme.Hom.ker_comp_of_isIso]
      exact aux_sym_5181 i hiS
    exact hgoal

theorem of_scheme_lem_160 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    (aux_sym_2288 : AuxStruct71 S) (B : AuxStruct71 X)
    (hS : aux_sym_2288.length = 0) (hX : B.length = 0) :
    AuxNs6746 j aux_sym_2288 B := by
  have key : ∀ i : ℕ, i ≤ aux_sym_2288.length → i = 0 := fun i hi => by omega
  refine ⟨by omega, fun i hi =>
      eqToHom (congrArg aux_sym_2288.auxDef_136 (key i hi)) ≫ aux_sym_2288.isoZero.hom ≫ j ≫ B.isoZero.inv ≫
        eqToHom (congrArg B.auxDef_136 (key i hi).symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    infer_instance
  · simp
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)
  · intro i hi
    exact absurd hi (by omega)

theorem of_scheme_lem_165 {S X : Scheme.{u}} (j : S ⟶ X) [IsClosedImmersion j]
    {aux_sym_2288 : AuxStruct71 S} {B B' : AuxStruct71 X}
    (he : B.AuxNs202 B') (h : AuxNs6746 j aux_sym_2288 B) :
    AuxNs6746 j aux_sym_2288 B' :=
  aux_lem_132 j h he

end AuxNs6746

end AuxNs6572
