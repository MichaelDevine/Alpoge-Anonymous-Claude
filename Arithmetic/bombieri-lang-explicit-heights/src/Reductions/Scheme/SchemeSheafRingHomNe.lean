import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdealIff
import Reductions.Scheme.SchemeSheafMvpoly4
import Reductions.Scheme.SchemeSheafComap12
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafCompact
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeISup2
import Reductions.Scheme.SchemeMvpolyPolyLt
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafRingHom2
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal3
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdealEq6
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem ne_of_scheme_lem (X : Scheme.{u}) [Nonempty ↥X] :
    topologicalKrullDim ↥X ≠ ⊥ := by
  intro hb
  have hb' : Order.krullDim (IrreducibleCloseds ↥X) = ⊥ := hb
  have hE : IsEmpty (IrreducibleCloseds ↥X) := Order.krullDim_eq_bot_iff.mp hb'
  obtain ⟨x⟩ := ‹Nonempty ↥X›
  exact hE.false ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩

theorem le_of_scheme_lem_75 (X : Scheme.{u}) [Nonempty ↥X] : 1 ≤ schemeDef_59 X := by
  rw [eq_of_scheme_lem_418]
  obtain ⟨n, hn⟩ := WithBot.ne_bot_iff_exists.mp (ne_of_scheme_lem X)
  rw [← hn, aux_eq_lem_8081]
  exact Nat.le_add_left 1 _

theorem eq_zero_of_scheme_lem_9 (X : Scheme.{u}) [IsEmpty ↥X] : schemeDef_59 X = 0 := by
  have hE : IsEmpty (IrreducibleCloseds ↥X) := by
    constructor
    intro C
    obtain ⟨x, -⟩ := C.2.1
    exact isEmptyElim x
  have h : topologicalKrullDim ↥X = ⊥ := Order.krullDim_eq_bot_iff.mpr hE
  rw [eq_of_scheme_lem_418, h, aux_eq_zero_lem_1136]

private theorem nonempty_of_scheme_sheaf_lem_7 {X : Scheme.{u}} (D : X.IdealSheafData) :
    Nonempty (↥D.subscheme ≃ₜ ↥(Set.range ⇑D.subschemeι)) :=
  ⟨(Scheme.Hom.isClosedEmbedding D.subschemeι).toIsEmbedding.toHomeomorph⟩

private theorem of_scheme_sheaf_lem_136 {X : Scheme.{u}} (D : X.IdealSheafData) :
    IsClosed (Set.range ⇑D.subschemeι) :=
  (Scheme.Hom.isClosedEmbedding D.subschemeι).isClosed_range

theorem lt_of_scheme_sheaf_lem_3 (X : Scheme.{u}) [Nonempty ↥X]
    (hfin : topologicalKrullDim ↥X < ⊤) (D : X.IdealSheafData) (hD : AuxNs5008 D) :
    schemeDef_59 D.subscheme < schemeDef_59 X := by
  rcases isEmpty_or_nonempty ↥D.subscheme with hem | aux_sym_8036
  · have := hem
    rw [eq_zero_of_scheme_lem_9 D.subscheme]
    exact lt_of_lt_of_le Nat.zero_lt_one (le_of_scheme_lem_75 X)
  · have := aux_sym_8036
    obtain ⟨e⟩ := nonempty_of_scheme_sheaf_lem_7 D
    have hrange : Set.range ⇑D.subschemeι = (D.support : Set ↥X) :=
      Scheme.IdealSheafData.range_subschemeι D
    refine lt_of_scheme_lem_24 X D.subscheme (Set.range ⇑D.subschemeι)
      (of_scheme_sheaf_lem_136 D) ?_ ?_ hfin e
    · exact Set.range_nonempty _
    · intro C hC hsub
      rw [hrange] at hsub
      exact hD.subset_of_scheme_sheaf_lem_24 hC hsub

theorem aux_subset_lem_198 {X : Type u} [TopologicalSpace X]
    [NoetherianSpace X] (P : Set X) : IsOpen {x : X | connectedComponent x ⊆ P} := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  refine ⟨connectedComponent x, ?_, aux_lem_23774 X x,
    mem_connectedComponent⟩
  intro y hy
  show connectedComponent y ⊆ P
  rw [← connectedComponent_eq hy]
  exact hx

theorem subset_of_scheme_sheaf_lem_6 (X : Scheme.{u})
    [AlgebraicGeometry.IsNoetherian X] (D : X.IdealSheafData) (P : Set ↥X) :
    IsOpen {x : ↥D.subscheme | connectedComponent x ⊆ ⇑D.subschemeι ⁻¹' P} := by
  have := AuxNs6572.of_scheme_sheaf_lem_38 D
  exact aux_subset_lem_198 _

theorem aux_lem_3179 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (_hm : 1 ≤ T.mult)
    (s : T.AuxNs274) : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140 :=
  AuxNs4161.aux_lem_9670 aux_lem_22218 hV s

theorem aux_sym_4263 (T : AuxNs6492.{u}) (hV : T.AuxNs91) (j : ℕ)
    (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult} := by
  have := hV.aux_lem_606
  have hN : NoetherianSpace ↥T.scheme := inferInstance
  obtain ⟨e⟩ := nonempty_of_scheme_sheaf_lem_7 (T.boundary.get ⟨j, hj⟩)
  have : NoetherianSpace ↥(T.boundary.get ⟨j, hj⟩).subscheme :=
    noetherianSpace_of_surjective _ e.symm.continuous e.symm.surjective
  exact aux_subset_lem_198 _

theorem aux_subset_lem_41 (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] (j : ℕ) (hj : j < T.boundary.length) :
    IsOpen {x : ↥(T.boundary.get ⟨j, hj⟩).subscheme |
      connectedComponent x ⊆
        ⇑(T.boundary.get ⟨j, hj⟩).subschemeι ⁻¹' aux_sym_2398 T.ideal T.mult} :=
  subset_of_scheme_sheaf_lem_6 T.scheme
    (T.boundary.get ⟨j, hj⟩) (aux_sym_2398 T.ideal T.mult)

private theorem aux_mem_lem_522 (T : AuxNs6492.{u}) (j : ℕ) (hj : j < T.boundary.length) :
    T.boundary.get ⟨j, hj⟩ ∈ T.boundary := by
  simp

theorem aux_sym_2603 (T : AuxNs6492.{u}) (hV : T.AuxNs91)
    (aux_sym_8036 : (aux_sym_2398 T.ideal T.mult).Nonempty) (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData) :
    (aux_sym_694.sheafListComapDef T j hj I₀ E₀).dim < T.dim := by
  obtain ⟨x, -⟩ := aux_sym_8036
  have : Nonempty ↥T.scheme := ⟨x⟩
  have aux_sym_4289 : schemeSheafDef_14 T.aux_sym_535 (T.boundary.get ⟨j, hj⟩) :=
    hV.aux_sym_2968.1 _ (aux_mem_lem_522 T j hj)
  have h_step_47782 : AuxNs5008 (T.boundary.get ⟨j, hj⟩) := aux_sym_4289.1
  have hlt := lt_of_scheme_sheaf_lem_3 T.scheme
    hV.aux_lt_lem_893 (T.boundary.get ⟨j, hj⟩) h_step_47782
  exact hlt

structure AuxNs6865 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) : Prop where
  fld_428 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 → T.auxDef_7325 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      ∃ J : T.scheme.IdealSheafData,
        aux_sym_694.schemeSheafDef_33 T j hj ^ T.mult * J = T.ideal
  fld_1028 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary
  fld_2722 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        (AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).AuxNs5738
          T.aux_sym_535 T.ideal T.mult T.boundary
  aux_sym_7963 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)
  fld_2452 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91
  fld_1679 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ → (aux_sym_694.auxDef_6088 T j hj).AuxNs91
  fld_1084 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ∀ x : ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).obj i),
          aux_sym_9990 ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
            (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  fld_2032 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length + 1 →
        ∀ x : ↥((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).obj i),
          aux_sym_9990 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
            (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult i) x
            ≤ (T.mult : ℕ∞)
  aux_sym_8913 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        aux_sym_2398 (s.ideal s.length) T.mult = (∅ : Set ↥(s.auxDef_136 s.length)) →
        (aux_sym_2398 ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult s.length) T.mult ∩
            ((Scheme.Hom.ker (aux_sym_694.sheafListDef_3 hres hno T j hj
                (aux_sym_694.sheafComapDef_5 T) (aux_sym_694.sheafListComapDef_2 T) s hpr
                s.length)).support :
              Set ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
                (aux_sym_694.sheafListComapDef_2 T) s hpr).obj s.length))) = ∅
  aux_sym_9831 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140),
        aux_sym_2398 (s.ideal s.length) T.mult = (∅ : Set ↥(s.auxDef_136 s.length)) →
        (aux_sym_2398 ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
                (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                  (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult
              (s.length + 1)) T.mult ∩
            ((Scheme.Hom.ker (aux_sym_694.sheafListDef_3 hres hno T j hj
                (aux_sym_694.sheafComapDef T j hj) (aux_sym_694.sheafListComapDef_6 T j hj) s hpr
                s.length)).support :
              Set ↥((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr).obj s.length))) = ∅
  scheme_fld_13 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140)
        (hc' : d'.schemeDef_140),
        AuxNs3978 ψ d'.auxDef_203 d.auxDef_203 →
        AuxNs3978 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
          (schemeDef_43 σ d hres hno hc).auxDef_203
  scheme_fld_6 : ∀ (X Y S S' : Scheme.{u}) (σ : S ⟶ X) (σ' : S' ⟶ Y)
      (φ : Y ⟶ X) (ψ : S' ⟶ S) [AlgebraicGeometry.IsClosedImmersion σ]
      [AlgebraicGeometry.IsClosedImmersion σ'] [AlgebraicGeometry.Flat φ]
      [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y],
      IsPullback σ' ψ φ σ →
      ∀ (d : AuxStruct155 S) (d' : AuxStruct155 S') (hc : d.schemeDef_140)
        (hc' : d'.schemeDef_140),
        AuxNs1146 ψ d'.auxDef_203 d.auxDef_203 →
        AuxNs1146 φ (schemeDef_43 σ' d' hres hno hc').auxDef_203
          (schemeDef_43 σ d hres hno hc).auxDef_203
  fld_1864 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤ → (aux_sym_694.auxDef_12070 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_12070 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ((aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4 T.ideal T.mult i).comap
            (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef_5 T)
              (aux_sym_694.sheafListComapDef_2 T) s hpr i) = s.ideal i
  fld_1155 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91), T.auxDef_7325 →
    T.auxDef_9185 hV.fld_2769 → ∀ (j : ℕ) (hj : j < T.boundary.length),
      aux_sym_694.schemeSheafDef_33 T j hj ≠ ⊤ →
      ∀ (hb : AuxNs5124 (𝟙 T.scheme) (aux_sym_694.schemeSheafDef_33 T j hj)),
      (aux_sym_694.auxDef_6088 T j hj).AuxNs91 →
      ∀ [AlgebraicGeometry.IsNoetherian T.scheme] (s : (aux_sym_694.auxDef_6088 T j hj).AuxNs274)
        (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) (i : ℕ),
        i ≤ s.length →
        ((AuxStruct155.sheaf_aux (aux_sym_694.schemeSheafDef_33 T j hj) hb
              (aux_sym_694.sheafListDef_11 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
                (aux_sym_694.sheafListComapDef_6 T j hj) s hpr)).schemeSheafComapDef_4 T.ideal T.mult
              (i + 1)).comap
            (aux_sym_694.sheafListDef_3 hres hno T j hj (aux_sym_694.sheafComapDef T j hj)
              (aux_sym_694.sheafListComapDef_6 T j hj) s hpr i) = s.ideal i
  fld_2515 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (L : Type u) [Field L] [CharZero L] (f : T.base →+* L), (T.aux_sym_125 L f).AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.aux_sym_125 L f).boundary.length),
      aux_sym_694.schemeSheafDef_33 (T.aux_sym_125 L f) j hj' =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap
          (pullback.fst T.aux_sym_535 (schemeRingHomDef_25 T.base L f))
  fld_1061 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
      [AlgebraicGeometry.Smooth h], h ≫ T.aux_sym_535 = q →
      (T.aux_sym_1880 Y q h).AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (hj' : j < (T.aux_sym_1880 Y q h).boundary.length),
      aux_sym_694.schemeSheafDef_33 (T.aux_sym_1880 Y q h) j hj' =
        (aux_sym_694.schemeSheafDef_33 T j hj).comap h
  aux_sym_7108 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length)
      (J : (T.boundary.get ⟨j, hj⟩).subscheme.IdealSheafData), T.mult = 1 →
      (T.subst (T.boundary.get ⟨j, hj⟩).subscheme
          ((T.boundary.get ⟨j, hj⟩).subschemeι ≫ T.aux_sym_535) J
          ((T.boundary.eraseIdx j).map
            (fun D => D.comap (T.boundary.get ⟨j, hj⟩).subschemeι))).AuxNs91 →
      T.ideal = schemeSheafDef_75 (T.boundary.get ⟨j, hj⟩).subschemeι J →
      aux_sym_694.schemeSheafDef_33 T j hj = ⊤
  fld_1854 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AlgebraicGeometry.Smooth
        ((aux_sym_694.schemeSheafDef_33 T j hj).subschemeι ≫ T.aux_sym_535)
  aux_sym_6935 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      AuxNs3933 T.aux_sym_535 (aux_sym_694.schemeSheafDef_33 T j hj) T.boundary
  fld_2541 : ∀ (T : AuxNs6492.{u}), T.AuxNs91 →
    ∀ (j : ℕ) (hj : j < T.boundary.length),
      (((aux_sym_694.schemeSheafDef_33 T j hj).support : Set ↥T.scheme)) ⊆
        aux_sym_2398 T.ideal T.mult

theorem AuxNs6865.toAuxStruct299 {hres : AuxNs5746.{u}}
    {hno : schemeSheafDef_62.{u}} (h : AuxNs6865 hres hno) :
    SchemeSheafRingHomStruct2 hres hno where
  fld_428 := h.fld_428
  fld_1028 := h.fld_1028
  fld_2722 := h.fld_2722
  aux_sym_7963 := h.aux_sym_7963
  aux_sym_2603 := fun T hV aux_sym_8036 j hj I₀ E₀ => aux_sym_2603 T hV aux_sym_8036 j hj I₀ E₀
  fld_2452 := h.fld_2452
  fld_1679 := h.fld_1679
  fld_1084 := h.fld_1084
  fld_2032 := h.fld_2032
  aux_sym_8913 := h.aux_sym_8913
  aux_sym_9831 := h.aux_sym_9831
  fld_1606 := fun T hV hm s => aux_lem_3179 T hV hm s
  scheme_fld_13 := h.scheme_fld_13
  scheme_fld_6 := h.scheme_fld_6
  fld_1864 := h.fld_1864
  fld_1155 := h.fld_1155
  fld_2515 := h.fld_2515
  fld_1061 := h.fld_1061
  aux_sym_7108 := h.aux_sym_7108
  aux_sym_4263 := fun T hV j hj => aux_sym_4263 T hV j hj
  fld_1854 := h.fld_1854
  aux_sym_6935 := h.aux_sym_6935
  fld_2541 := h.fld_2541

end AuxNs6572

end
