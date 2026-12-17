import Mathlib
import Reductions.Scheme.SchemeSheafComapEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafNhds
import Reductions.Scheme.SchemeSheafContinuousDefs
import Reductions.Scheme.SchemeSheafContinuous
import Reductions.Scheme.SchemeSheafSubmoduleLe
import Reductions.Scheme.SchemeSheafComap11
import Reductions.Scheme.SchemeSheafSubmoduleMem2
import Reductions.Scheme.SchemeSheafOption2
import Reductions.Scheme.SchemeSheafOptionLe

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

namespace AuxNs2584

theorem aux_lem_13592 : schemeComapDef_3.{u} := by
  intro W T U T' hT'
  simp only [scheme_sheaf_eq_lem_7]
  exact scheme_sheaf_lem_9 U.ι T T' hT'

theorem aux_lem_9348 : SchemeSheafComapStruct3 (schemeSheafDef_74.{u}) :=
  aux_lem_32319 aux_lem_18209 aux_lem_30066 aux_lem_13592

private theorem scheme_eq_lem_91 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)), Smooth p →
      ∀ T : Closeds ↥W, IsIrreducible (T : Set ↥W) →
      Smooth ((schemeSheafDef_74 W T).subschemeι ≫ p) →
      (∀ E ∈ irreducibleComponents ↥W, ¬ E ⊆ (T : Set ↥W)) →
      ∀ x ∈ (T : Set ↥W), AuxNs6572.aux_sym_9990 (schemeSheafDef_74 W T) x = 1 := by
  intro k _ _ W p hp T hirr aux_sym_4595 hcomp x hx
  rw [scheme_sheaf_eq_lem_7] at aux_sym_4595 ⊢
  exact scheme_sheaf_eq_lem_11 p hp T hirr aux_sym_4595 hcomp x hx

private theorem scheme_lem_82 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens), Smooth p → Smooth (U.ι ≫ p) := by
  intro k _ _ W p U hp
  have : Smooth p := hp
  infer_instance

private theorem scheme_sheaf_eq_lem_3 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (H : (U.toScheme).IdealSheafData),
      schemeSheafDef_14 (U.ι ≫ p) H →
      ∀ (T : Closeds ↥W) (S : Closeds ↥(H.subscheme)),
        (S : Set ↥(H.subscheme)) = (H.subschemeι ≫ U.ι).base ⁻¹' (T : Set ↥W) →
        (U.ι.base ⁻¹' (T : Set ↥W)) ⊆ (H.support : Set ↥(U.toScheme)) →
        Smooth ((schemeSheafDef_74 W T).subschemeι ≫ p) →
        Smooth ((schemeSheafDef_74 H.subscheme S).subschemeι ≫ (H.subschemeι ≫ (U.ι ≫ p))) := by
  intro k _ _ W p U H hH T S hS h_step_32104 hT
  rw [scheme_sheaf_eq_lem_7] at hT ⊢
  exact scheme_sheaf_lem_13 p U H hH T S hS h_step_32104 hT

private theorem scheme_eq_lem_89 :
    ∀ (k : Type u) [Field k] [CharZero k] (W : Scheme.{u})
      (p : W ⟶ Spec (CommRingCat.of k)) (U : W.Opens) (T : Closeds ↥W)
      (S : Closeds ↥(U.toScheme)),
      (S : Set ↥(U.toScheme)) = U.ι.base ⁻¹' (T : Set ↥W) →
      Smooth ((schemeSheafDef_74 W T).subschemeι ≫ p) →
      Smooth ((schemeSheafDef_74 U.toScheme S).subschemeι ≫ (U.ι ≫ p)) := by
  intro k _ _ W p U T S hS hT
  rw [scheme_sheaf_eq_lem_7] at hT ⊢
  exact of_scheme_sheaf_lem_85 (U.ι ≫ p)
    (scheme_sheaf_lem_9 U.ι T S hS).symm
    (comap_of_scheme_sheaf_lem_72 U.ι
      (Scheme.IdealSheafData.vanishingIdeal T) p hT)

theorem aux_lem_31991 : SchemeSheafStruct (schemeSheafDef_74.{u}) where
  scheme_fld_11 := scheme_eq_lem_91
  scheme_fld_3 := scheme_lem_82
  scheme_fld_4 := scheme_sheaf_eq_lem_3
  scheme_fld_24 := scheme_eq_lem_89

theorem of_scheme_sheaf_lem_90 {k : Type u} [Field k] [CharZero k]
    {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
    {Mem : Set ↥W} {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) :
    schemeSheafDef_38 (schemeSheafDef_74.{u}) W p I m Mem Z :=
  of_scheme_sheaf_lem_110 aux_lem_9348 aux_lem_31991 h

end AuxNs2584

theorem aux_lem_16089 (k : Type u) [Field k] : SchemeSheafComapStruct4.{u} k := by
  refine ⟨?_, ?_, ?_⟩
  · intro V W f hf J aux_sym_5952
    have : IsOpenImmersion f := hf
    exact AuxNs2963.comap_of_scheme_sheaf_lem_82 aux_sym_5952 f
  · intro V W f hf D
    have : IsOpenImmersion f := hf
    exact AuxNs2584.scheme_of_sheaf_comap_lem f D (schemeSheafComapDef f D) (comap_eq_of_scheme_sheaf_lem_49 f D)
  · intro V W f hf p D hD
    have : IsOpenImmersion f := hf
    exact AuxNs2584.comap_of_scheme_sheaf_lem_37 f p D hD

theorem AuxNs3813.comap_of_scheme_sheaf_lem_61 {k : Type u} [Field k] {W : Scheme.{u}}
    {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ} {Mem : Set ↥W}
    {Z : W.IdealSheafData} (h : AuxNs3813 W p I m Mem Z) {V : Scheme.{u}} (f : V ⟶ W)
    [IsOpenImmersion f] :
    AuxNs3813 V (f ≫ p) (I.comap f) m (f.base ⁻¹' Mem) (Z.comap f) :=
  h.comap_of_scheme_sheaf_lem_82 (aux_lem_16089 k) f

end AuxNs6572

end
