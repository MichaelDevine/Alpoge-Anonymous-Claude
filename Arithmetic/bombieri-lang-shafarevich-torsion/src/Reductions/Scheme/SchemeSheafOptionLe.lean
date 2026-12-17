import Mathlib
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace AuxNs6572

mutual

inductive AuxNs3813 {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | ctorSchemeSheaf_3 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      AuxNs3813 W p I m Mem Z
  | aux_sym_9646 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (hm : 2 ≤ m) :
      AuxNs3813 W p I m Mem Z
  | ctorSchemeSheaf_2 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (M N : W.IdealSheafData) (μ : ℕ)
      (hI : I = M * N)
      (hM : (M.support : Set ↥W) ⊆ Mem)
      (h_step_53620 : m ≤ μ)
      (aux_sym_5944 : (Z.support : Set ↥W) ⊆ aux_sym_2398 N μ)
      (h_step_35614 : AuxNs1066 W p N μ Mem Z) :
      AuxNs3813 W p I m Mem Z
  | localize {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {I : W.IdealSheafData} {m : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_step_35614 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        AuxNs3813 (U z hz).toScheme ((U z hz).ι ≫ p) (I.comap (U z hz).ι) m
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      AuxNs3813 W p I m Mem Z

inductive AuxNs1066 {k : Type u} [Field k] :
    ∀ (W : Scheme.{u}), (W ⟶ Spec (CommRingCat.of k)) → W.IdealSheafData → ℕ →
      Set ↥W → W.IdealSheafData → Prop
  | ctorSchemeSheaf_3 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h : (Z.support : Set ↥W) ⊆ Mem) :
      AuxNs1066 W p N μ Mem Z
  | aux_sym_9646 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (h_step_53620 : 2 ≤ μ) :
      AuxNs1066 W p N μ Mem Z
  | ctorSchemeSheaf {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (h_step_35614 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        AuxNs1066 (U z hz).toScheme ((U z hz).ι ≫ p) (N.comap (U z hz).ι) μ
          ((U z hz).ι.base ⁻¹' Mem) (Z.comap (U z hz).ι)) :
      AuxNs1066 W p N μ Mem Z
  | aux_sym_188 {W : Scheme.{u}} {p : W ⟶ Spec (CommRingCat.of k)} {N : W.IdealSheafData} {μ : ℕ}
      {Mem : Set ↥W} {Z : W.IdealSheafData}
      (U : ∀ z : ↥W, z ∈ Z.support → W.Opens)
      (hU : ∀ (z : ↥W) (hz : z ∈ Z.support), z ∈ U z hz)
      (H : ∀ (z : ↥W) (hz : z ∈ Z.support), (U z hz).toScheme.IdealSheafData)
      (hH : ∀ (z : ↥W) (hz : z ∈ Z.support),
        schemeSheafDef_14 ((U z hz).ι ≫ p) (H z hz))
      (h_step_3066 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((N.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (h_step_11640 : ∀ (z : ↥W) (hz : z ∈ Z.support),
        (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme)) ⊆
          ((H z hz).support : Set ↥(U z hz).toScheme))
      (J : ∀ (z : ↥W) (hz : z ∈ Z.support), Option ((H z hz).subscheme.IdealSheafData))
      (h_step_55074 : ∀ (z : ↥W) (hz : z ∈ Z.support), J z hz = none →
        IsOpen ((H z hz).subschemeι.base ⁻¹'
          (((Z.comap (U z hz).ι).support : Set ↥(U z hz).toScheme))))
      (h_step_53375 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = some aux_sym_1383 → AuxNs2963 aux_sym_1383)
      (h_step_12252 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = some aux_sym_1383 →
        ∀ x : ↥(H z hz).subscheme,
          ((H z hz).subschemeι ≫ (U z hz).ι).base x ∉ Mem →
          ∃ V : (H z hz).subscheme.Opens, x ∈ V ∧
            aux_sym_1383.comap V.ι =
              (((N.comap (U z hz).ι).comap (H z hz).subschemeι)).comap V.ι)
      (h_step_22327 : ∀ (z : ↥W) (hz : z ∈ Z.support) (aux_sym_1383 : (H z hz).subscheme.IdealSheafData),
        J z hz = some aux_sym_1383 →
        AuxNs3813 (H z hz).subscheme ((H z hz).subschemeι ≫ (U z hz).ι ≫ p) aux_sym_1383 μ
          (((H z hz).subschemeι ≫ (U z hz).ι).base ⁻¹' Mem)
          ((Z.comap (U z hz).ι).comap (H z hz).subschemeι)) :
      AuxNs1066 W p N μ Mem Z

end

theorem AuxNs3813.of_scheme_sheaf_lem_257 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    AuxNs3813 W p I m Mem Z :=
  AuxNs3813.ctorSchemeSheaf_3 h

theorem AuxNs3813.of_scheme_sheaf_lem_303 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (I : W.IdealSheafData) (m : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (hm : 2 ≤ m) :
    AuxNs3813 W p I m Mem Z :=
  AuxNs3813.aux_sym_9646 hm

theorem AuxNs1066.of_scheme_sheaf_lem_257 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h : (Z.support : Set ↥W) ⊆ Mem) :
    AuxNs1066 W p N μ Mem Z :=
  AuxNs1066.ctorSchemeSheaf_3 h

theorem AuxNs1066.of_scheme_sheaf_lem_303 {k : Type u} [Field k] (W : Scheme.{u})
    (p : W ⟶ Spec (CommRingCat.of k)) (N : W.IdealSheafData) (μ : ℕ) (Mem : Set ↥W)
    (Z : W.IdealSheafData) (h_step_53620 : 2 ≤ μ) :
    AuxNs1066 W p N μ Mem Z :=
  AuxNs1066.aux_sym_9646 h_step_53620

end AuxNs6572
