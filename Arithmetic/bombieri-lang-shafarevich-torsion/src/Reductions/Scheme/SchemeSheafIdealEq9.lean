import Mathlib
import Reductions.Scheme.SchemeSheafIdeal16
import Reductions.Scheme.SchemeSheafIdeal13
import Reductions.Scheme.SchemeSheafIdeal21
import Reductions.Scheme.SchemeSheafFinsetDefs2
import Reductions.Scheme.SchemeSheafMvpolyEq4
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafMvpoly5
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

private theorem eq_of_scheme_lem_47 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (V : U.toScheme.Opens) :
    (V.ι ≫ c.map) ≫ schemeDef_107 k m = V.ι ≫ (U.ι ≫ p) := by
  rw [Category.assoc, c.fld_2632]

private theorem of_scheme_lem_381 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (V : U.toScheme.Opens) :
    AlgebraicGeometry.Etale (V.ι ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.fld_2378
  infer_instance

def AuxNs4495.schemeDef_75 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (V : U.toScheme.Opens) : AuxNs4495 (U.ι ≫ p) V m where
  map := V.ι ≫ c.map
  fld_2632 := eq_of_scheme_lem_47 c V
  fld_2378 := of_scheme_lem_381 c V

@[simp]
theorem AuxNs4495.eq_of_scheme_lem_314 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (V : U.toScheme.Opens) :
    (c.schemeDef_75 V).map = V.ι ≫ c.map := rfl

theorem AuxNs4495.eq_of_scheme_finset_lem_5 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (V : U.toScheme.Opens) (T : Finset (Fin m)) :
    schemeSheafComapDef_13 (c.finsetDef_119 T) V = (c.schemeDef_75 V).finsetDef_119 T := by
  simp only [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2, AuxNs4495.eq_of_scheme_lem_314,
    Scheme.IdealSheafData.comap_comp]

theorem AuxNs4495.ideal_eq_of_scheme_finset_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (T : Finset (Fin m)) :
    (c.finsetDef_119 T).ideal ⟨V, hV⟩ = Ideal.span ((c.schemeDef_75 V).aux_sym_271 '' ↑T) := by
  exact AuxNs4495.ideal_eq_of_sheaf_finset_lem (c.schemeDef_75 V) hV (c.finsetDef_119 T) T
    (c.eq_of_scheme_finset_lem_5 V T)

theorem AuxNs4495.ideal_eq_of_scheme_lem_4 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    {V : U.toScheme.Opens} (hV : IsAffineOpen V) (i : Fin m) :
    (c.finsetDef_119 {i}).ideal ⟨V, hV⟩ = Ideal.span {(c.schemeDef_75 V).aux_sym_271 i} := by
  rw [c.ideal_eq_of_scheme_finset_lem hV {i}, Finset.coe_singleton, Set.image_singleton]

theorem AuxNs4495.eq_of_scheme_lem_76 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (schemeSheafDef_15 (c.finsetDef_119 {s})
      (c.finsetDef_119 {j} * c.finsetDef_119 {s}))] :
    auxDef_72 (c.finsetDef_119 {s}) (c.finsetDef_119 {j} * c.finsetDef_119 {s}) = c.finsetDef_119 {j} := by
  have key : ∀ V : U.toScheme.affineOpens,
      (auxDef_72 (c.finsetDef_119 {s}) (c.finsetDef_119 {j} * c.finsetDef_119 {s})).ideal V =
        (c.finsetDef_119 {j}).ideal V := by
    intro V
    have ht : (c.finsetDef_119 {s}).ideal V = Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 s} :=
      c.ideal_eq_of_scheme_lem_4 V.2 s
    have hu : (c.finsetDef_119 {j}).ideal V = Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 j} :=
      c.ideal_eq_of_scheme_lem_4 V.2 j
    have h_step_39332 : (c.finsetDef_119 {j} * c.finsetDef_119 {s}).ideal V =
        Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 s} * (c.finsetDef_119 {j}).ideal V := by
      rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ht]
      exact mul_comm _ _
    have aux_sym_5952 : ∀ g : Γ(U.toScheme, V.1),
        (c.schemeDef_75 V.1).aux_sym_271 s * g ∈ (c.finsetDef_119 {j}).ideal V →
          g ∈ (c.finsetDef_119 {j}).ideal V := by
      intro g hg
      rw [hu] at hg ⊢
      exact ideal_mem_lem_29 V.2 (c.schemeDef_75 V.1) hjs g hg
    exact eq_of_scheme_sheaf_lem_67 _ _ V _ ht _ h_step_39332 aux_sym_5952
  exact Scheme.IdealSheafData.ext (funext key)

theorem AuxNs4495.eq_of_scheme_lem_461 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m) (s : Fin m)
    [QuasiCompact (schemeSheafDef_15 (c.finsetDef_119 {s}) (c.finsetDef_119 {s}))] :
    auxDef_72 (c.finsetDef_119 {s}) (c.finsetDef_119 {s}) = ⊤ := by
  have key : ∀ V : U.toScheme.affineOpens,
      (auxDef_72 (c.finsetDef_119 {s}) (c.finsetDef_119 {s})).ideal V = ⊤ := by
    intro V
    have ht : (c.finsetDef_119 {s}).ideal V = Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 s} :=
      c.ideal_eq_of_scheme_lem_4 V.2 s
    exact eq_of_scheme_sheaf_lem_13 (c.finsetDef_119 {s}) (c.finsetDef_119 {s}) V
      ((c.schemeDef_75 V.1).aux_sym_271 s) ht 1 (by simp [ht])
  ext V
  simp [key V, Scheme.IdealSheafData.ideal_top, Pi.top_apply]

private theorem ideal_mem_of_scheme_lem {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ}
    (hU : IsAffineOpen U) (c : AuxNs4495 p U m) {j s : Fin m} (hjs : j ≠ s) :
    ∀ (n : ℕ) (x : ↑(X.presheaf.obj (op U))),
      c.aux_sym_271 s ^ n * x ∈ Ideal.span {c.aux_sym_271 j} → x ∈ Ideal.span {c.aux_sym_271 j} := by
  intro n
  induction n with
  | zero =>
      intro x hx
      simpa using hx
  | succ n ih =>
      intro x hx
      refine ideal_mem_lem_29 hU c hjs x (ih (c.aux_sym_271 s * x) ?_)
      have h : c.aux_sym_271 s ^ n * (c.aux_sym_271 s * x) = c.aux_sym_271 s ^ (n + 1) * x := by ring
      rw [h]
      exact hx

theorem AuxNs4495.eq_of_scheme_lem_484 {X : Scheme.{u}} {k : Type u} [Field k]
    {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {m : ℕ} (c : AuxNs4495 p U m)
    (j s : Fin m) (hjs : j ≠ s)
    [QuasiCompact (schemeSheafDef_15 (c.finsetDef_119 {s}) (c.finsetDef_119 {j}))] :
    auxDef_72 (c.finsetDef_119 {s}) (c.finsetDef_119 {j}) = c.finsetDef_119 {j} := by
  ext V f
  have hVs : (c.finsetDef_119 {s}).ideal V = Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 s} :=
    c.ideal_eq_of_scheme_lem_4 V.2 s
  have h_step_1482 : (c.finsetDef_119 {j}).ideal V = Ideal.span {(c.schemeDef_75 V.1).aux_sym_271 j} :=
    c.ideal_eq_of_scheme_lem_4 V.2 j
  rw [iff_of_scheme_sheaf_lem_28 (c.finsetDef_119 {s}) (c.finsetDef_119 {j}) V
      ((c.schemeDef_75 V.1).aux_sym_271 s) hVs f, h_step_1482]
  constructor
  · rintro ⟨n, hn⟩
    exact ideal_mem_of_scheme_lem V.2 (c.schemeDef_75 V.1) hjs n f hn
  · intro hf
    exact ⟨0, by simpa using hf⟩

namespace AuxNs2135

variable {X X₁ : Scheme.{u}} {k : Type u} [Field k]
  {p : X ⟶ Spec (CommRingCat.of k)} {π : X₁ ⟶ X} {U : X.Opens} {m : ℕ}
  {c : AuxNs4495 p U m} {S : Finset (Fin m)} {s : Fin m}

theorem eq_of_sheaf_lem_14 (B : AuxNs2135 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (j : Fin m) (hj : j ∈ S) (hjs : j ≠ s)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain = B.aux_sym_7565.finsetDef_119 {j} := by
  have h_step_34479 : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeSheafComapDef_18 π Z D))
  have hE : schemeSheafComapDef_13 (Z.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} := by
    have h := B.eq_of_sheaf_lem_3 Z hs aux_sym_5944
    rwa [comap_eq_of_scheme_sheaf_lem_77] at h
  have h_step_3241 : schemeSheafComapDef_13 (D.comap π) B.domain =
      B.aux_sym_7565.finsetDef_119 {j} * B.aux_sym_7565.finsetDef_119 {s} :=
    B.comap_of_sheaf_lem_13 D j hj hjs hD
  have hq := of_scheme_sheaf_lem_35 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_3241] at hq
  have := hq
  rw [comap_eq_of_scheme_sheaf_lem_8, eq_of_scheme_sheaf_lem_154 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_3241]
  exact B.aux_sym_7565.eq_of_scheme_lem_76 j s hjs

theorem eq_of_sheaf_lem_29 (B : AuxNs2135 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {s}) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain = ⊤ := by
  have h_step_34479 : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeSheafComapDef_18 π Z D))
  have hE : schemeSheafComapDef_13 (Z.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} := by
    have h := B.eq_of_sheaf_lem_3 Z hs aux_sym_5944
    rwa [comap_eq_of_scheme_sheaf_lem_77] at h
  have h_step_3241 : schemeSheafComapDef_13 (D.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} :=
    B.comap_eq_of_sheaf_lem_23 D hD
  have hq := of_scheme_sheaf_lem_35 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_3241] at hq
  have := hq
  rw [comap_eq_of_scheme_sheaf_lem_8, eq_of_scheme_sheaf_lem_154 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_3241]
  exact B.aux_sym_7565.eq_of_scheme_lem_461 s

theorem eq_of_sheaf_lem_37 (B : AuxNs2135 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (j : Fin m) (hj : j ∉ S)
    (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain = B.aux_sym_7565.finsetDef_119 {j} := by
  have h_step_34479 : QuasiCompact (schemeSheafDef_15 (Z.comap π) (D.comap π)) :=
    inferInstanceAs (QuasiCompact (schemeSheafComapDef_18 π Z D))
  have hjs : j ≠ s := by
    rintro rfl
    exact hj hs
  have hE : schemeSheafComapDef_13 (Z.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {s} := by
    have h := B.eq_of_sheaf_lem_3 Z hs aux_sym_5944
    rwa [comap_eq_of_scheme_sheaf_lem_77] at h
  have h_step_3241 : schemeSheafComapDef_13 (D.comap π) B.domain = B.aux_sym_7565.finsetDef_119 {j} :=
    B.comap_eq_of_sheaf_lem_14 D j hj hD
  have hq := of_scheme_sheaf_lem_35 (Z.comap π) (D.comap π) B.domain
  rw [hE, h_step_3241] at hq
  have := hq
  rw [comap_eq_of_scheme_sheaf_lem_8, eq_of_scheme_sheaf_lem_154 (Z.comap π) (D.comap π) B.domain,
    hE, h_step_3241]
  exact B.aux_sym_7565.eq_of_scheme_lem_484 j s hjs

theorem eq_of_sheaf_lem_51 (B : AuxNs2135 π c S s)
    (Z D : X.IdealSheafData) [QuasiCompact (schemeSheafComapDef_18 π Z D)]
    (hs : s ∈ S) (aux_sym_5944 : schemeSheafComapDef_13 Z U = c.finsetDef_119 S)
    (j : Fin m) (hD : schemeSheafComapDef_13 D U = c.finsetDef_119 {j}) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain =
      if j = s then ⊤ else B.aux_sym_7565.finsetDef_119 {j} := by
  by_cases hj : j = s
  · rw [if_pos hj]
    have hD' : schemeSheafComapDef_13 D U = c.finsetDef_119 {s} := by rw [hD, hj]
    exact B.eq_of_sheaf_lem_29 Z D hs aux_sym_5944 hD'
  · rw [if_neg hj]
    by_cases h_step_47315 : j ∈ S
    · exact B.eq_of_sheaf_lem_14 Z D hs aux_sym_5944 j h_step_47315 hj hD
    · exact B.eq_of_sheaf_lem_37 Z D hs aux_sym_5944 j h_step_47315 hD

theorem eq_of_sheaf_lem_60 (B : AuxNs2135 π c S s)
    (Z D : X.IdealSheafData) (hD : schemeSheafComapDef_13 D U = ⊤) :
    schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain = ⊤ := by
  have h1 : schemeSheafComapDef_13 (D.comap π) B.domain = ⊤ := B.comap_eq_of_sheaf_lem_22 D hD
  have h2 : D.comap π ≤ schemeSheafDef_9 π Z D := comap_le_of_scheme_sheaf_lem_15 π Z D
  have h3 : schemeSheafComapDef_13 (D.comap π) B.domain ≤
      schemeSheafComapDef_13 (schemeSheafDef_9 π Z D) B.domain := by
    rw [comap_eq_of_scheme_sheaf_lem_196, comap_eq_of_scheme_sheaf_lem_196]
    exact Scheme.IdealSheafData.comap_mono (Scheme.Opens.ι B.domain) h2
  rw [h1] at h3
  exact le_antisymm le_top h3

end AuxNs2135

end AuxNs6572

end
