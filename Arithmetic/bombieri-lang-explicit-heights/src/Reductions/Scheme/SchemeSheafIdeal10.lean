import Mathlib
import Reductions.Scheme.SchemeSheafMvpolyEq10
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafMvpolyEq
import Reductions.Scheme.SchemeSheafMvpolyEq6
import Reductions.Scheme.SchemeSheafIdealEq4
import Reductions.Scheme.SchemeMvpolyRingHom3

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace AuxNs6572

def finsetDef_197 (c d : ℕ) : Finset (Fin (c + d)) :=
  (Finset.univ : Finset (Fin c)).image (Fin.castAdd d)

theorem finset_eq_lem_62 (c d : ℕ) :
    finsetDef_197 c d = (Finset.univ : Finset (Fin c)).image (Fin.castAdd d) := rfl

theorem card_eq_lem_197 (c d : ℕ) : (finsetDef_197 c d).card = c := by
  have hinj : Function.Injective (Fin.castAdd d : Fin c → Fin (c + d)) := by
    intro a b hab
    have aux_sym_6589 : ((Fin.castAdd d a : Fin (c + d)) : ℕ) = ((Fin.castAdd d b : Fin (c + d)) : ℕ) :=
      congrArg (fun z : Fin (c + d) => (z : ℕ)) hab
    exact Fin.ext aux_sym_6589
  rw [finset_eq_lem_62, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin]

private theorem mem_of_scheme_lem {X' : Scheme.{u}} (U : X'.Opens)
    (V : U.toScheme.Opens) (y : X') (hy : y ∈ U) (h : (⟨y, hy⟩ : ↥U) ∈ V) :
    y ∈ U.ι ''ᵁ V := by
  exact ⟨⟨y, hy⟩, h, rfl⟩

private theorem eq_of_scheme_lem_210 {X' : Scheme.{u}} (U : X'.Opens) (V : U.toScheme.Opens) :
    Set.range ((V.ι ≫ U.ι).base) = (↑(U.ι ''ᵁ V) : Set ↥X') := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨_, w.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

private def auxDef_13648 (k : Type u) [Field k] (c : ℕ) :
    AuxNs4495 (schemeDef_107 k c) (⊤ : (schemeDef_157 k c).Opens) c where
  map := (⊤ : (schemeDef_157 k c).Opens).ι
  fld_2632 := rfl
  fld_2378 := inferInstance

private theorem aux_eq_lem_11845 (k : Type u) [Field k] (c : ℕ) :
    (auxDef_13648 k c).map = (⊤ : (schemeDef_157 k c).Opens).ι := rfl

private theorem finset_eq_lem_49 (k : Type u) [Field k] (c : ℕ) :
    schemeSheafComapDef_13 (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c)))
      (⊤ : (schemeDef_157 k c).Opens) = (auxDef_13648 k c).finsetDef_119 Finset.univ := by
  rw [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2, aux_eq_lem_11845]

theorem eq_of_scheme_sheaf_lem_141 {X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) (U : X'.Opens) (V : U.toScheme.Opens) (n : ℕ)
    (ch : AuxNs4495 (U.ι ≫ p) V n) (D : X'.IdealSheafData) (S : Finset (Fin n))
    (h : schemeSheafComapDef_13 (schemeSheafComapDef_13 D U) V = ch.finsetDef_119 S) :
    ∃ ch' : AuxNs4495 p (U.ι ''ᵁ V) n, schemeSheafComapDef_13 D (U.ι ''ᵁ V) = ch'.finsetDef_119 S := by
  have hr : Set.range ((U.ι ''ᵁ V).ι).base = Set.range ((V.ι ≫ U.ι).base) := by
    rw [Scheme.Opens.range_ι, ← eq_of_scheme_lem_210]
  let φ : (U.ι ''ᵁ V).toScheme ≅ V.toScheme :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq ((U.ι ''ᵁ V).ι) (V.ι ≫ U.ι) hr
  have hfac : φ.hom ≫ (V.ι ≫ U.ι) = (U.ι ''ᵁ V).ι :=
    AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr
  have hcs : (φ.hom ≫ ch.map) ≫ schemeDef_107 k n = (U.ι ''ᵁ V).ι ≫ p := by
    calc (φ.hom ≫ ch.map) ≫ schemeDef_107 k n
        = φ.hom ≫ (ch.map ≫ schemeDef_107 k n) := Category.assoc _ _ _
      _ = φ.hom ≫ (V.ι ≫ (U.ι ≫ p)) := by rw [ch.fld_2632]
      _ = (φ.hom ≫ (V.ι ≫ U.ι)) ≫ p := by simp only [Category.assoc]
      _ = (U.ι ''ᵁ V).ι ≫ p := by rw [hfac]
  have : AlgebraicGeometry.Etale ch.map := ch.fld_2378
  have h_step_2030 : (D.comap U.ι).comap V.ι = (schemeSheafIdealDef k n S).comap ch.map := by
    rw [← comap_eq_of_scheme_sheaf_lem_196, ← comap_eq_of_scheme_sheaf_lem_196, h, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  refine ⟨⟨φ.hom ≫ ch.map, hcs, inferInstance⟩, ?_⟩
  rw [comap_eq_of_scheme_sheaf_lem_196, AuxNs4495.comap_eq_of_scheme_finset_lem_2]
  calc D.comap (U.ι ''ᵁ V).ι
      = ((D.comap U.ι).comap V.ι).comap φ.hom := by
        rw [← hfac, Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
    _ = ((schemeSheafIdealDef k n S).comap ch.map).comap φ.hom := by rw [h_step_2030]
    _ = (schemeSheafIdealDef k n S).comap (φ.hom ≫ ch.map) := by
        rw [Scheme.IdealSheafData.comap_comp]

theorem eq_of_scheme_finset_lem
    {X X' : Scheme.{u}} {k : Type u} [Field k] (p : X' ⟶ Spec (CommRingCat.of k))
    (τ : X ⟶ X') (c : ℕ) (U : X'.Opens) (q : U.toScheme ⟶ schemeDef_157 k c)
    [AlgebraicGeometry.Smooth q] (hq : q ≫ schemeDef_107 k c = U.ι ≫ p)
    (aux_sym_5181 : schemeSheafComapDef_13 τ.ker U =
      (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c))).comap q)
    (x : X) (hx : τ.base x ∈ U) :
    ∃ (V : U.toScheme.Opens) (_ : IsAffineOpen V) (_ : (⟨τ.base x, hx⟩ : ↥U) ∈ V) (d : ℕ)
      (ch : AuxNs4495 (U.ι ≫ p) V (c + d)),
      schemeSheafComapDef_13 (schemeSheafComapDef_13 τ.ker U) V = ch.finsetDef_119 (finsetDef_197 c d) := by
  have : AlgebraicGeometry.Smooth (schemeDef_107 k c) := aux_lem_22091 ..
  obtain ⟨V, hVU, d, ch, h_step_24819, hyV, h_step_40667⟩ :=
    le_of_scheme_lem_48 (schemeDef_107 k c) q (auxDef_13648 k c)
      (⟨τ.base x, hx⟩ : ↥U) (by trivial)
  have h_step_54405 : (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c))).ideal
      ⟨⊤, isAffineOpen_top (schemeDef_157 k c)⟩
      = Ideal.span ((auxDef_13648 k c).aux_sym_271 ''
          ((Finset.univ : Finset (Fin c)) : Set (Fin c))) :=
    AuxNs4495.ideal_eq_of_sheaf_finset_lem (auxDef_13648 k c) (isAffineOpen_top (schemeDef_157 k c))
      (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c))) Finset.univ
      (finset_eq_lem_49 k c)
  have h_step_35397 : (schemeSheafComapDef_13 τ.ker U).ideal ⟨V, h_step_24819⟩
      = Ideal.span (ch.aux_sym_271 ''
          ((finsetDef_197 c d : Finset (Fin (c + d))) : Set (Fin (c + d)))) := by
    rw [aux_sym_5181,
      Scheme.IdealSheafData.comap_eq_of_sheaf_lem_13
        (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c))) q
        ⟨⊤, isAffineOpen_top (schemeDef_157 k c)⟩ ⟨V, h_step_24819⟩ hVU,
      h_step_54405, Ideal.map_span]
    congr 1
    rw [Set.image_image, finset_eq_lem_62, Finset.coe_image, Set.image_image]
    exact Set.image_congr (fun j _ => (h_step_40667 j).symm)
  have hcs : ch.map ≫ schemeDef_107 k (c + d) = V.ι ≫ (U.ι ≫ p) := by
    rw [ch.fld_2632, hq]
  refine ⟨V, h_step_24819, hyV, d, ⟨ch.map, hcs, ch.fld_2378⟩, ?_⟩
  exact eq_of_scheme_sheaf_lem_72 h_step_24819 _ _ (finsetDef_197 c d) h_step_35397

theorem of_scheme_finset_lem_4 {X X' : Scheme.{u}} {k : Type u} [Field k]
    (p : X' ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] (τ : X ⟶ X') (c : ℕ)
    (h : ∀ x : X, ∃ (U : X'.Opens) (_ : τ.base x ∈ U) (q : U.toScheme ⟶ schemeDef_157 k c),
      AlgebraicGeometry.Smooth q ∧ q ≫ schemeDef_107 k c = U.ι ≫ p ∧
        schemeSheafComapDef_13 τ.ker U =
          (schemeSheafIdealDef k c (Finset.univ : Finset (Fin c))).comap q) :
    schemeFinsetCardDef p τ c := by
  intro x
  obtain ⟨U, hxU, q, h_step_36789, hqc, aux_sym_5181⟩ := h x
  have := h_step_36789
  obtain ⟨V, h_step_24819, hxV, d, ch, hch⟩ :=
    eq_of_scheme_finset_lem p τ c U q hqc aux_sym_5181 x hxU
  obtain ⟨ch', h_step_21128⟩ :=
    eq_of_scheme_sheaf_lem_141 p U V (c + d) ch τ.ker (finsetDef_197 c d) hch
  exact ⟨U.ι ''ᵁ V, mem_of_scheme_lem U V (τ.base x) hxU hxV, c + d, ch',
    finsetDef_197 c d, card_eq_lem_197 c d, h_step_21128⟩

end AuxNs6572

end
