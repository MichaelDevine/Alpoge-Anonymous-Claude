import Mathlib
import Reductions.Scheme.SchemeMvpolyPoly
import Reductions.Scheme.SchemeSheafIdeal23
import Reductions.Scheme.SchemeFinsetCard
import Reductions.Scheme.SchemeSheafDerivation
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafIdeal6
import Reductions.Scheme.SchemeSheafIdeal20
import Reductions.Scheme.SchemeSheafList11

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

private theorem comap_eq_of_scheme_sheaf_lem_61 {W : Scheme.{u}} (J : W.IdealSheafData) :
    J.comap J.subschemeι = ⊥ := by
  simp [Scheme.IdealSheafData.comap]

theorem card_eq_of_finset_lem_23 (m : ℕ) (S : Finset (Fin m)) (a : Fin m) (ha : a ∈ S) :
    (finsetCardDef_43 m S a).card = S.card - 1 := by
  classical
  rw [← Finset.card_erase_of_mem ha]
  refine Finset.card_bij (fun t _ => finsetCardDef_60 m ({a} : Finset (Fin m)) t) ?_ ?_ ?_
  · intro t ht
    rw [iff_of_finset_card_lem_3] at ht
    refine Finset.mem_erase.mpr ⟨?_, ht⟩
    intro hcontra
    exact (of_finset_card_lem_5 m {a} t) (by rw [hcontra]; exact Finset.mem_singleton_self a)
  · intro t₁ _ t₂ _ h_step_12015
    exact (finsetCardDef_60 m ({a} : Finset (Fin m))).injective h_step_12015
  · intro b hb
    obtain ⟨hb1, hb2⟩ := Finset.mem_erase.mp hb
    obtain ⟨t, ht⟩ := card_eq_of_finset_lem_15 m ({a} : Finset (Fin m)) (by simpa using hb1)
    exact ⟨t, mem_of_finset_card_lem_4 m S a hb2 ht, ht⟩

namespace AuxNs3876

variable {X X' : Scheme.{u}} {k : Type u} [Field k] {p : X' ⟶ Spec (CommRingCat.of k)}
  {τ : X ⟶ X'} {I : X.IdealSheafData} {c : ℕ}

theorem comap_eq_lem_44 (C : AuxNs3876 p τ I c) :
    C.fld_1085.sheafIInfDef.comap C.fld_1085.sheafIInfDef.subschemeι = ⊥ :=
  comap_eq_of_scheme_sheaf_lem_61 C.fld_1085.sheafIInfDef

theorem scheme_comap_lem_9 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    Scheme.Hom.ker C.auxDef_11190 =
      (Scheme.Hom.ker C.auxDef_634).comap C.fld_1085.sheafIInfDef.subschemeι := by
  have h := Scheme.Hom.ker_comp C.auxDef_11190 C.fld_1085.sheafIInfDef.subschemeι
  rw [C.aux_eq_lem_11400] at h
  rw [h, comap_eq_of_scheme_sheaf_lem_158]

theorem aux_lem_25631 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] :
    schemeFinsetCardDef (C.fld_1085.sheafIInfDef.subschemeι ≫ C.proj ≫ p) C.auxDef_11190
      (c - 1) := by
  intro x
  obtain ⟨i, y, hy⟩ :=
    AuxNs2495.AuxNs2538.aux_eq_lem_9043 C.fld_1085 (C.auxDef_634.base x)
  have h_step_43743 : C.auxDef_634.base x ∈ C.fld_1085.auxDef_8932 i := by
    rw [← hy]
    exact Set.mem_range_self y
  have h_step_55456 : C.fld_1085.auxDef_6827.base (C.auxDef_634.base x) ∈ C.fld_1085.fld_601 i := by
    rw [← hy]
    exact AuxNs2495.AuxNs2538.aux_mem_lem_2012 C.fld_1085 i y
  have h1 : τ.base (C.auxDef_10964.base x)
      = C.fld_1085.auxDef_6827.base (C.auxDef_634.base x) := by
    have h0 : C.auxDef_10964 ≫ τ = C.auxDef_634 ≫ C.proj := Limits.pullback.condition
    have h2 := congrArg (fun f : C.schemeDef_67 ⟶ X' => f.base x) h0
    simpa using h2
  rcases C.adapted i with ⟨-, h_step_54295⟩ | ⟨n, ch, S, j, hcard, h_step_47315, aux_sym_5181, hloc⟩
  · exfalso
    refine h_step_54295 (C.auxDef_10964.base x) ?_
    rw [h1]
    exact h_step_55456
  · have h_step_32797 : IsAffineOpen (C.fld_1085.auxDef_8932 i) :=
      AuxNs2495.AuxNs2538.aux_lem_5718 C.fld_1085 i (C.fld_2854 i)
    have h_step_49366 : Scheme.Hom.ker C.auxDef_634
        = (Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827 := C.scheme_comap_eq_lem_6
    have hH : schemeSheafComapDef_13 C.fld_1085.sheafIInfDef (C.fld_1085.auxDef_8932 i) =
        (C.fld_1085.auxDef_4356 i ch).finsetDef_119 {j} := by
      rw [AuxNs2495.AuxNs2538.comap_lem_31 C.fld_1085 i,
        AuxNs2495.AuxNs2538.comap_eq_of_finset_lem_9 C.fld_1085 i ch {j}, hloc]
    have h2 := AuxNs2495.AuxNs2538.comap_of_sheaf_lem
      C.fld_1085 i (Scheme.Hom.ker τ)
    have h3 := AuxNs2495.AuxNs2538.comap_eq_of_finset_lem_9 C.fld_1085 i ch S
    have aux_sym_5944 : schemeSheafComapDef_13 (Scheme.Hom.ker C.auxDef_634) (C.fld_1085.auxDef_8932 i) =
        (C.fld_1085.auxDef_4356 i ch).finsetDef_119 S := by
      rw [h_step_49366, h3]
      exact h2.trans (by rw [aux_sym_5181])
    have hb : C.fld_1085.sheafIInfDef.subschemeι.base (C.auxDef_11190.base x)
        = C.auxDef_634.base x := by
      have h4 := congrArg (fun f : C.schemeDef_67 ⟶ C.fld_1085.aux_sym_134 => f.base x)
        C.aux_eq_lem_11400
      simpa using h4
    refine ⟨C.fld_1085.sheafIInfDef.subschemeι ⁻¹ᵁ C.fld_1085.auxDef_8932 i, ?_,
      n - ({j} : Finset (Fin n)).card,
      (C.fld_1085.auxDef_4356 i ch).sheafFinsetCardDef_2 h_step_32797 C.fld_1085.sheafIInfDef {j} hH,
      finsetCardDef_43 n S j, ?_, ?_⟩
    · show C.fld_1085.sheafIInfDef.subschemeι.base (C.auxDef_11190.base x) ∈
        C.fld_1085.auxDef_8932 i
      rw [hb]
      exact h_step_43743
    · rw [card_eq_of_finset_lem_23 n S j h_step_47315, hcard]
    · rw [C.scheme_comap_lem_9]
      exact comap_of_sheaf_finset_lem (C.fld_1085.auxDef_4356 i ch)
        h_step_32797 (Scheme.Hom.ker C.auxDef_634) C.fld_1085.sheafIInfDef S j aux_sym_5944 hH

theorem aux_lem_15487 (C : AuxNs3876 p τ I c) [IsClosedImmersion τ] (hc : c = 1) :
    IsIso C.auxDef_11190 := by
  have h_step_49366 : Scheme.Hom.ker C.auxDef_634
      = (Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827 := C.scheme_comap_eq_lem_6
  have h_step_2030 : Scheme.Hom.ker C.auxDef_634 = C.fld_1085.sheafIInfDef := by
    rw [h_step_49366]
    refine AuxNs2495.AuxNs2538.eq_of_sheaf_comap_lem_3 C.fld_1085 (fun i => ?_)
    have e1 : C.fld_1085.sheafIInfDef.comap (C.fld_1085.auxDef_6144 i)
        = C.fld_1085.aux_sym_1279 i :=
      AuxNs2495.AuxNs2538.comap_eq_lem_28 C.fld_1085 i
    have e2 : ((Scheme.Hom.ker τ).comap C.fld_1085.auxDef_6827).comap
          (C.fld_1085.auxDef_6144 i)
        = schemeSheafComapDef_13 (Scheme.Hom.ker τ) (C.fld_1085.fld_601 i) := by
      rw [← Scheme.IdealSheafData.comap_comp,
        AuxNs2495.AuxNs2538.aux_eq_lem_9484 C.fld_1085 i]
    rw [e1, e2]
    rcases C.adapted i with ⟨hloc, h_step_54295⟩ | ⟨n, ch, S, j, hcard, h_step_47315, aux_sym_5181, hloc⟩
    · rw [hloc]
      exact eq_of_scheme_lem_153 τ (C.fld_1085.fld_601 i) h_step_54295
    · have hS : S = {j} := by
        have h1 : S.card = 1 := by rw [hcard, hc]
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1
        subst ha
        rw [Finset.mem_singleton] at h_step_47315
        rw [h_step_47315]
      rw [aux_sym_5181, hloc, hS]
  have h_step_35981 : Scheme.Hom.ker C.auxDef_11190 = ⊥ := by
    rw [C.scheme_comap_lem_9, h_step_2030, C.comap_eq_lem_44]
  exact IsClosedImmersion.isIso_iff_ker_eq_bot.mpr h_step_35981

end AuxNs3876

end AuxNs6572

end
