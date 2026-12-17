import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.General.AuxDefs
import Reductions.Scheme.SchemeSheafListEq14
import Reductions.Scheme.SchemeSheafRingHom10
import Reductions.Scheme.SchemeSheafRingHom14
import Reductions.Scheme.SchemeSheafList43
import Reductions.Scheme.SchemeSheafListDefs3
import Reductions.Scheme.SchemeSheafList33
import Reductions.Scheme.SchemeSheaf
import Reductions.Scheme.SchemeSheafList32
import Reductions.Scheme.SchemeSheafListEq5
import Reductions.Scheme.SchemeSheafList20
import Reductions.Scheme.SchemeSheafList18
import Reductions.Scheme.SchemeSheafRingHomNe
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.General.AuxLemmas5
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace aux_sym_694

structure AuxNs5909 (hres : AuxNs5746.{u}) : Prop where
  fld_2097 :
    ∀ (L : AuxNs588.{u}) (j : ℕ) (T : AuxNs6492.{u}), T.AuxNs91 →
      j < T.boundary.length →
      ∀ (Y : Scheme.{u}) (q : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
        [AlgebraicGeometry.Smooth h],
        h ≫ T.aux_sym_535 = q →
        ∀ (E' : List Y.IdealSheafData),
          ((T.aux_sym_1880 Y q h).aux_sym_5079 E').AuxNs91 →
          (aux_sym_2398 T.ideal T.mult).Nonempty →
          aux_sym_2398 ((T.aux_sym_1880 Y q h).aux_sym_5079 E').ideal T.mult = ∅ →
          ∀ (B' : AuxStruct71 Y), B'.length = 0 →
            AuxNs3978 h B' (((auxDef_8794 hres).auxDef_9332 L j T).toAuxStruct71)
  baseChange : SchemeSheafListStruct4.{u}
  fld_715 : SchemeStruct2.{u}
  fld_186 : SchemeListComapStruct.{u}
  aux_sym_5400 : SheafRingHomListStruct2.{u}
  aux_sym_7099 : SchemeSheafListStruct2.{u}
  fld_2539 : SchemeSheafRingHomStruct3.{u}
  core : AuxNs6865 hres aux_lem_30184
  fld_205 : SchemeSheafComapStruct5 hres aux_lem_30184

theorem AuxNs5909.toAuxStruct299 {hres : AuxNs5746.{u}}
    (aux_sym_7472 : AuxNs5909 hres) :
    SchemeSheafRingHomStruct2 hres aux_lem_30184 :=
  aux_sym_7472.core.toAuxStruct299

theorem AuxNs5909.aux_lem_709 {hres : AuxNs5746.{u}}
    (aux_sym_7472 : AuxNs5909 hres) (L : AuxNs588.{u}) (j : ℕ) :
    SchemeSheafListStruct7 hres L j :=
  of_scheme_sheaf_lem_213 hres L j
    (fun T hV hj Y q h _ hq E' hV' hcs hcs' B' hB' =>
      aux_sym_7472.fld_2097 L j T hV hj Y q h hq E' hV' hcs hcs' B' hB')

theorem AuxNs5909.aux_le_lem_4732 {hres : AuxNs5746.{u}}
    (aux_sym_7472 : AuxNs5909 hres) (n : ℕ) (L O : AuxNs588.{u})
    (_hL : AuxStruct255 (fun d => d < n) L O) :
    ∀ (j : ℕ) (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → auxDef_1140 hres L j T hV hj := by
  intro j T hV hj h_step_7343 hO hD hcs
  have : AlgebraicGeometry.IsNoetherian T.scheme := aux_lem_10426 T hV
  have h := aux_sym_8044 hres aux_sym_7472.toAuxStruct299 L j T hV hj hO hD hcs.ne_empty
  rcases h with ⟨aux_sym_5944, hpr, aux_sym_1068, aux_sym_5024⟩ | ⟨aux_sym_5944, hb, hpr, aux_sym_1068, aux_sym_5024⟩
  · exact Or.inl ⟨aux_sym_5944, hpr, aux_sym_1068, aux_sym_5024 aux_sym_1068⟩
  · exact Or.inr ⟨aux_sym_5944, hb, hpr, aux_sym_1068, aux_sym_5024 aux_sym_1068⟩

end aux_sym_694

private theorem aux_lem_3837
    (hres : AuxNs5746.{u})
    (h_step_46701 : SchemeSheafRingHomStruct2 hres aux_lem_30184)
    (hbc : aux_sym_694.SchemeSheafListStruct4.{u}) (n : ℕ) (L O : AuxNs588.{u})
    (hL : AuxStruct255 (fun d => d < n) L O) (j : ℕ) :
    aux_sym_694.SchemeSheafListStruct n L j := by
  constructor
  · intro T hV hdim hO h_step_35767 hj hcs Y q h _ _ hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'
    exact aux_sym_694.of_scheme_sheaf_lem_311 hres h_step_46701 n L O hL j hbc T hV hdim hO h_step_35767
      hj hcs Y q h hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'
  · intro T hV hdim hO h_step_35767 hj hcs Y q h _ _ hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'
    exact aux_sym_694.of_scheme_sheaf_lem_169 hres h_step_46701 n L O hL j hbc T hV hdim hO h_step_35767
      hj hcs Y q h hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832 hcs' aux_sym_5944 hZ'

theorem aux_le_lem_10046
    (hres : AuxNs5746.{u})
    (aux_sym_7472 : aux_sym_694.AuxNs5909 hres) :
    ∀ (n : ℕ) (L O : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L O →
      ∀ (j : ℕ),
        AuxNs6162 (fun d => d ≤ n) j ((auxDef_8794 hres).auxDef_9332 L j) L := by
  intro n L O hL j
  have h_step_14273 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      (aux_sym_2398 T.ideal T.mult).Nonempty → aux_sym_694.auxDef_1140 hres L j T hV hj :=
    fun T hV hj hdim hO h_step_35767 hcs => aux_sym_7472.aux_le_lem_4732 n L O hL j T hV hj hdim hO h_step_35767 hcs
  have h_step_26871 : ∀ (T : AuxNs6492.{u}) (hV : T.AuxNs91) (hj : j < T.boundary.length),
      T.dim ≤ n → T.auxDef_7325 → T.auxDef_9185 hV.fld_2769 →
      aux_sym_2398 T.ideal T.mult ≠ ∅ → aux_sym_694.auxDef_1140 hres L j T hV hj :=
    fun T hV hj hdim hO h_step_35767 hcs =>
      h_step_14273 T hV hj hdim hO h_step_35767 (Set.nonempty_iff_ne_empty.mpr hcs)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro T hV hdim hO h_step_35767 hj K _ _ f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832
    have h_step_5083 : j < E'.length := h_step_34832
    exact aux_sym_694.of_sheaf_ring_hom_lem_2 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange
      aux_sym_7472.aux_sym_5400 aux_sym_7472.fld_2539 n L O hL j h_step_26871 T hV hdim hO h_step_35767 hj K f E' h_step_31046 h_step_54454
      hV' h_step_302 h_step_27837 h_step_33038 h_step_5083
  · intro T hV hdim hO h_step_35767 hj K _ _ f E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832
    have h_step_5083 : j < E'.length := h_step_34832
    exact aux_sym_694.of_sheaf_ring_hom_lem hres aux_sym_7472.toAuxStruct299
      aux_sym_7472.baseChange aux_sym_7472.aux_sym_5400 aux_sym_7472.fld_2539 n L O hL j h_step_26871 T hV hdim hO h_step_35767 hj K f E'
      h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_5083
  · intro T hV hdim hO h_step_35767 hj i hi x
    exact aux_le_lem_1615 hres aux_sym_7472.toAuxStruct299 n L j T hV hdim hO h_step_35767 hj i hi x
  · intro T hV hdim hO h_step_35767 hj i hi
    exact aux_lt_lem_1222 hres aux_sym_7472.toAuxStruct299 n L O hL j T hV hdim hO h_step_35767
      hj i hi
  · intro T hV hdim hO h_step_35767 hj hm J h_step_16585 h_step_16058 aux_sym_6739
    exact list_comap_of_sheaf_lem_4 hres aux_sym_7472.toAuxStruct299 n L O hL j T hV hdim hO
      (fun _ => h_step_35767) hj hm J h_step_16585 h_step_16058 aux_sym_6739
  · intro T hV hdim hO h_step_35767 hj
    obtain ⟨D, b, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ :=
      sheaf_comap_ne_zero_lem hres aux_sym_7472.toAuxStruct299 aux_sym_7472.fld_205 n L O hL j T hV hdim hO
        h_step_35767 hj
    refine ⟨D, b, h1, h2, h3, h4, ?_, aux_sym_10106, ?_⟩
    · intro t ht hb
      exact h5 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
    · intro t ht hb
      exact h7 t ht (fun hbt h0 => hb ⟨hbt, h0⟩)
  · intro T hV hdim hO h_step_35767 hj Y q h _ hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832
    have h_step_5083 : j < E'.length := h_step_34832
    exact aux_sym_694.of_scheme_sheaf_lem_55 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange
      aux_sym_7472.fld_715 n L j (aux_sym_7472.aux_lem_709 L j)
      (aux_lem_17217 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange
        aux_sym_7472.fld_186 n L O hL j)
      h_step_14273 T hV hdim hO h_step_35767 hj Y q h hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_5083
  · intro T hV hdim hO h_step_35767 hj Y q h _ _ hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_34832
    have h_step_5083 : j < E'.length := h_step_34832
    exact aux_sym_694.of_scheme_sheaf_lem_68 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange
      aux_sym_7472.fld_715 n L j
      (aux_lem_3837 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange n L O hL j)
      h_step_14273 T hV hdim hO h_step_35767 hj Y q h hq E' h_step_31046 h_step_54454 hV' h_step_302 h_step_27837 h_step_33038 h_step_5083
  · intro T hV hdim hO h_step_35767 hj hcs
    exact aux_eq_zero_lem_1209 hres n L j T hV hdim hO h_step_35767 hj hcs

theorem aux_le_lem_6687
    (hres : AuxNs5746.{u})
    (aux_sym_7472 : aux_sym_694.AuxNs5909 hres) :
    ∀ (n : ℕ) (L O : AuxNs588.{u}),
      AuxStruct255 (fun d => d < n) L O →
      AuxNs3821 (fun d => d ≤ n) fun j => (auxDef_8794 hres).auxDef_9332 L j :=
  fun n L O hL =>
    aux_le_lem_2647 hres aux_sym_7472.toAuxStruct299 aux_sym_7472.baseChange aux_sym_7472.aux_sym_7099
      n L O hL (aux_sym_7472.aux_le_lem_4732 n L O hL)

end AuxNs6572

end
