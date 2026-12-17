import Mathlib
import Reductions.Scheme.SchemeSheafList19
import Reductions.Scheme.SchemeSheafIdeal27
import Reductions.Scheme.SchemeSheafSubmodule
import Reductions.Scheme.SchemeSheaf5
import Reductions.Scheme.SchemeSheafList8
import Reductions.Scheme.SchemeSheafRingHom13
import Reductions.Scheme.SchemeSheafList44
import Reductions.Scheme.SchemeSheafListLe
import Reductions.Scheme.SchemeSheafIdealEq12
import Reductions.Scheme.SchemeSheafList41
import Reductions.Scheme.SchemeSheafList45
import Reductions.Scheme.SchemeSheafListEq
import Reductions.Scheme.SchemeSheafComap6
import Reductions.Scheme.SchemeSheafListDefs12
import Reductions.Scheme.SchemeSheafIdeal17
import Reductions.Scheme.SchemeSheafFinsetEq6
import Reductions.Scheme.SchemeSheafListDefs4
import Reductions.Scheme.SchemeSheafList60
import Reductions.Scheme.SchemeSheafIdeal8

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace AuxNs6572

namespace AuxStruct155

theorem AuxNs5738.aux_sym_166 {k : Type u} [Field k] {X : Scheme.{u}}
    {d : AuxStruct155 X} {p : X ⟶ Spec (CommRingCat.of k)} {m : ℕ}
    {I I' : X.IdealSheafData} {E E' : List X.IdealSheafData}
    (hI : I.comap d.isoZero.hom = I'.comap d.isoZero.hom)
    (hE : List.map (fun D => D.comap d.isoZero.hom) E =
      List.map (fun D => D.comap d.isoZero.hom) E')
    (h : d.AuxNs5738 p I m E) : d.AuxNs5738 p I' m E' := by
  have hIc : ∀ t : ℕ, d.schemeSheafComapDef_4 I m t = d.schemeSheafComapDef_4 I' m t := fun t =>
    d.eq_of_scheme_sheaf_lem_385 I I' (by rw [d.aux_eq_lem_45]; exact hI) m t
  have h_step_7328 : ∀ t : ℕ, d.aux_sym_5934 E t = d.aux_sym_5934 E' t := fun t =>
    d.eq_of_scheme_sheaf_lem_368 E E' (by simp only [d.aux_eq_lem_45]; exact hE) t
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [← hIc i]
    exact h.aux_sym_1817 i hi
  · intro i hi
    rw [← hIc i]
    exact h.fld_1330 i hi
  · exact h.aux_sym_4760
  · intro i hi
    rw [← h_step_7328 i]
    exact h.aux_sym_2162 i hi

end AuxStruct155

namespace aux_sym_694

theorem of_sheaf_list_lem_22 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j] = T.boundary[j])
    (h_step_49925 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    AuxNs871 hres hno T j hj I₀ E₀ s hpr t := by
  induction t with
  | zero => exact of_sheaf_list_lem_11 hres hno T j hj I₀ E₀ s hpr h_step_35869 h_step_34832 h_step_29053 h_step_49925
  | succ n ih =>
      exact AuxNs871.aux_decl_289 (ih (Nat.le_of_succ_le ht)) h_step_43223 hm hV hlift (Nat.lt_of_succ_le ht)

theorem of_sheaf_list_lem_26 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j] = T.boundary[j])
    (h_step_49925 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j) :
    (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).AuxNs5738 T.aux_sym_535 I₀ T.mult E₀ := by
  have hlen : (sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).length = s.length :=
    eq_of_sheaf_list_lem_15 hres hno T j hj I₀ E₀ s hpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hlen] at hi
    exact (of_sheaf_list_lem_22 hres hno T j hj I₀ E₀ s hpr h_step_43223 hm hV hlift h_step_35869 h_step_34832 h_step_29053 h_step_49925
      (i + 1) hi).sheaf_comap_lt_of_list_lem i (Nat.lt_succ_self i)
  · intro i hi
    rw [hlen] at hi
    exact (of_sheaf_list_lem_22 hres hno T j hj I₀ E₀ s hpr h_step_43223 hm hV hlift h_step_35869 h_step_34832 h_step_29053 h_step_49925
      i (le_of_lt hi)).subset_of_sheaf_list_lem h_step_43223 hm hV hi
  · intro i hi
    rw [hlen] at hi
    exact of_sheaf_list_lem_53 hres hno T j hj I₀ E₀ s hpr i hi
  · intro i hi
    rw [hlen] at hi
    exact (of_sheaf_list_lem_22 hres hno T j hj I₀ E₀ s hpr h_step_43223 hm hV hlift h_step_35869 h_step_34832 h_step_29053 h_step_49925
      i (le_of_lt hi)).of_sheaf_list_lem_18 hlift hi

theorem comap_eq_of_sheaf_list_lem_3 (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (T : AuxNs6492.{u})
    [AlgebraicGeometry.IsNoetherian T.scheme] [AlgebraicGeometry.Smooth T.aux_sym_535]
    [AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535] [CharZero T.base]
    (j : ℕ) (hj : j < T.boundary.length)
    (I₀ : T.scheme.IdealSheafData) (E₀ : List T.scheme.IdealSheafData)
    (s : (sheafListComapDef T j hj I₀ E₀).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (h_step_43223 : AuxNs2537 T.base T.aux_sym_535 I₀ T.mult) (hm : 1 ≤ T.mult)
    (hV : (sheafListComapDef T j hj I₀ E₀).AuxNs91) (hlift : schemeSheafListDef_18.{u})
    (h_step_35869 : AuxNs918 T.aux_sym_535 E₀) (h_step_34832 : j < E₀.length)
    (h_step_29053 : E₀[j] = T.boundary[j])
    (h_step_49925 : List.take (T.boundary.length - 1) (E₀.eraseIdx j) = E₀.eraseIdx j)
    (t : ℕ) (ht : t ≤ s.length) :
    ((sheafListDef_11 hres hno T j hj I₀ E₀ s hpr).schemeSheafComapDef_4 I₀ T.mult t).comap
        (sheafListDef_3 hres hno T j hj I₀ E₀ s hpr t) = s.ideal t :=
  (of_sheaf_list_lem_22 hres hno T j hj I₀ E₀ s hpr h_step_43223 hm hV hlift h_step_35869 h_step_34832 h_step_29053 h_step_49925
    t ht).comap_eq_of_sheaf_list_lem ht

private theorem aux_eq_lem_4708 (T : AuxNs6492.{u}) :
    sheafComapDef_5 T = T.ideal :=
  Scheme.IdealSheafData.comap_id T.ideal

theorem aux_lem_13588
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_step_37313 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_step_49590 : schemeSheafDef_33 T j hj = ⊤)
    (h_step_18980 : (auxDef_12070 T j hj).AuxNs91)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140) :
    (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).AuxNs5738
      T.aux_sym_535 T.ideal T.mult T.boundary := by
  have := hV.charZero
  have := hV.fld_2769
  have := hV.smooth
  have h_step_19076 : sheafListComapDef_2 T = T.boundary := aux_eq_lem_6321 T
  have h_step_30888 : sheafComapDef_5 T = T.ideal := aux_eq_lem_4708 T
  have h_step_34832 : j < (sheafListComapDef_2 T).length := by rw [h_step_19076]; exact hj
  have h_step_35869 : AuxNs918 T.aux_sym_535 (sheafListComapDef_2 T) := by rw [h_step_19076]; exact hV.aux_sym_2968
  have h_step_23284 : ∀ h : j < (sheafListComapDef_2 T).length,
      (sheafListComapDef_2 T)[j]'h = T.boundary[j] := by
    rw [h_step_19076]
    intro _
    rfl
  have h_step_1900 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_step_49925 : List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j)
      = (sheafListComapDef_2 T).eraseIdx j := by
    rw [h_step_19076, ← h_step_1900, List.take_length]
  have h_step_10417 : AuxNs2537 T.base T.aux_sym_535 (sheafComapDef_5 T) T.mult := by
    rw [h_step_30888]; exact h_step_43223
  have main := of_sheaf_list_lem_26 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr
    h_step_10417 hV.one_le_mult h_step_18980 hlift h_step_35869 h_step_34832 (h_step_23284 h_step_34832) h_step_49925
  exact AuxStruct155.AuxNs5738.aux_sym_166 (by simp only [h_step_30888]) (by simp only [h_step_19076]) main

theorem comap_eq_lem_51
    (hres : AuxNs5746.{u})
    (hno : schemeSheafDef_62.{u}) (hlift : schemeSheafListDef_18.{u})
    (T : AuxNs6492.{u}) (hV : T.AuxNs91) [AlgebraicGeometry.IsNoetherian T.scheme]
    (h_step_37313 : ∀ x : ↥T.scheme, aux_sym_9990 T.ideal x ≤ (T.mult : ℕ∞))
    (h_step_43223 : ∀ [_inst : AlgebraicGeometry.LocallyOfFiniteType T.aux_sym_535],
      AuxNs2537 T.base T.aux_sym_535 T.ideal T.mult)
    (j : ℕ) (hj : j < T.boundary.length)
    (h_step_49590 : schemeSheafDef_33 T j hj = ⊤)
    (h_step_18980 : (auxDef_12070 T j hj).AuxNs91)
    (s : (auxDef_12070 T j hj).AuxNs274)
    (hpr : (AuxNs3839.aux_decl_829 s).toAuxStruct155.schemeDef_140)
    (t : ℕ) (ht : t ≤ s.length) :
    ((sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr).schemeSheafComapDef_4
        T.ideal T.mult t).comap
      (sheafListDef_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr t) = s.ideal t := by
  have := hV.charZero
  have := hV.fld_2769
  have := hV.smooth
  have h_step_19076 : sheafListComapDef_2 T = T.boundary := aux_eq_lem_6321 T
  have h_step_30888 : sheafComapDef_5 T = T.ideal := aux_eq_lem_4708 T
  have h_step_34832 : j < (sheafListComapDef_2 T).length := by rw [h_step_19076]; exact hj
  have h_step_35869 : AuxNs918 T.aux_sym_535 (sheafListComapDef_2 T) := by rw [h_step_19076]; exact hV.aux_sym_2968
  have h_step_23284 : ∀ h : j < (sheafListComapDef_2 T).length,
      (sheafListComapDef_2 T)[j]'h = T.boundary[j] := by
    rw [h_step_19076]
    intro _
    rfl
  have h_step_1900 : (T.boundary.eraseIdx j).length = T.boundary.length - 1 := by
    simp [List.length_eraseIdx, hj]
  have h_step_49925 : List.take (T.boundary.length - 1) ((sheafListComapDef_2 T).eraseIdx j)
      = (sheafListComapDef_2 T).eraseIdx j := by
    rw [h_step_19076, ← h_step_1900, List.take_length]
  have h_step_10417 : AuxNs2537 T.base T.aux_sym_535 (sheafComapDef_5 T) T.mult := by
    rw [h_step_30888]; exact h_step_43223
  have main := comap_eq_of_sheaf_list_lem_3 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr
    h_step_10417 hV.one_le_mult h_step_18980 hlift h_step_35869 h_step_34832 (h_step_23284 h_step_34832) h_step_49925 t ht
  have hc := AuxStruct155.eq_of_scheme_sheaf_lem_385
    (sheafListDef_11 hres hno T j hj (sheafComapDef_5 T) (sheafListComapDef_2 T) s hpr)
    (sheafComapDef_5 T) T.ideal (by simp only [h_step_30888]) T.mult t
  rw [← hc]
  exact main

end aux_sym_694

end AuxNs6572

end
