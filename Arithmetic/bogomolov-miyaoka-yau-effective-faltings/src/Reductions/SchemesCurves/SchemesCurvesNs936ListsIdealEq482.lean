import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart42
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart5
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurves560
import Reductions.SchemesCurves.SchemesCurvesNs936InvariantsSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart2
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal20
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesTransportPart2
import Reductions.SchemesCurves.SchemesCurvesNs936ProdEqIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs178
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesSchemePart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart53
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart59
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart63
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart16
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart14
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesListsNs2

section Lists

variable {Y : Scheme.{u}}

theorem ideal_eq_lem_482 (L : List Y.IdealSheafData) : SchemesCurvesNs932.SchemesCurvesNs256 L L :=
  SchemesCurvesNs932.SchemesCurvesNs256.core_arithmetic_eq_lem_114 L

theorem schemes_curves_prop_of_ideal_lem_338 {L L' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') : SchemesCurvesNs932.SchemesCurvesNs256 L' L :=
  h.symm

theorem schemes_curves_prop_of_ideal_lem_256 (L : List Y.IdealSheafData) :
    SchemesCurvesNs932.SchemesCurvesNs256 (SchemesCurvesNs932.idealSchemeIdealDef L) L := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14]
  induction L with
  | nil => simp [SchemesCurvesNs932.idealSchemeIdealDef]
  | cons D L h_step_hyp_38436 =>
    by_cases h : D = ⊤
    · simp [SchemesCurvesNs932.idealSchemeIdealDef, h]
    · simp [SchemesCurvesNs932.idealSchemeIdealDef, h]

theorem schemes_curves_prop_of_ideal_lem_402 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h₁ : SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₁')
    (h₂ : SchemesCurvesNs932.SchemesCurvesNs256 L₂ L₂') :
    SchemesCurvesNs932.SchemesCurvesNs256 (L₁ ++ L₂) (L₁' ++ L₂') :=
  h₁.computable_eq_lem_22 h₂

theorem schemes_curves_prop_of_ideal_lem_240 {D : Y.IdealSheafData} {L L' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    SchemesCurvesNs932.SchemesCurvesNs256 (D :: L) (D :: L') :=
  schemes_curves_prop_of_ideal_lem_402 (ideal_eq_lem_482 [D]) h

theorem schemes_curves_prop_of_ideal_lem_90 {L₁ L₂ L₁' L₂' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 (L₁ ++ L₂) (L₁' ++ L₂'))
    (h₁ : SchemesCurvesNs932.SchemesCurvesNs256 L₁ L₁') :
    SchemesCurvesNs932.SchemesCurvesNs256 L₂ L₂' := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h h₁ ⊢
  rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, h₁] at h
  exact List.append_cancel_left h

theorem ideal_prop_lem_82 :
    SchemesCurvesNs932.SchemesCurvesNs256 [(⊤ : Y.IdealSheafData)] ([] : List Y.IdealSheafData) := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14]
  simp [SchemesCurvesNs932.idealSchemeIdealDef]

private theorem ideal_eq_of_scheme_lem_94 {Z : Scheme.{u}} :
    SchemesCurvesNs932.idealSchemeIdealDef [(⊤ : Z.IdealSheafData)] = [] := by
  simp [SchemesCurvesNs932.idealSchemeIdealDef]

theorem ideal_prop_lem_20 {L L' : List Y.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L L') :
    SchemesCurvesNs932.SchemesCurvesNs256 (L ++ [(⊤ : Y.IdealSheafData)]) L' := by
  rw [SchemesCurvesNs932.schemes_curves_iff_of_ideal_scheme_lem_14] at h ⊢
  rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, h, ideal_eq_of_scheme_lem_94, List.append_nil]

end Lists

@[reducible] noncomputable def schemeDef_16 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}}
    (q : X' ⟶ S.scheme) : SchemesCurvesNs932.{u} :=
  @SchemesCurvesNs932.mk S.base S.instField X' (q ≫ S.schemesCurvesDef_52) (S.ideal.comap q) S.mult
    (SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map fun D => D.comap q))

section Splitting

theorem ideal_eq_lem_402 (R : SchemesCurvesNs932.{u})
    (t : SchemesCurvesDataNs R.schemesCurvesDef_52 R.ideal R.mult R.boundary) :
    t.boundary t.length =
      R.boundary.map (t.convex_measure_le_lem_14 t.length) ++
        t.idealAbsDef_24 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [← SchemesCurvesDataNs.schemes_curves_eq_lem_1266 t t.length le_rfl, ← SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_518,
    List.append_nil]

theorem schemes_curves_le_lem_82 (R : SchemesCurvesNs932.{u})
    (t : SchemesCurvesDataNs R.schemesCurvesDef_52 R.ideal R.mult R.boundary) :
    R.boundary.length ≤ (t.boundary t.length).length := by
  have h : t.idealAbsDef_24 R.boundary t.length = t.boundary t.length :=
    SchemesCurvesDataNs.schemes_curves_eq_lem_1266 t t.length le_rfl
  have h3 : (t.boundary t.length).length = R.boundary.length + t.length := by
    rw [← h]
    exact SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_240 _ _ _
  omega

theorem schemes_curves_eq_lem_1036 (R : SchemesCurvesNs932.{u})
    (t : SchemesCurvesDataNs R.schemesCurvesDef_52 R.ideal R.mult R.boundary)
    (i : ℕ) (hi : i < R.boundary.length) :
    (t.boundary t.length)[i]'(lt_of_lt_of_le hi (schemes_curves_le_lem_82 R t)) =
      t.convex_measure_le_lem_14 t.length (R.boundary[i]'hi) := by
  have mvpoly_poly_coeff_eq_lem_106 : i < (R.boundary.map (t.convex_measure_le_lem_14 t.length)).length := by
    simpa using hi
  have h := ideal_eq_lem_402 R t
  rw [List.getElem_of_eq h, List.getElem_append_left mvpoly_poly_coeff_eq_lem_106, List.getElem_map]

theorem ideal_eq_lem_120 (R : SchemesCurvesNs932.{u})
    (t : SchemesCurvesDataNs R.schemesCurvesDef_52 R.ideal R.mult R.boundary) :
    (t.boundary t.length).drop R.boundary.length =
      t.idealAbsDef_24 ([] : List R.scheme.IdealSheafData) t.length := by
  rw [ideal_eq_lem_402 R t]
  exact List.drop_left' (by simp)

theorem schemes_curves_eq_lem_1336 (R : SchemesCurvesNs932.{u})
    (t : SchemesCurvesDataNs R.schemesCurvesDef_52 R.ideal R.mult R.boundary) :
    (t.boundary t.length).take R.boundary.length =
      R.boundary.map (t.convex_measure_le_lem_14 t.length) := by
  rw [ideal_eq_lem_402 R t]
  simp

end Splitting

section Count

noncomputable def schemeDef_142 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (n : ℕ) : ℕ :=
  (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take n).map fun D => D.comap q)).length

@[simp] theorem schemes_curves_eq_zero_of_scheme_lem_22 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    schemeDef_142 S q 0 = 0 := by
  simp [schemeDef_142, SchemesCurvesNs932.idealSchemeIdealDef]

theorem schemes_curves_eq_of_scheme_lem_636 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_eq_hyp_9708 : (S.boundary[i]'hi).comap q = ⊤) :
    schemeDef_142 S q (i + 1) = schemeDef_142 S q i := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_step_hyp_61534 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold schemeDef_142
  rw [h_step_hyp_61534]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, h_eq_hyp_9708, ideal_eq_of_scheme_lem_94, List.append_nil]

private theorem schemes_curves_eq_of_ideal_scheme_lem_1136 {Z : Scheme.{u}} (D : Z.IdealSheafData)
    (h : D ≠ ⊤) : SchemesCurvesNs932.idealSchemeIdealDef [D] = [D] := by
  simp [SchemesCurvesNs932.idealSchemeIdealDef, h]

theorem schemes_curves_eq_of_scheme_lem_282 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_hyp_23722 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    schemeDef_142 S q (i + 1) = schemeDef_142 S q i + 1 := by
  have h : S.boundary.take (i + 1) = S.boundary.take i ++ S.boundary[i]?.toList :=
    List.take_add_one
  rw [List.getElem?_eq_getElem hi] at h
  have h_step_hyp_61534 : S.boundary.take (i + 1) = S.boundary.take i ++ [S.boundary[i]'hi] := h
  unfold schemeDef_142
  rw [h_step_hyp_61534]
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, schemes_curves_eq_of_ideal_scheme_lem_1136 _ h_step_hyp_23722,
    List.length_append]
  simp

theorem schemes_curves_eq_of_scheme_lem_852 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme) :
    schemeDef_142 S q S.boundary.length = (schemeDef_16 S q).boundary.length := by
  have h : S.boundary.take S.boundary.length = S.boundary := by simp
  show (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take S.boundary.length).map
      fun D => D.comap q)).length = (schemeDef_16 S q).boundary.length
  rw [h]

theorem schemes_curves_lt_of_scheme_lem (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_hyp_23722 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    schemeDef_142 S q i < (schemeDef_16 S q).boundary.length := by
  have hsucc := schemes_curves_eq_of_scheme_lem_282 S q i hi h_step_hyp_23722
  have mvpoly_poly_coeff_eq_lem_106 : (S.boundary.map fun D => D.comap q) =
      ((S.boundary.take (i + 1)).map fun D => D.comap q) ++
        ((S.boundary.drop (i + 1)).map fun D => D.comap q) := by
    rw [← List.map_append, List.take_append_drop]
  have hlen : (schemeDef_16 S q).boundary.length =
      (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take (i + 1)).map fun D => D.comap q)).length +
        (SchemesCurvesNs932.idealSchemeIdealDef
          ((S.boundary.drop (i + 1)).map fun D => D.comap q)).length := by
    show (SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map fun D => D.comap q)).length = _
    rw [mvpoly_poly_coeff_eq_lem_106, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, List.length_append]
  have h_step_hyp_50860 : schemeDef_142 S q (i + 1) =
      (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take (i + 1)).map fun D => D.comap q)).length := rfl
  omega

private theorem SchemesCurvesListsNs4.{v} {α : Type v} (l l' : List α) (n n' : ℕ)
    (hl : l = l') (hn : n = n') (h : n < l.length) (h' : n' < l'.length) :
    l[n]'h = l'[n']'h' := by
  subst hl
  subst hn
  rfl

private theorem SchemesCurvesListsNs.{v} {α : Type v} :
    ∀ (A : List α) (x : α) (B : List α) (h : A.length < (A ++ x :: B).length),
      (A ++ x :: B)[A.length]'h = x := by
  intro A
  induction A with
  | nil => intro x B h; rfl
  | cons a t ih =>
      intro x B h
      have hb : t.length < (t ++ x :: B).length := by
        rw [List.length_append, List.length_cons]
        omega
      exact ih x B hb

private theorem schemes_curves_prop_of_ideal_scheme_lem_462 {Z : Scheme.{u}} (D : Z.IdealSheafData) (hD : D ≠ ⊤)
    (L : List Z.IdealSheafData) :
    SchemesCurvesNs932.idealSchemeIdealDef (D :: L) = D :: SchemesCurvesNs932.idealSchemeIdealDef L := by
  have h : SchemesCurvesNs932.idealSchemeIdealDef ([D] ++ L)
      = SchemesCurvesNs932.idealSchemeIdealDef [D] ++ SchemesCurvesNs932.idealSchemeIdealDef L := by
    rw [SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906]
  rw [schemes_curves_eq_of_ideal_scheme_lem_1136 D hD] at h
  simpa using h

theorem schemes_curves_eq_of_scheme_lem_906 (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_hyp_23722 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    (schemeDef_16 S q).boundary[schemeDef_142 S q i]'(schemes_curves_lt_of_scheme_lem S q i hi h_step_hyp_23722) =
      (S.boundary[i]'hi).comap q := by
  have h_step_hyp_35236 : S.boundary.drop i = (S.boundary[i]'hi) :: S.boundary.drop (i + 1) :=
    List.drop_eq_getElem_cons hi
  have hsplit : S.boundary
      = S.boundary.take i ++ ((S.boundary[i]'hi) :: S.boundary.drop (i + 1)) := by
    rw [← h_step_hyp_35236, List.take_append_drop]
  have h_step_hyp_57948 : S.boundary.map (fun D => D.comap q)
      = (S.boundary.take i).map (fun D => D.comap q)
        ++ ((S.boundary[i]'hi).comap q :: (S.boundary.drop (i + 1)).map (fun D => D.comap q)) := by
    conv_lhs => rw [hsplit]
    simp only [List.map_append, List.map_cons]
  have h_step_hyp_44534 : SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map (fun D => D.comap q))
      = SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))
        ++ ((S.boundary[i]'hi).comap q ::
            SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.drop (i + 1)).map (fun D => D.comap q))) := by
    rw [h_step_hyp_57948, SchemesCurvesNs932.schemes_curves_eq_of_ideal_scheme_lem_906, schemes_curves_prop_of_ideal_scheme_lem_462 _ h_step_hyp_23722]
  have hlt : (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))).length
      < (SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map (fun D => D.comap q))).length := by
    rw [h_step_hyp_44534, List.length_append, List.length_cons]
    omega
  have hbound :
      (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))).length
      < (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))
          ++ ((S.boundary[i]'hi).comap q ::
            SchemesCurvesNs932.idealSchemeIdealDef
              ((S.boundary.drop (i + 1)).map (fun D => D.comap q)))).length := by
    rw [List.length_append, List.length_cons]
    omega
  have val_prod_le_lem_4 : (schemeDef_16 S q).boundary
      = SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map (fun D => D.comap q)) := rfl
  have mvpoly_poly_supp_mem_lem_114 : schemeDef_142 S q i
      = (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))).length := rfl
  have main :
      (SchemesCurvesNs932.idealSchemeIdealDef (S.boundary.map (fun D => D.comap q)))[
        (SchemesCurvesNs932.idealSchemeIdealDef ((S.boundary.take i).map (fun D => D.comap q))).length]'hlt
        = (S.boundary[i]'hi).comap q :=
    (SchemesCurvesListsNs4 _ _ _ _ h_step_hyp_44534 rfl hlt hbound).trans
      (SchemesCurvesListsNs _ _ _ hbound)
  exact (SchemesCurvesListsNs4 _ _ _ _ val_prod_le_lem_4 mvpoly_poly_supp_mem_lem_114 (schemes_curves_lt_of_scheme_lem S q i hi h_step_hyp_23722) hlt).trans main

end Count

section Comparison

variable (S : SchemesCurvesNs932.{u}) {X' : Scheme.{u}} (q : X' ⟶ S.scheme)
  (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
  (s' : SchemesCurvesDataNs (schemeDef_16 S q).schemesCurvesDef_52 (schemeDef_16 S q).ideal
      (schemeDef_16 S q).mult (schemeDef_16 S q).boundary)
  (D : SchemesCurvesNs654 q s'.schemesCurvesDef_138.toSchemesCurvesNs174 s.schemesCurvesDef_138.toSchemesCurvesNs174)

theorem schemes_curves_eq_lem_252 :
    D.schemesCurvesDef_12 ≫ s.proj s.length = s'.proj s'.length ≫ q := by
  have h := D.schemes_curves_prop_lem_648.w
  have e1 : s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 s.schemesCurvesDef_138.toSchemesCurvesNs174.length
      = s.proj s.length := schemes_curves_eq_of_ideal_scheme_lem_988 s _
  have e2 : s'.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 s'.schemesCurvesDef_138.toSchemesCurvesNs174.length
      = s'.proj s'.length := schemes_curves_eq_of_ideal_scheme_lem_988 s' _
  rw [e1, e2] at h
  exact h

theorem schemes_curves_eq_lem_1466 :
    D.schemesCurvesDef_12 ≫ (s.proj s.length ≫ S.schemesCurvesDef_52) =
      s'.proj s'.length ≫ (q ≫ S.schemesCurvesDef_52) := by
  have h := schemes_curves_eq_lem_252 S q s s' D
  have h2 : (D.schemesCurvesDef_12 ≫ s.proj s.length) ≫ S.schemesCurvesDef_52
      = (s'.proj s'.length ≫ q) ≫ S.schemesCurvesDef_52 :=
    congrArg (fun f => CategoryStruct.comp f S.schemesCurvesDef_52) h
  exact (Category.assoc D.schemesCurvesDef_12 (s.proj s.length) S.schemesCurvesDef_52).symm.trans
    (h2.trans (Category.assoc (s'.proj s'.length) q S.schemesCurvesDef_52))

theorem schemes_curves_eq_lem_354 [AlgebraicGeometry.Smooth q] (h_step_hyp_23036 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs) :
    s'.ideal s'.length = (s.ideal s.length).comap D.schemesCurvesDef_12 ∧
      SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
        ((s.boundary s.length).map fun A => A.comap D.schemesCurvesDef_12) := by
  have h_step_hyp_49100 : AlgebraicGeometry.Flat q := inferInstance
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s.schemesCurvesDef_138 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV' s'.schemesCurvesDef_138 j hj
  exact SchemesCurvesNs654.schemes_curves_prop_of_ideal_scheme_lem_326 s s' D rfl
    (schemes_curves_prop_of_ideal_lem_256 (S.boundary.map fun A => A.comap q)) hN hN'

private theorem schemes_curves_eq_of_ideal_scheme_lem_740 {A B C : Scheme.{u}} (e : A ⟶ B) (f : A ⟶ C)
    (g : B ⟶ C) (h : e ≫ g = f) (M : C.IdealSheafData) :
    M.comap f = (M.comap g).comap e := by
  subst h
  simp [Scheme.IdealSheafData.comap_comp]

theorem schemes_curves_eq_of_ideal_lem_98 [AlgebraicGeometry.Flat q] (h_step_hyp_23036 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs) (M : S.scheme.IdealSheafData) :
    (s.convex_measure_le_lem_14 s.length M).comap D.schemesCurvesDef_12 = s'.convex_measure_le_lem_14 s'.length (M.comap q) := by
  have h_step_hyp_63110 : s.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 0 = s.isoZero.hom := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_988 s 0, SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_78,
      SchemesCurvesNs430.schemes_curves_eq_lem_10]
  have h_step_hyp_13038 : s'.schemesCurvesDef_138.toSchemesCurvesNs174.schemesCurvesDef_52 0 = s'.isoZero.hom := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_988 s' 0, SchemesCurvesDataNs.schemes_curves_eq_of_ideal_scheme_lem_78,
      SchemesCurvesNs430.schemes_curves_eq_lem_10]
  have hsq := SchemesCurvesNs654.schemes_curves_eq_lem_2288 D 0 (Nat.zero_le _) 0 (Nat.zero_le _)
  rw [h_step_hyp_63110, h_step_hyp_13038] at hsq
  have hs : s.convex_measure_le_lem_14 0 M = M.comap s.isoZero.hom := SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216 _ M
  have hs' : s'.convex_measure_le_lem_14 0 (M.comap q) = (M.comap q).comap s'.isoZero.hom :=
    SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216 _ (M.comap q)
  have h1 : (M.comap q).comap s'.isoZero.hom = M.comap (s'.isoZero.hom ≫ q) :=
    (schemes_curves_eq_of_ideal_scheme_lem_740 s'.isoZero.hom (s'.isoZero.hom ≫ q) q rfl M).symm
  have h2 : M.comap (s'.isoZero.hom ≫ q)
      = (M.comap s.isoZero.hom).comap (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    schemes_curves_eq_of_ideal_scheme_lem_740 (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      (s'.isoZero.hom ≫ q) s.isoZero.hom hsq M
  have h3 : (M.comap s.isoZero.hom).comap (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _))
      = (s.convex_measure_le_lem_14 0 M).comap (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    congrArg (fun I : (s.obj 0).IdealSheafData =>
      I.comap (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _))) hs.symm
  have witt_subspace_eq_zero_lem_174 : s'.convex_measure_le_lem_14 0 (M.comap q)
      = (s.convex_measure_le_lem_14 0 M).comap (D.schemesCurvesDef_638 0 (Nat.zero_le _) 0 (Nat.zero_le _)) :=
    hs'.trans (h1.trans (h2.trans h3))
  refine (SchemesCurvesNs654.schemes_curves_prop_of_ideal_lem_206 D (fun i => s.convex_measure_le_lem_14 i M)
    (fun j => s'.convex_measure_le_lem_14 j (M.comap q)) ?_ ?_ witt_subspace_eq_zero_lem_174 ?_ ?_).symm
  · intro i hi
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s.schemesCurvesDef_138 i hi
  · intro j hj
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV' s'.schemesCurvesDef_138 j hj
  · intro i _
    exact SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_540 _ i M
  · intro j _
    exact SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_540 _ j (M.comap q)

theorem schemes_curves_eq_lem_3356 [AlgebraicGeometry.Flat q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs)
    (i : ℕ) (hi : i < S.boundary.length) (h_eq_hyp_9708 : (S.boundary[i]'hi).comap q = ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (schemes_curves_le_lem_82 S s))).comap D.schemesCurvesDef_12 =
      ⊤ := by
  have h1 : (s.boundary s.length)[i]'(lt_of_lt_of_le hi (schemes_curves_le_lem_82 S s))
      = s.convex_measure_le_lem_14 s.length (S.boundary[i]'hi) := schemes_curves_eq_lem_1036 S s i hi
  have h2 := schemes_curves_eq_of_ideal_lem_98 S q s s' D h_eq_hyp_2502 hV hV' (S.boundary[i]'hi)
  rw [h1, h2, h_eq_hyp_9708, SchemesCurvesNs430.schemes_curves_eq_of_scheme_lem_184]
  rfl

theorem schemes_curves_eq_lem_3742 [AlgebraicGeometry.Flat q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs)
    (i : ℕ) (hi : i < S.boundary.length) (h_step_hyp_23722 : (S.boundary[i]'hi).comap q ≠ ⊤) :
    ((s.boundary s.length)[i]'(lt_of_lt_of_le hi (schemes_curves_le_lem_82 S s))).comap D.schemesCurvesDef_12 =
      (s'.boundary s'.length)[schemeDef_142 S q i]'(lt_of_lt_of_le
        (schemes_curves_lt_of_scheme_lem S q i hi h_step_hyp_23722) (schemes_curves_le_lem_82 (schemeDef_16 S q) s')) := by
  have h1 := schemes_curves_eq_lem_1036 S s i hi
  have h2 := schemes_curves_eq_lem_1036 (schemeDef_16 S q) s' (schemeDef_142 S q i)
    (schemes_curves_lt_of_scheme_lem S q i hi h_step_hyp_23722)
  have h3 := schemes_curves_eq_of_scheme_lem_906 S q i hi h_step_hyp_23722
  rw [h1, h2, h3]
  exact schemes_curves_eq_of_ideal_lem_98 S q s s' D h_eq_hyp_2502 hV hV' (S.boundary[i]'hi)

private theorem schemes_curves_prop_of_ideal_scheme_lem_146 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (hf : f (L[n]'hn) = ⊤) (M : List Z.IdealSheafData)
    (h : SchemesCurvesNs932.SchemesCurvesNs256 ((L.take n).map f) M) :
    SchemesCurvesNs932.SchemesCurvesNs256 ((L.take (n + 1)).map f) M := by
  rw [List.take_succ_eq_append_getElem hn, List.map_append, List.map_cons, List.map_nil, hf]
  exact ideal_prop_lem_20 h

private theorem schemes_curves_prop_of_ideal_scheme_lem_338 {Y Z : Scheme.{u}}
    (f : Y.IdealSheafData → Z.IdealSheafData) (L : List Y.IdealSheafData) (n : ℕ)
    (hn : n < L.length) (M : List Z.IdealSheafData) (m : ℕ) (hm : m < M.length)
    (hf : f (L[n]'hn) = M[m]'hm)
    (h : SchemesCurvesNs932.SchemesCurvesNs256 ((L.take n).map f) (M.take m)) :
    SchemesCurvesNs932.SchemesCurvesNs256 ((L.take (n + 1)).map f) (M.take (m + 1)) := by
  rw [List.take_succ_eq_append_getElem hn, List.take_succ_eq_append_getElem hm, List.map_append,
    List.map_cons, List.map_nil, hf]
  exact schemes_curves_prop_of_ideal_lem_402 h (ideal_eq_lem_482 _)

theorem schemes_curves_le_lem_412 [AlgebraicGeometry.Flat q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs) :
    ∀ n : ℕ, n ≤ S.boundary.length →
      SchemesCurvesNs932.SchemesCurvesNs256
        (((s.boundary s.length).take n).map fun A => A.comap D.schemesCurvesDef_12)
        ((s'.boundary s'.length).take (schemeDef_142 S q n)) := by
  intro n
  induction n with
  | zero =>
      intro _
      rw [schemes_curves_eq_zero_of_scheme_lem_22]
      simp only [List.take_zero, List.map_nil]
      exact ideal_eq_lem_482 _
  | succ n ih =>
      intro hn
      have hi : n < S.boundary.length := by omega
      have ihn := ih (le_of_lt hi)
      have hnlt : n < (s.boundary s.length).length :=
        lt_of_lt_of_le hi (schemes_curves_le_lem_82 S s)
      by_cases h_eq_hyp_9708 : (S.boundary[n]'hi).comap q = ⊤
      · have mvpoly_poly_supp_mem_lem_114 : schemeDef_142 S q (n + 1) = schemeDef_142 S q n :=
          schemes_curves_eq_of_scheme_lem_636 S q n hi h_eq_hyp_9708
        have htop : ((s.boundary s.length)[n]'hnlt).comap D.schemesCurvesDef_12 = ⊤ :=
          schemes_curves_eq_lem_3356 S q s s' D h_eq_hyp_2502 hV hV' n hi h_eq_hyp_9708
        rw [mvpoly_poly_supp_mem_lem_114]
        exact schemes_curves_prop_of_ideal_scheme_lem_146 (fun A => A.comap D.schemesCurvesDef_12)
          (s.boundary s.length) n hnlt htop _ ihn
      · have mvpoly_poly_supp_mem_lem_114 : schemeDef_142 S q (n + 1) = schemeDef_142 S q n + 1 :=
          schemes_curves_eq_of_scheme_lem_282 S q n hi h_eq_hyp_9708
        have h_val_hyp_50 : schemeDef_142 S q n < (s'.boundary s'.length).length :=
          lt_of_lt_of_le (schemes_curves_lt_of_scheme_lem S q n hi h_eq_hyp_9708)
            (schemes_curves_le_lem_82 (schemeDef_16 S q) s')
        have hgp : ((s.boundary s.length)[n]'hnlt).comap D.schemesCurvesDef_12
            = (s'.boundary s'.length)[schemeDef_142 S q n]'h_val_hyp_50 :=
          schemes_curves_eq_lem_3742 S q s s' D h_eq_hyp_2502 hV hV' n hi h_eq_hyp_9708
        rw [mvpoly_poly_supp_mem_lem_114]
        exact schemes_curves_prop_of_ideal_scheme_lem_338 (fun A => A.comap D.schemesCurvesDef_12)
          (s.boundary s.length) n hnlt (s'.boundary s'.length) (schemeDef_142 S q n) h_val_hyp_50 hgp ihn

private theorem schemes_curves_prop_of_ideal_scheme_lem_180 {Z : Scheme.{u}}
    {L L' M M' : List Z.IdealSheafData}
    (h : SchemesCurvesNs932.SchemesCurvesNs256 L M) (hL : L' = L) (hM : M' = M) :
    SchemesCurvesNs932.SchemesCurvesNs256 L' M' := by
  subst hL
  subst hM
  exact h

theorem schemes_curves_eq_lem_358 [AlgebraicGeometry.Flat q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs) :
    SchemesCurvesNs932.SchemesCurvesNs256
      ((s'.boundary s'.length).drop (schemeDef_16 S q).boundary.length)
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.schemesCurvesDef_12) := by
  have hN : ∀ i : ℕ, i ≤ s.length → AlgebraicGeometry.IsNoetherian (s.obj i) := by
    intro i hi
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV s.schemesCurvesDef_138 i hi
  have hN' : ∀ j : ℕ, j ≤ s'.length → AlgebraicGeometry.IsNoetherian (s'.obj j) := by
    intro j hj
    exact SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hV' s'.schemesCurvesDef_138 j hj
  have h_step_hyp_31388 : SchemesCurvesNs932.SchemesCurvesNs256 (s'.boundary s'.length)
      ((s.boundary s.length).map fun A => A.comap D.schemesCurvesDef_12) :=
    (SchemesCurvesNs654.schemes_curves_prop_of_ideal_scheme_lem_326 s s' D rfl
      (schemes_curves_prop_of_ideal_lem_256 (S.boundary.map fun A => A.comap q)) hN hN').2
  have h_step_hyp_61534 := schemes_curves_le_lem_412 S q s s' D h_eq_hyp_2502 hV hV' S.boundary.length le_rfl
  rw [schemes_curves_eq_of_scheme_lem_852] at h_step_hyp_61534
  have h_step_hyp_22218 : (s'.boundary s'.length).take (schemeDef_16 S q).boundary.length ++
      (s'.boundary s'.length).drop (schemeDef_16 S q).boundary.length = s'.boundary s'.length :=
    List.take_append_drop _ _
  have hsplit : (((s.boundary s.length).take S.boundary.length).map fun A => A.comap D.schemesCurvesDef_12) ++
      (((s.boundary s.length).drop S.boundary.length).map fun A => A.comap D.schemesCurvesDef_12) =
      (s.boundary s.length).map fun A => A.comap D.schemesCurvesDef_12 := by
    rw [← List.map_append, List.take_append_drop]
  refine schemes_curves_prop_of_ideal_lem_90 ?_ h_step_hyp_61534.symm
  exact schemes_curves_prop_of_ideal_scheme_lem_180 h_step_hyp_31388 h_step_hyp_22218 hsplit

private theorem schemes_curves_eq_of_ideal_scheme_lem_54 (k : Type u) [Field k] [IsNoetherianRing k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (h : Y ⟶ X)
    (mvpoly_poly_submodule_exists_lem_6 : AlgebraicGeometry.Smooth p) (hfp : AlgebraicGeometry.LocallyOfFiniteType p)
    (h_coeff_eq_hyp_48 : AlgebraicGeometry.Smooth h)
    (hfc : AlgebraicGeometry.LocallyOfFiniteType (h ≫ p))
    (I : X.IdealSheafData) (m : ℕ) :
    SchemesCurvesNs936.idealIdealSchemeDef_16 k (h ≫ p) (I.comap h) m = (SchemesCurvesNs936.idealIdealSchemeDef_16 k p I m).comap h := by
  have := mvpoly_poly_submodule_exists_lem_6
  have := hfp
  have := h_coeff_eq_hyp_48
  have := hfc
  exact SchemesCurvesNs936.schemes_curves_eq_of_ideal_scheme_lem_940 k p h I m

private theorem schemes_curves_eq_of_ideal_scheme_lem_200 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p p' : X ⟶ Spec (CommRingCat.of k))
    (hf : AlgebraicGeometry.LocallyOfFiniteType p)
    (hf' : AlgebraicGeometry.LocallyOfFiniteType p')
    (hp : p = p') (I I' : X.IdealSheafData) (hI : I = I') (m : ℕ) :
    SchemesCurvesNs936.idealIdealSchemeDef_16 k p I m = SchemesCurvesNs936.idealIdealSchemeDef_16 k p' I' m := by
  subst hI
  subst hp
  rfl

theorem schemes_curves_eq_lem_970 [AlgebraicGeometry.Smooth q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (schemeDef_16 S q).schemesCurvesDef_52))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52)) :
    (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148).comap D.schemesCurvesDef_12 = SchemesCurvesNs182.idealDef_224 (schemeDef_16 S q) s' h_finite_hyp_58 := by
  have h_step_hyp_6740 : AlgebraicGeometry.Smooth D.schemesCurvesDef_12 := SchemesCurvesNs654.schemes_curves_prop_lem_36 D
  have hcomp : D.schemesCurvesDef_12 ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)
      = s'.proj s'.length ≫ (q ≫ S.schemesCurvesDef_52) := schemes_curves_eq_lem_1466 S q s s' D
  have h_finite_hyp_114 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (q ≫ S.schemesCurvesDef_52)) := h_finite_hyp_58
  have h_finite_hyp_212 : AlgebraicGeometry.LocallyOfFiniteType
      (D.schemesCurvesDef_12 ≫ (s.proj s.length ≫ S.schemesCurvesDef_52)) := by
    rw [hcomp]
    exact h_finite_hyp_114
  have coreArithmeticDef_2274 : s'.ideal s'.length = (s.ideal s.length).comap D.schemesCurvesDef_12 :=
    (schemes_curves_eq_lem_354 S q s s' D h_eq_hyp_2502 hV hV').1
  have e1 := SchemesCurvesNs182.schemes_curves_eq_lem_3034 S s h_finite_hyp_148
  have e2 := SchemesCurvesNs182.schemes_curves_eq_lem_3034 (schemeDef_16 S q) s' h_finite_hyp_58
  have h1 : (SchemesCurvesNs182.idealDef_224 S s h_finite_hyp_148).comap D.schemesCurvesDef_12
      = (SchemesCurvesNs936.idealIdealSchemeDef_16 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length)
          S.mult).comap D.schemesCurvesDef_12 :=
    congrArg (fun J : (s.obj s.length).IdealSheafData => J.comap D.schemesCurvesDef_12) e1
  have h2 := schemes_curves_eq_of_ideal_scheme_lem_54 S.base (s.proj s.length ≫ S.schemesCurvesDef_52) D.schemesCurvesDef_12
    polynomial_rings_eq_of_mvpoly_poly_lem_560 h_finite_hyp_148 h_step_hyp_6740 h_finite_hyp_212 (s.ideal s.length) S.mult
  have h3 := schemes_curves_eq_of_ideal_scheme_lem_200 S.base (D.schemesCurvesDef_12 ≫ (s.proj s.length ≫ S.schemesCurvesDef_52))
    (s'.proj s'.length ≫ (q ≫ S.schemesCurvesDef_52)) h_finite_hyp_212 h_finite_hyp_114 hcomp
    ((s.ideal s.length).comap D.schemesCurvesDef_12) (s'.ideal s'.length) coreArithmeticDef_2274.symm S.mult
  have h4 : SchemesCurvesNs936.idealIdealSchemeDef_16 S.base (s'.proj s'.length ≫ (q ≫ S.schemesCurvesDef_52))
      (s'.ideal s'.length) S.mult = SchemesCurvesNs182.idealDef_224 (schemeDef_16 S q) s' h_finite_hyp_58 := e2.symm
  exact h1.trans (h2.symm.trans (h3.trans h4))

private theorem schemes_curves_eq_of_ideal_scheme_lem_148 {k : Type u} [inst : Field k] {X : Scheme.{u}}
    {p p' : X ⟶ Spec (CommRingCat.of k)} {I I' : X.IdealSheafData} {m m' : ℕ}
    {E E' : List X.IdealSheafData}
    (hp : p = p') (hI : I = I') (hm : m = m') (hE : E = E') :
    SchemesCurvesNs932.mk k X p I m E = SchemesCurvesNs932.mk k X p' I' m' E' := by
  subst hp
  subst hI
  subst hm
  subst hE
  rfl

theorem schemes_curves_prop_of_ideal_lem_334 [AlgebraicGeometry.Smooth q] (h_eq_hyp_2502 : SchemesCurvesNs356.{u})
    (hV : S.CoreArithmeticModelNs) (hV' : (schemeDef_16 S q).CoreArithmeticModelNs)
    (h_finite_hyp_148 : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (h_finite_hyp_58 : AlgebraicGeometry.LocallyOfFiniteType
      (s'.proj s'.length ≫ (schemeDef_16 S q).schemesCurvesDef_52))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep h_step_hyp_62730 : ℕ) :
    ((SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemeDef_36 (s'.obj s'.length)
          (D.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
          D.schemesCurvesDef_12).idealDef_138
        (@List.append (s'.obj s'.length).IdealSheafData
          (extra.map fun A => A.comap D.schemesCurvesDef_12)
          ((s'.boundary s'.length).drop h_step_hyp_62730)) =
      SchemesCurvesNs504.idealDef_54 (schemeDef_16 S q) s' h_finite_hyp_58
        (extra.map fun A => A.comap D.schemesCurvesDef_12) h_step_hyp_62730 := by
  refine schemes_curves_eq_of_ideal_scheme_lem_148 (k := S.base) (inst := S.instField) (X := s'.obj s'.length)
    (p := D.schemesCurvesDef_12 ≫ (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).schemesCurvesDef_52)
    (p' := (SchemesCurvesNs504.idealDef_54 (schemeDef_16 S q) s' h_finite_hyp_58
      (extra.map fun A => A.comap D.schemesCurvesDef_12) h_step_hyp_62730).schemesCurvesDef_52)
    (I := (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).ideal.comap D.schemesCurvesDef_12)
    (I' := (SchemesCurvesNs504.idealDef_54 (schemeDef_16 S q) s' h_finite_hyp_58
      (extra.map fun A => A.comap D.schemesCurvesDef_12) h_step_hyp_62730).ideal)
    (m := (SchemesCurvesNs504.idealDef_54 S s h_finite_hyp_148 extra keep).mult)
    (m' := (SchemesCurvesNs504.idealDef_54 (schemeDef_16 S q) s' h_finite_hyp_58
      (extra.map fun A => A.comap D.schemesCurvesDef_12) h_step_hyp_62730).mult)
    (E := @List.append (s'.obj s'.length).IdealSheafData
      (extra.map fun A => A.comap D.schemesCurvesDef_12) ((s'.boundary s'.length).drop h_step_hyp_62730))
    (E' := (SchemesCurvesNs504.idealDef_54 (schemeDef_16 S q) s' h_finite_hyp_58
      (extra.map fun A => A.comap D.schemesCurvesDef_12) h_step_hyp_62730).boundary)
    (hp := ?_) (hI := ?_) (hm := ?_) (hE := ?_)
  · simp only [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_18]
    exact schemes_curves_eq_lem_1466 S q s s' D
  · simp only [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396]
    exact schemes_curves_eq_lem_970 S q s s' D h_eq_hyp_2502 hV hV' h_finite_hyp_148 h_finite_hyp_58 polynomial_rings_eq_of_mvpoly_poly_lem_560
  · rfl
  · rfl

end Comparison

end SchemesCurvesListsNs2

end SchemesCurvesNs936

end
