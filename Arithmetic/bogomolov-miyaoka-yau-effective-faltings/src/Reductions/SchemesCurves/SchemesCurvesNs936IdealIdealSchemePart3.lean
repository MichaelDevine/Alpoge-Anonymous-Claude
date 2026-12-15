import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart22
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs416

def idealIdealSchemeDef_32 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (B : (d.obj 0).IdealSheafData) (t : ℕ) :
    (d.obj t).IdealSheafData :=
  Nat.rec (motive := fun n => (d.obj n).IdealSheafData) B
    (fun n ih => ih.comap (d.map n)) t

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_416 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (B : (d.obj 0).IdealSheafData) :
    idealIdealSchemeDef_32 d B 0 = B := rfl

@[simp]
theorem schemes_curves_eq_of_ideal_scheme_lem_502 {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (B : (d.obj 0).IdealSheafData)
    (t : ℕ) : idealIdealSchemeDef_32 d B (t + 1) = (idealIdealSchemeDef_32 d B t).comap (d.map t) := rfl

theorem supp_subset_of_ideal_scheme_lem_10 {Y Y' : Scheme.{u}} [IsLocallyNoetherian Y']
    (π : Y' ⟶ Y) (Z D : Y.IdealSheafData) :
    ((idealIdealSchemeDef_4 π Z D).support : Set Y') ⊆ ⇑π.base ⁻¹' (D.support : Set Y) := by
  have h2 : (((D.comap π).support : Closeds Y') : Set Y') = ⇑π.base ⁻¹' (D.support : Set Y) := by
    rw [Scheme.IdealSheafData.support_comap]; rfl
  have polynomial_rings_eq_lem_148 : IsClosed (((D.comap π).support : Closeds Y') : Set Y') :=
    (D.comap π).support.2
  rw [supp_eq_of_ideal_scheme_lem_6 π Z D, ← h2]
  exact closure_minimal Set.sdiff_subset polynomial_rings_eq_lem_148

theorem schemes_curves_le_of_ideal_disjoint_lem {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : SchemesCurvesNs430 X) (L : ℕ) (hL : L ≤ d.length)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (SchemesCurvesNs430.proj d t ≫ p))
    (B₀ : (d.obj 0).IdealSheafData)
    (hB₀ : IsIdealSchemePropPred2 (SchemesCurvesNs430.proj d 0 ≫ p) B₀)
    (h_step_hyp_60468 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((idealIdealSchemeDef_32 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsIdealSchemePropPred2 (SchemesCurvesNs430.proj d t ≫ p) (idealIdealSchemeDef_32 d B₀ t) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact hB₀
  | succ n ih =>
    intro hn
    have prop_fld_1452 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt prop_fld_1452
    have h1 : AlgebraicGeometry.Smooth (SchemesCurvesNs430.proj d n ≫ p) := polynomial_rings_eq_of_mvpoly_poly_lem_560 n hnle
    have hcomp : SchemesCurvesNs430.proj d (n + 1) ≫ p = d.map n ≫ SchemesCurvesNs430.proj d n ≫ p := by
      rw [SchemesCurvesNs430.schemes_curves_eq_lem_1588, Category.assoc]
    have h2 : AlgebraicGeometry.Smooth (d.map n ≫ SchemesCurvesNs430.proj d n ≫ p) := by
      rw [← hcomp]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_560 (n + 1) hn
    have hbl : SchemesCurvesNs742 (d.map n) (d.center n) := d.prop_fld_1030 n (lt_of_lt_of_le prop_fld_1452 hL)
    have hres := schemes_curves_prop_of_ideal_disjoint_lem_2 (SchemesCurvesNs430.proj d n ≫ p) (d.map n)
      (d.center n) (idealIdealSchemeDef_32 d B₀ n) hbl (ih hnle) (h_step_hyp_60468 n prop_fld_1452)
    rw [schemes_curves_eq_of_ideal_scheme_lem_502, hcomp]
    exact hres

theorem schemes_curves_prop_of_ideal_disjoint_lem {X : Scheme.{u}} (d : SchemesCurvesNs430 X) (L : ℕ)
    (h_step_hyp_18930 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_disjoint_hyp_30 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_lt_hyp_528 : ∀ t, t < L → K (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (K t))
    (h_lt_hyp_6 : ∀ t, t < L → A (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (A t))
    (h_step_hyp_60468 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((idealIdealSchemeDef_32 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L →
      K t = A t * idealIdealSchemeDef_32 d B₀ t ∧
        Disjoint ((A t).support : Set (d.obj t))
          ((idealIdealSchemeDef_32 d B₀ t).support : Set (d.obj t)) := by
  intro t
  induction t with
  | zero =>
    intro _
    exact ⟨hK0, h_disjoint_hyp_30⟩
  | succ n ih =>
    intro hn
    have prop_fld_1452 : n < L := Nat.lt_of_succ_le hn
    have hnle : n ≤ L := le_of_lt prop_fld_1452
    obtain ⟨h_ideal_norm_ideal_ne_zero_hyp_6, hdn⟩ := ih hnle
    have h_step_hyp_30736 : IsLocallyNoetherian (d.obj (n + 1)) := h_step_hyp_18930 (n + 1) hn
    have hmul : K (n + 1) = A (n + 1) * idealIdealSchemeDef_32 d B₀ (n + 1) := by
      rw [h_lt_hyp_528 n prop_fld_1452, h_ideal_norm_ideal_ne_zero_hyp_6, schemes_curves_eq_of_ideal_disjoint_lem (d.map n) (d.center n)
        (A n) (idealIdealSchemeDef_32 d B₀ n) (h_step_hyp_60468 n prop_fld_1452).symm, h_lt_hyp_6 n prop_fld_1452, schemes_curves_eq_of_ideal_scheme_lem_502]
    refine ⟨hmul, ?_⟩
    have h_supp_subset_hyp_16 : ((A (n + 1)).support : Set (d.obj (n + 1))) ⊆
        ⇑(d.map n).base ⁻¹' ((A n).support : Set (d.obj n)) := by
      rw [h_lt_hyp_6 n prop_fld_1452]
      exact supp_subset_of_ideal_scheme_lem_10 (d.map n) (d.center n) (A n)
    have h_step_hyp_61742 : ((((idealIdealSchemeDef_32 d B₀ n).comap (d.map n)).support : Closeds (d.obj (n + 1))) :
          Set (d.obj (n + 1))) =
        ⇑(d.map n).base ⁻¹' ((idealIdealSchemeDef_32 d B₀ n).support : Set (d.obj n)) := by
      rw [Scheme.IdealSheafData.support_comap]; rfl
    rw [schemes_curves_eq_of_ideal_scheme_lem_502, h_step_hyp_61742]
    rw [Set.disjoint_left] at hdn ⊢
    intro x hx hx'
    exact hdn (h_supp_subset_hyp_16 hx) hx'

theorem schemes_curves_prop_of_ideal_disjoint_lem_6 {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) (d : SchemesCurvesNs430 X) (L : ℕ) (hL : L ≤ d.length)
    (h_step_hyp_18930 : ∀ t, t ≤ L → IsLocallyNoetherian (d.obj t))
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ t, t ≤ L → AlgebraicGeometry.Smooth (SchemesCurvesNs430.proj d t ≫ p))
    (K A : ∀ t : ℕ, (d.obj t).IdealSheafData) (B₀ : (d.obj 0).IdealSheafData)
    (hK0 : K 0 = A 0 * B₀)
    (h_disjoint_hyp_30 : Disjoint ((A 0).support : Set (d.obj 0)) ((B₀).support : Set (d.obj 0)))
    (h_lt_hyp_528 : ∀ t, t < L → K (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (K t))
    (h_lt_hyp_6 : ∀ t, t < L → A (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (A t))
    (hB₀ : IsIdealSchemePropPred2 (SchemesCurvesNs430.proj d 0 ≫ p) B₀)
    (hA : ∀ t, t ≤ L → IsIdealSchemePropPred2 (SchemesCurvesNs430.proj d t ≫ p) (A t))
    (h_step_hyp_60468 : ∀ t, t < L →
      Disjoint (((d.center t).support : Set (d.obj t)))
        ((idealIdealSchemeDef_32 d B₀ t).support : Set (d.obj t))) :
    ∀ t, t ≤ L → IsIdealSchemePropPred2 (SchemesCurvesNs430.proj d t ≫ p) (K t) := by
  intro t ht
  have hst : AlgebraicGeometry.Smooth (SchemesCurvesNs430.proj d t ≫ p) := polynomial_rings_eq_of_mvpoly_poly_lem_560 t ht
  have hf := schemes_curves_prop_of_ideal_disjoint_lem d L h_step_hyp_18930 K A B₀ hK0 h_disjoint_hyp_30 h_lt_hyp_528 h_lt_hyp_6 h_step_hyp_60468 t ht
  have hB := schemes_curves_le_of_ideal_disjoint_lem p d L hL polynomial_rings_eq_of_mvpoly_poly_lem_560 B₀ hB₀ h_step_hyp_60468 t ht
  rw [hf.1]
  exact schemes_curves_prop_of_ideal_disjoint_lem_4 (SchemesCurvesNs430.proj d t ≫ p) (A t)
    (idealIdealSchemeDef_32 d B₀ t) (hA t ht) hB hf.2

end SchemesCurvesNs416

end SchemesCurvesNs936

end
