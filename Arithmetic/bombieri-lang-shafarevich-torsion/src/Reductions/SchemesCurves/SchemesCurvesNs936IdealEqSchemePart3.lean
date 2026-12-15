import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936IdealEq184
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs810
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppSchemePart5
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme84
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealSchemePart4
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSchemeIdealPart3
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart12
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936CenterSchemesCurvesNs646
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs350
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936SplittingIdealIdeal52
import Reductions.SchemesCurves.SchemesCurvesNs936BaseSuppSubsetIdeal
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart10
import Reductions.SchemesCurves.SchemesCurvesNs936IdealScheme66
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart7
import Reductions.SchemesCurves.SchemesCurvesNs936AppendIdealIdealLe
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs356
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesIdealPart11
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs430
import Reductions.SchemesCurves.SchemesCurvesNs936IdealSuppScheme
import Reductions.SchemesCurves.SchemesCurvesNs936CoreArithmeticEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealAbs8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesNs674
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart27
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart85
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace SchemesCurvesNs936

namespace SchemesCurvesNs430

theorem ideal_eq_of_scheme_lem_108 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (L : List X.IdealSheafData) (i : ℕ) :
    d.idealAbsDef_24 L i = L.map (d.convex_measure_le_lem_14 i) ++ d.idealAbsDef_24 ([] : List X.IdealSheafData) i := by
  have h := d.schemes_curves_eq_of_ideal_scheme_lem_518 L ([] : List X.IdealSheafData) i
  rwa [List.append_nil] at h

private theorem schemes_curves_prop_of_ideal_supp_lem_72 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (D : X.IdealSheafData)
    (K : ∀ t : ℕ, (d.obj t).IdealSheafData) (h0 : K 0 = D.comap d.isoZero.hom)
    (core_arithmetic_exists_lem_630 : ∀ t, t < d.length →
      K (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (hsupp : ∀ (i : ℕ), i < d.length → ∀ (A B : (d.obj i).IdealSheafData),
      ((A.support : Set ↥(d.obj i)) ⊆ (B.support : Set ↥(d.obj i))) →
      ((idealIdealSchemeDef_4 (d.map i) (d.center i) A).support : Set ↥(d.obj (i + 1))) ⊆
        ((idealIdealSchemeDef_4 (d.map i) (d.center i) B).support : Set ↥(d.obj (i + 1))))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.convex_measure_le_lem_14 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  have key : ∀ s, s ≤ d.length →
      ((d.convex_measure_le_lem_14 s D).support : Set ↥(d.obj s)) ⊆ ((K s).support : Set ↥(d.obj s)) := by
    intro s
    induction s with
    | zero =>
        intro _ x hx
        have hz : K 0 = d.convex_measure_le_lem_14 0 D := by rw [h0, schemes_curves_eq_of_ideal_scheme_lem_216]
        rw [hz]
        exact hx
    | succ n ih =>
        intro hn
        have hlt : n < d.length := hn
        have hle := ih (Nat.le_of_lt hlt)
        rcases core_arithmetic_exists_lem_630 n hlt with hh | hh
        · rw [hh, schemes_curves_eq_of_ideal_scheme_lem_540]
          exact hsupp n hlt (d.convex_measure_le_lem_14 n D) (K n) hle
        · rw [hh, schemes_curves_eq_of_ideal_scheme_lem_540]
          intro y hy
          have h1 := supp_subset_of_ideal_scheme_lem_30 (d.map n) (d.center n)
            (d.convex_measure_le_lem_14 n D) hy
          have h2 := hle h1
          exact (supp_iff_of_ideal_lem_12 ((K n).comap (d.map n)) y).1
            (le_trans ((supp_iff_of_ideal_lem_12 (K n) _).2 h2)
              (schemes_curves_le_of_ideal_scheme_lem_180 (d.map n) (K n) y))
  exact key t ht

theorem supp_subset_of_ideal_scheme_lem_22 {X : Scheme.{u}} (d : SchemesCurvesNs430 X)
    (hN : ∀ i ≤ d.length, AlgebraicGeometry.IsLocallyNoetherian (d.obj i))
    (D : X.IdealSheafData) (K : ∀ t : ℕ, (d.obj t).IdealSheafData)
    (h0 : K 0 = D.comap d.isoZero.hom)
    (core_arithmetic_exists_lem_630 : ∀ t, t < d.length →
      K (t + 1) = idealIdealSchemeDef_4 (d.map t) (d.center t) (K t) ∨
        K (t + 1) = (K t).comap (d.map t))
    (t : ℕ) (ht : t ≤ d.length) :
    ((d.convex_measure_le_lem_14 t D).support : Set ↥(d.obj t)) ⊆ ((K t).support : Set ↥(d.obj t)) := by
  refine schemes_curves_prop_of_ideal_supp_lem_72 d D K h0 core_arithmetic_exists_lem_630 ?_ t ht
  intro i hi A B hAB
  have := hN (i + 1) hi
  have := SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 (d.map i) (d.center i) A
  have := SchemesCurvesNs936.schemes_curves_prop_of_ideal_scheme_lem_256 (d.map i) (d.center i) B
  rw [supp_eq_of_ideal_scheme_lem_36, supp_eq_of_ideal_scheme_lem_36]
  exact closure_mono (Set.sdiff_subset_sdiff_left (Set.preimage_mono hAB))

end SchemesCurvesNs430

namespace SchemesCurvesNs246

private theorem schemes_curves_eq_of_ideal_scheme_lem_24 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (m : ℕ) (hm : 1 ≤ m)
    (hempty : IsIdealAbsIdealIffPred2 A m = ∅) : idealIdealDef_2 k p A m = ⊤ := by
  have hlt : m - 1 < m := by omega
  have h := schemes_curves_eq_of_ideal_scheme_lem_612 k p A (r := m - 1) (m := m) hlt
  rw [show m - (m - 1) = 1 from by omega, hempty] at h
  refine (Scheme.IdealSheafData.supp_iff_of_ideal_scheme_lem_10 _).2 ?_
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  have hy' : y ∈ IsIdealAbsIdealIffPred2 (idealAbsDef_28 k p (m - 1) A) 1 := by
    refine (supp_iff_of_ideal_lem_2 _ y).2 ?_
    rw [← schemes_curves_eq_of_ideal_lem_392]
    exact hy
  rw [h] at hy'
  exact hy'

private theorem schemes_curves_le_of_ideal_sum_lem (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (c : ℕ → ℕ)
    (hc : IsSchemesCurvesLePred40 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * c j) :
    (List.map (fun j => idealAbsDef_28 k p j A ^ c j) (List.range μ)).prod ≤
      idealIdealSchemeDef_16 k p A μ := by
  unfold SchemesCurvesNs936.idealIdealSchemeDef_16 SchemesCurvesNs936.idealIdealSchemeDef_10
  exact le_iSup
    (fun d : {e : ℕ → ℕ // IsSchemesCurvesLePred40 μ ≤ ∑ j ∈ Finset.range μ, (μ - j) * e j} =>
      (List.map (fun j => idealAbsDef_28 k p j A ^ d.1 j) (List.range μ)).prod) ⟨c, hc⟩

private theorem ideal_mem_of_scheme_lem_12 {X : Scheme.{u}} (x : ↥X) :
    ∀ L : List X.IdealSheafData, (∀ I ∈ L, IsIdealPrimeAbsExistsPred4 I x = ⊤) → IsIdealPrimeAbsExistsPred4 L.prod x = ⊤ := by
  intro L
  induction L with
  | nil =>
      intro _
      have h0 := schemes_curves_eq_of_ideal_lem_284 (⊤ : X.IdealSheafData) 0 x
      rw [pow_zero, pow_zero] at h0
      rw [List.prod_nil, h0, Ideal.one_eq_top]
  | cons I L ih =>
      intro h
      rw [List.prod_cons, schemes_curves_eq_of_ideal_lem_438, h I (by simp),
        ih (fun J matrix_eq_zero_lem_168 => h J (by simp [matrix_eq_zero_lem_168]))]
      simp

private theorem schemes_curves_eq_of_ideal_scheme_lem_188 (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (hempty : IsIdealAbsIdealIffPred2 A μ = ∅) : IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) = ∅ := by
  have hE : 1 ≤ IsSchemesCurvesLePred40 μ := abs_le_lem_1602 μ
  have matrix_eq_lem_588 : idealIdealDef_2 k p A μ = ⊤ :=
    schemes_curves_eq_of_ideal_scheme_lem_24 k p A μ hμ hempty
  have h_step_hyp_11550 : ∀ y : ↥P, IsIdealPrimeAbsExistsPred4 (idealAbsDef_28 k p (μ - 1) A) y = ⊤ := by
    intro y
    rw [← schemes_curves_eq_of_ideal_lem_392, matrix_eq_lem_588]
    exact ideal_eq_lem_360 y
  have hsum : (∑ j ∈ Finset.range μ, (μ - j) * (if j = μ - 1 then IsSchemesCurvesLePred40 μ else 0))
      = IsSchemesCurvesLePred40 μ := by
    rw [Finset.sum_eq_single (μ - 1)]
    · simp [show μ - (μ - 1) = 1 from by omega]
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (show μ - 1 < μ from by omega)) hcon
  have hle : (List.map
      (fun j => idealAbsDef_28 k p j A ^ (if j = μ - 1 then IsSchemesCurvesLePred40 μ else 0))
      (List.range μ)).prod ≤ idealIdealSchemeDef_16 k p A μ :=
    schemes_curves_le_of_ideal_sum_lem k p A μ
      (fun j => if j = μ - 1 then IsSchemesCurvesLePred40 μ else 0) (le_of_eq hsum.symm)
  ext x
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hx
  have mvpoly_poly_tot_deg_le_lem_206 : IsIdealPrimeAbsExistsPred4 (List.map
      (fun j => idealAbsDef_28 k p j A ^ (if j = μ - 1 then IsSchemesCurvesLePred40 μ else 0))
      (List.range μ)).prod x = ⊤ := by
    refine ideal_mem_of_scheme_lem_12 x _ ?_
    intro I hI
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hI
    simp only [schemes_curves_eq_of_ideal_lem_284]
    split_ifs with h_step_hyp_38906
    · rw [h_step_hyp_38906, h_step_hyp_11550 x, ← Ideal.one_eq_top, one_pow]
    · rw [pow_zero]
      exact Ideal.one_eq_top
  have hmono := schemes_curves_le_of_ideal_lem_36 hle x
  rw [mvpoly_poly_tot_deg_le_lem_206] at hmono
  have htop : IsIdealPrimeAbsExistsPred4 (idealIdealSchemeDef_16 k p A μ) x = ⊤ := top_le_iff.mp hmono
  have hx1 : x ∈ IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_16 k p A μ) 1 :=
    schemes_curves_subset_of_ideal_lem (idealIdealSchemeDef_16 k p A μ) hE hx
  have hxs : x ∈ (idealIdealSchemeDef_16 k p A μ).support := (supp_iff_of_ideal_lem_2 _ x).1 hx1
  exact ((supp_iff_of_ideal_lem_14 _ x).1 hxs) htop

theorem schemes_curves_prop_of_ideal_scheme_lem_130 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (k : Type u) [Field k] [CharZero k]
    {P : Scheme.{u}} (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ)
    (h_step_hyp_30152 : ∀ x : ↥P, idealIdealDef_62 A x ≤ (μ : ℕ∞)) (H : P.IdealSheafData)
    (hH : SchemesCurvesNs646 k p A μ H) :
    SchemesCurvesNs646 k p (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) H := by
  by_cases coeff_ne_zero_of_val_lem : (IsIdealAbsIdealIffPred2 A μ).Nonempty
  · have hmax : IdealStruct26 A μ := ⟨(schemes_curves_le_of_ideal_lem_22 A μ).2 h_step_hyp_30152, coeff_ne_zero_of_val_lem⟩
    have hcs : IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) = IsIdealAbsIdealIffPred2 A μ :=
      (h_eq_hyp_2502.val_fld_6468.schemes_curves_eq_lem_1250 k P p A μ hμ hmax (IsSchemesCurvesLePred40 μ)
        (abs_le_lem_1602 μ)).1
    have hmi : idealIdealDef_2 k p (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) = idealIdealDef_2 k p A μ :=
      h_eq_hyp_2502.val_fld_6468.schemes_curves_eq_lem_2986 k P p A μ hμ hmax (IsSchemesCurvesLePred40 μ)
        (abs_le_lem_1602 μ)
    intro x
    obtain ⟨U, h_step_hyp_37136, hxU, h_mem_hyp_3830⟩ := hH x
    refine ⟨U, h_step_hyp_37136, hxU, ?_⟩
    rcases h_mem_hyp_3830 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_hyp_46074, h_step_hyp_44102⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact hdisj
    · refine Or.inr ⟨n, c, j, h_step_hyp_46074, ?_⟩
      intro i
      rw [hmi]
      exact h_step_hyp_44102 i
  · rw [Set.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have hcs : IsIdealAbsIdealIffPred2 (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) = ∅ :=
      schemes_curves_eq_of_ideal_scheme_lem_188 k p A μ hμ coeff_ne_zero_of_val_lem
    have h1 : idealIdealDef_2 k p A μ = ⊤ :=
      schemes_curves_eq_of_ideal_scheme_lem_24 k p A μ hμ coeff_ne_zero_of_val_lem
    have h2 : idealIdealDef_2 k p (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ) = ⊤ :=
      schemes_curves_eq_of_ideal_scheme_lem_24 k p (idealIdealSchemeDef_16 k p A μ) (IsSchemesCurvesLePred40 μ)
        (abs_le_lem_1602 μ) hcs
    intro x
    obtain ⟨U, h_step_hyp_37136, hxU, h_mem_hyp_3830⟩ := hH x
    refine ⟨U, h_step_hyp_37136, hxU, ?_⟩
    rcases h_mem_hyp_3830 with ⟨hdisj, htop⟩ | ⟨n, c, j, h_step_hyp_46074, h_step_hyp_44102⟩
    · refine Or.inl ⟨?_, htop⟩
      rw [hcs]
      exact Set.disjoint_left.2 (fun y hy => ((Set.mem_empty_iff_false y).mp hy).elim)
    · refine Or.inr ⟨n, c, j, h_step_hyp_46074, ?_⟩
      intro i
      rw [h2, ← h1]
      exact h_step_hyp_44102 i

theorem schemes_curves_finite_lem_52 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.LocallyOfFiniteType (s.proj i ≫ S.schemesCurvesDef_52) := by
  have h := (h_eq_hyp_2502.val_fld_2082 S hV s.schemesCurvesDef_138 i hi).val_fld_6262
  simp at h
  with_unfolding_all exact h

theorem schemes_curves_prop_lem_1256 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (i : ℕ) (hi : i ≤ s.length) :
    AlgebraicGeometry.Smooth (s.proj i ≫ S.schemesCurvesDef_52) := by
  have h := (h_eq_hyp_2502.val_fld_2082 S hV s.schemesCurvesDef_138 i hi).smooth
  simp at h
  with_unfolding_all exact h

theorem schemes_curves_eq_of_ideal_scheme_lem_936 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData}
    (s : SchemesCurvesDataNs p I m E) (H : X.IdealSheafData) (i : ℕ) :
    SchemesCurvesNs346.idealAbsDef_30 s H i = s.toSchemesCurvesNs430.convex_measure_le_lem_14 i H := by
  induction i with
  | zero =>
      rewrite [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_490, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_216]
      rfl
  | succ n ih =>
      rewrite [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_266, SchemesCurvesNs430.schemes_curves_eq_of_ideal_scheme_lem_540, ih]
      rfl

theorem schemes_curves_prop_of_ideal_lem_168 (S : SchemesCurvesNs932.{u})
    (u : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary) (H : S.scheme.IdealSheafData)
    (hH : SchemesCurvesNs108 S.schemesCurvesDef_52 [H]) :
    SchemesCurvesNs108 (u.proj 0 ≫ S.schemesCurvesDef_52) [SchemesCurvesNs346.idealAbsDef_30 u H 0] := by
  have h_step_hyp_27034 : u.proj 0 = u.isoZero.hom := u.proj_zero
  have h := schemes_curves_eq_of_ideal_scheme_lem_560 S.schemesCurvesDef_52 u.isoZero [H] hH
  rw [SchemesCurvesNs346.schemes_curves_eq_of_ideal_lem_490 u H, h_step_hyp_27034]
  exact h

private theorem schemes_curves_eq_of_ideal_scheme_lem_172 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData)
    (hf : ∀ j, j ≠ 0 → f j = 1) (n : ℕ) :
    (List.map f (List.range (n + 1))).prod = f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih]
      simp [hf (m + 1) (Nat.succ_ne_zero m)]

private theorem supp_subset_of_ideal_scheme_lem_36 {X : Scheme.{u}} (A : X.IdealSheafData) (e : ℕ) :
    ((A ^ e).support : Set ↥X) ⊆ (A.support : Set ↥X) := by
  intro x hx
  have hx' : IsIdealPrimeAbsExistsPred4 (A ^ e) x ≠ ⊤ := (supp_iff_of_ideal_lem_14 (A ^ e) x).1 hx
  refine (supp_iff_of_ideal_lem_14 A x).2 ?_
  intro htop
  exact hx' (by rw [schemes_curves_eq_of_ideal_lem_284, htop, ← Ideal.one_eq_top, one_pow])

private theorem schemes_curves_le_of_ideal_scheme_lem_64 (k : Type u) [Field k] [CharZero k] {P : Scheme.{u}}
    (p : P ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p]
    [AlgebraicGeometry.LocallyOfFiniteType p] (A : P.IdealSheafData) (μ : ℕ) (hμ : 1 ≤ μ) :
    A ^ IsSchemesCurvesLePred40 μ ≤ idealIdealSchemeDef_16 k p A μ := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, μ = n + 1 := ⟨μ - 1, by omega⟩
  have core_arithmetic_exists_lem_828 : idealAbsDef_28 k p 0 A = A := rfl
  have hsum : (∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0)) = (n + 1) * IsSchemesCurvesLePred40 (n + 1) := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hcon
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hcon
  have hc : IsSchemesCurvesLePred40 (n + 1) ≤ ∑ j ∈ Finset.range (n + 1),
      ((n + 1) - j) * (if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0) := by
    rw [hsum]
    calc IsSchemesCurvesLePred40 (n + 1) = 1 * IsSchemesCurvesLePred40 (n + 1) := (one_mul _).symm
      _ ≤ (n + 1) * IsSchemesCurvesLePred40 (n + 1) :=
          Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le n)) (le_refl _)
  have hle := schemes_curves_le_of_ideal_sum_lem k p A (n + 1)
    (fun j => if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0) hc
  have hf : ∀ j : ℕ, j ≠ 0 →
      idealAbsDef_28 k p j A ^ (if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0) = 1 := by
    intro j hj
    simp [hj]
  have hA : A ^ IsSchemesCurvesLePred40 (n + 1) ≤
      (List.map (fun j => idealAbsDef_28 k p j A ^ (if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0))
        (List.range (n + 1))).prod := by
    rw [schemes_curves_eq_of_ideal_scheme_lem_172
      (fun j => idealAbsDef_28 k p j A ^ (if j = 0 then IsSchemesCurvesLePred40 (n + 1) else 0)) hf n]
    simp [core_arithmetic_exists_lem_828]
  exact le_trans hA hle

theorem schemes_curves_prop_of_ideal_lem_18 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u}) (hV : S.CoreArithmeticModelNs)
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (h_step_hyp_59650 : SchemesCurvesNs108 (s.proj s.length ≫ S.schemesCurvesDef_52)
      (extra ++ (s.boundary s.length).drop keep)) :
    (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs := by
  have h_step_hyp_24042 := h_eq_hyp_2502.val_fld_2082 S hV s.schemesCurvesDef_138 s.length (le_refl s.length)
  constructor
  case charZero => exact hV.charZero
  case val_fld_6262 =>
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142]
    exact hft
  case one_le_mult =>
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_106]
    exact abs_le_lem_1602 S.mult
  case quasiCompact =>
    have h := h_step_hyp_24042.quasiCompact
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142]
    simp at h
    with_unfolding_all exact h
  case smooth =>
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142]
    exact schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
  case val_fld_1686 =>
    rw [SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_142, SchemesCurvesNs504.schemes_curves_eq_of_ideal_lem_4]
    exact h_step_hyp_59650
  case val_fld_2740 =>
    have h_step_hyp_28710 := h_step_hyp_24042.val_fld_2740
    have hsupp : ((SchemesCurvesNs182.idealDef_224 S s hft).support : Set ↥(s.obj s.length)) ⊆
        ((s.ideal s.length).support : Set ↥(s.obj s.length)) := by
      have : CharZero S.base := hV.charZero
      have : AlgebraicGeometry.Smooth (s.proj s.length ≫ S.schemesCurvesDef_52) :=
        schemes_curves_prop_lem_1256 h_eq_hyp_2502 S hV s s.length (le_refl s.length)
      have := hft
      have deriv_coeff_nat_deg_le_lem_6 := schemes_curves_le_of_ideal_scheme_lem_64 S.base (s.proj s.length ≫ S.schemesCurvesDef_52)
        (s.ideal s.length) S.mult hV.one_le_mult
      exact Set.Subset.trans (Scheme.IdealSheafData.support_antitone deriv_coeff_nat_deg_le_lem_6)
        (supp_subset_of_ideal_scheme_lem_36 (s.ideal s.length) (IsSchemesCurvesLePred40 S.mult))
    rw [SchemesCurvesNs182.schemes_curves_eq_of_ideal_lem_396]
    unfold SchemesCurvesNs936.SchemesCurvesNs420
    intro T hT hsub
    exact h_step_hyp_28710 T hT (Set.Subset.trans hsub hsupp)

theorem schemes_curves_prop_of_ideal_lem_208 (h_step_hyp_23036 : SchemesCurvesNs356.{u}) (S : SchemesCurvesNs932.{u})
    (_hV : S.CoreArithmeticModelNs) (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (hVc : (SchemesCurvesNs504.idealDef_54 S s hft extra keep).CoreArithmeticModelNs)
    (u : SchemesCurvesNs182.IdealStruct82 S s hft extra keep) (i : ℕ) (hi : i ≤ u.length) :
    AlgebraicGeometry.IsLocallyNoetherian ((SchemesCurvesNs430.schemesCurvesDef_538 u.toSchemesCurvesNs174).obj i) := by
  have hi' : i ≤ u.toSchemesCurvesNs174.length := hi
  have hN : AlgebraicGeometry.IsNoetherian (u.toSchemesCurvesNs174.IsAbsEqPred4 i) :=
    SchemesCurvesNs590.schemes_curves_prop_lem_112 ideal_scheme_eq_lem_54 hVc u i hi'
  exact inferInstanceAs (AlgebraicGeometry.IsLocallyNoetherian (u.toSchemesCurvesNs174.IsAbsEqPred4 i))

abbrev idealDef_96 (S : SchemesCurvesNs932.{u})
    (s : SchemesCurvesDataNs S.schemesCurvesDef_52 S.ideal S.mult S.boundary)
    (hft : AlgebraicGeometry.LocallyOfFiniteType (s.proj s.length ≫ S.schemesCurvesDef_52))
    (extra : List (s.obj s.length).IdealSheafData) (keep : ℕ)
    (u : SchemesCurvesNs182.IdealStruct82 S s hft extra keep)
    (artin_galois_eq_lem_782 : (SchemesCurvesNs430.schemesCurvesDef_538 u.toSchemesCurvesNs174).SchemesCurvesNs808 (s.proj s.length ≫ S.schemesCurvesDef_52)
      (s.ideal s.length) S.mult (s.boundary s.length)) :
    SchemesCurvesDataNs (s.proj s.length ≫ S.schemesCurvesDef_52) (s.ideal s.length) S.mult
      (s.boundary s.length) :=
  (SchemesCurvesNs430.schemesCurvesDef_538 u.toSchemesCurvesNs174).idealSchemeDef_92 (s.proj s.length ≫ S.schemesCurvesDef_52)
    (s.ideal s.length) S.mult (s.boundary s.length) artin_galois_eq_lem_782

theorem schemes_curves_prop_lem_782 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop) (T : SchemesCurvesNs932.{u})
    (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).CoreArithmeticModelNs :=
  h_eq_hyp_2502.val_fld_5128 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544
    (SchemesCurvesNs504.schemes_curves_prop_lem_1284 T h.valid
      (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544))

theorem schemes_curves_le_lem_210 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop) (T : SchemesCurvesNs932.{u})
    (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    ∀ x : ↥(SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme,
      idealIdealDef_62 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).ideal x ≤
        ((SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult : ℕ∞) := by
  have := h.valid.val_fld_6262
  have := h.valid.smooth
  have : CharZero T.base := h.valid.charZero
  have hμ : 1 ≤ T.mult := h.valid.one_le_mult
  have hmax : IdealStruct26 T.ideal T.mult :=
    ⟨(schemes_curves_le_of_ideal_lem_22 T.ideal T.mult).2 h.schemes_curves_prop_of_ideal_scheme_lem_544, h.val_fld_3588⟩
  have H := h_eq_hyp_2502.val_fld_6468.schemes_curves_eq_lem_1250 T.base T.scheme T.schemesCurvesDef_52 T.ideal
    T.mult hμ hmax (IsSchemesCurvesLePred40 T.mult) (abs_le_lem_1602 T.mult)
  intro x
  exact (schemes_curves_eq_of_ideal_scheme_lem_772 T.base T.schemesCurvesDef_52 (SchemesCurvesNs504.schemesCurvesDef_756 T h.valid)
    (SchemesCurvesNs504.IsIdealIdealLePred T h.valid) x).trans_le (H.2 _)

theorem schemes_curves_prop_lem_1280 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop)
    (T : SchemesCurvesNs932.{u}) (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    @SchemesCurvesNs646 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).base _
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).scheme
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      (schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h).val_fld_6262
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).ideal
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).mult
      (SchemesCurvesNs504.idealDef_108 T h.valid) := by
  have hft : AlgebraicGeometry.LocallyOfFiniteType
      (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52 :=
    (schemes_curves_prop_lem_782 h_eq_hyp_2502 P T h).val_fld_6262
  have key := h_eq_hyp_2502.val_fld_3488 T h.valid
    (SchemesCurvesNs504.schemes_curves_prop_lem_1284 T h.valid
      (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544))
  rw [SchemesCurvesNs504.schemes_curves_eq_lem_1834]
  exact key

theorem schemes_curves_prop_lem_562 (h_eq_hyp_2502 : SchemesCurvesNs356.{u}) (P : ℕ → Prop) (T : SchemesCurvesNs932.{u})
    (h : SchemesCurvesNs308.MatrixLinearNs104 P T) :
    SchemesCurvesNs108 (SchemesCurvesNs504.schemesCurvesDef_618 T h.valid).schemesCurvesDef_52
      [SchemesCurvesNs504.idealDef_108 T h.valid] :=
  h_eq_hyp_2502.val_fld_4582 T h.valid
    (SchemesCurvesNs504.schemes_curves_prop_lem_1284 T h.valid
      (h_eq_hyp_2502.val_fld_6400 T h.valid h.schemes_curves_prop_of_ideal_scheme_lem_544))

end SchemesCurvesNs246

end SchemesCurvesNs936

end
