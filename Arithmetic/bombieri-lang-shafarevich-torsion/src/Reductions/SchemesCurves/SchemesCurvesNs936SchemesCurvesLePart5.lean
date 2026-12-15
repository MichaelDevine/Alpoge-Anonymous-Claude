import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart8
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesLePart6
import Reductions.SchemesCurves.SchemesCurvesNs936IdealPrimeAbs
import Reductions.SchemesCurves.SchemesCurvesNs936Scheme52
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesEqPart32
import Reductions.SchemesCurves.IdealSheafDataSchemesCurvesEq
import Reductions.SchemesCurves.SchemesCurvesNs936IdealIdealIff

universe u

open AlgebraicGeometry CategoryTheory

namespace SchemesCurvesNs936

private theorem schemes_curves_le_of_ideal_scheme_lem_24 {X : Scheme.{u}} {A B C D : X.IdealSheafData}
    (h1 : A ≤ B) (h2 : C ≤ D) : A * C ≤ B * D := by
  have h : ∀ U : X.affineOpens, (A * C).ideal U ≤ (B * D).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mono (h1 U) (h2 U)
  exact h

private theorem schemes_curves_le_of_ideal_scheme_lem_126 {X : Scheme.{u}} (I : X.IdealSheafData) {a b : ℕ}
    (h : b ≤ a) : I ^ a ≤ I ^ b := by
  have hU : ∀ U : X.affineOpens, (I ^ a).ideal U ≤ (I ^ b).ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow, Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_pow_right h
  exact hU

private theorem schemes_curves_le_of_ideal_scheme_lem_46 {X : Scheme.{u}} (f g : ℕ → X.IdealSheafData) :
    ∀ L : List ℕ, (∀ j ∈ L, f j ≤ g j) → (L.map f).prod ≤ (L.map g).prod := by
  intro L
  induction L with
  | nil =>
      intro _
      exact le_rfl
  | cons a L ih =>
      intro h
      simp only [List.map_cons, List.prod_cons]
      exact schemes_curves_le_of_ideal_scheme_lem_24 (h a (by simp)) (ih fun j hj => h j (by simp [hj]))

private theorem schemes_curves_eq_of_ideal_scheme_lem_146 {X : Scheme.{u}} (f : ℕ → X.IdealSheafData) :
    ((List.range 1).map f).prod = f 0 := by
  have h : List.range 1 = [0] := rfl
  rw [h, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]

private def IsSchemesCurvesLtPred10 (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) : ℕ :=
  if h : j < m then (t ⟨j, h⟩ : ℕ) else 0

private theorem schemes_curves_eq_lem_2006 (m s : ℕ) (t : Fin m → Fin (s + 1)) (j : ℕ) (hj : j < m) :
    IsSchemesCurvesLtPred10 m s t j = (t ⟨j, hj⟩ : ℕ) :=
  dif_pos hj

private theorem sum_le_lem_526 (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    s ≤ ∑ j ∈ Finset.range m, (m - j) * min (c j) s := by
  by_cases h : ∀ j ∈ Finset.range m, c j ≤ s
  · refine le_trans hc (le_of_eq (Finset.sum_congr rfl ?_))
    intro j hj
    rw [min_eq_left (h j hj)]
  · push Not at h
    obtain ⟨j, hj, hjs⟩ := h
    have hjm : j < m := Finset.mem_range.mp hj
    have h1 : 1 ≤ m - j := by omega
    have h_abs_hyp_36 : s ≤ (m - j) * min (c j) s := by
      have artin_galois_exists_of_submodule_matrix_lem : min (c j) s = s := min_eq_right (le_of_lt hjs)
      rw [artin_galois_exists_of_submodule_matrix_lem]
      calc s = 1 * s := (one_mul s).symm
        _ ≤ (m - j) * s := Nat.mul_le_mul h1 (le_refl s)
    refine le_trans h_abs_hyp_36 (Finset.single_le_sum
      (f := fun j : ℕ => (m - j) * min (c j) s) ?_ hj)
    intro i _
    exact Nat.zero_le _

theorem schemes_curves_le_of_ideal_sum_lem_2 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) (c : ℕ → ℕ)
    (hc : s ≤ ∑ j ∈ Finset.range m, (m - j) * c j) :
    ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ c j)).prod ≤
      idealIdealSchemeDef_10 k p I m s := by
  rw [sum_le_of_ideal_scheme_lem]
  exact le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
    ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod) ⟨c, hc⟩

private theorem sum_le_of_ideal_scheme_lem_2 (k : Type u) [Field k] [IsNoetherianRing k]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p]
    (I : X.IdealSheafData) (m s : ℕ) :
    idealIdealSchemeDef_10 k p I m s =
      ⨆ t : {t : Fin m → Fin (s + 1) //
          s ≤ ∑ j ∈ Finset.range m, (m - j) * IsSchemesCurvesLtPred10 m s t j},
        ((List.range m).map
          (fun j => idealAbsDef_28 k p j I ^ IsSchemesCurvesLtPred10 m s t.1 j)).prod := by
  rw [sum_le_of_ideal_scheme_lem]
  refine le_antisymm (iSup_le ?_) (iSup_le ?_)
  · rintro ⟨c, hc⟩
    have hex : ∀ j : ℕ, j < m →
        IsSchemesCurvesLtPred10 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j
          = min (c j) s := fun j hj => schemes_curves_eq_lem_2006 m s _ j hj
    have h_sum_le_hyp_78 : s ≤ ∑ j ∈ Finset.range m, (m - j) *
        IsSchemesCurvesLtPred10 m s (fun i : Fin m =>
          (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j := by
      refine le_trans (sum_le_lem_526 m s c hc) (le_of_eq (Finset.sum_congr rfl ?_))
      intro j hj
      rw [hex j (Finset.mem_range.mp hj)]
    have mvpoly_poly_tot_deg_le_lem_206 : ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ c j)).prod ≤
        ((List.range m).map (fun j => idealAbsDef_28 k p j I ^
          IsSchemesCurvesLtPred10 m s (fun i : Fin m =>
            (⟨min (c i.1) s, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (s + 1))) j)).prod := by
      refine schemes_curves_le_of_ideal_scheme_lem_46 _ _ (List.range m) fun j hj => ?_
      rw [hex j (List.mem_range.mp hj)]
      exact schemes_curves_le_of_ideal_scheme_lem_126 _ (min_le_left _ _)
    exact le_iSup_of_le ⟨_, h_sum_le_hyp_78⟩ mvpoly_poly_tot_deg_le_lem_206
  · rintro ⟨t, ht⟩
    exact le_iSup_of_le ⟨IsSchemesCurvesLtPred10 m s t, ht⟩ le_rfl

theorem schemes_curves_le_of_ideal_scheme_lem_78 {X : Scheme.{u}} (I : X.IdealSheafData) {c : ℕ}
    (hc : 1 ≤ c) : I ^ c ≤ I := by
  have h : ∀ U : X.affineOpens, (I ^ c).ideal U ≤ I.ideal U := by
    intro U
    rw [Scheme.IdealSheafData.ideal_pow]
    exact Ideal.pow_le_self (by omega)
  exact h

theorem schemes_curves_eq_of_ideal_scheme_lem_156 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    idealIdealSchemeDef_10 k p I 1 1 = I := by
  rw [sum_le_of_ideal_scheme_lem]
  refine le_antisymm (iSup_le ?_) ?_
  · rintro ⟨c, hc⟩
    have hc1 : 1 ≤ c 0 := by simpa using hc
    have key : ((List.range 1).map (fun j => idealAbsDef_28 k p j I ^ c j)).prod ≤ I := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_146]
      exact schemes_curves_le_of_ideal_scheme_lem_78 I hc1
    exact key
  · have key : I ≤ ((List.range 1).map
        (fun j => idealAbsDef_28 k p j I ^ ((fun _ : ℕ => 1) j))).prod := by
      rw [schemes_curves_eq_of_ideal_scheme_lem_146]
      exact le_of_eq (pow_one I).symm
    exact le_trans key (le_iSup
      (fun c : {c : ℕ → ℕ // 1 ≤ ∑ j ∈ Finset.range 1, (1 - j) * c j} =>
        ((List.range 1).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod)
      ⟨fun _ => 1, by simp⟩)

theorem schemes_curves_eq_of_ideal_scheme_lem_630 (k : Type u) [Field k] [IsNoetherianRing k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] (I : X.IdealSheafData) :
    idealIdealSchemeDef_16 k p I 1 = I := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_424, ideal_scheme_eq_lem_50, schemes_curves_eq_of_ideal_scheme_lem_156]

theorem schemes_curves_eq_of_ideal_scheme_lem_678 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (s : ℕ) (h : IsIdealAbsIdealIffPred2 I m = (∅ : Set X)) :
    idealIdealSchemeDef_10 k p I m s = ⊤ := by
  classical
  have hm1 : m - 1 + 1 = m := by omega
  have htop : idealAbsDef_28 k p (m - 1) I = ⊤ :=
    schemes_curves_eq_of_ideal_scheme_lem_500 k p I (m - 1) (by rw [hm1]; exact h)
  have hmem : m - 1 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have matrix_linear_eq_zero_lem_508 : m - (m - 1) = 1 := by omega
  have heq : ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0)
      = (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) :=
    Finset.sum_eq_single (m - 1) (fun b _ hb => by rw [if_neg hb, mul_zero])
      (fun hb => absurd hmem hb)
  have h3 : (m - (m - 1)) * (if m - 1 = m - 1 then s else 0) = s := by simp [matrix_linear_eq_zero_lem_508]
  have hsum : s ≤ ∑ j ∈ Finset.range m, (m - j) * (if j = m - 1 then s else 0) :=
    (heq.trans h3).ge
  have mvpoly_poly_tot_deg_le_lem_206 : ((List.range m).map (fun j => idealAbsDef_28 k p j I ^
      (if j = m - 1 then s else 0))).prod = ⊤ := by
    have h1 : ((List.range m).map (fun j => idealAbsDef_28 k p j I ^
        (if j = m - 1 then s else 0))).prod = 1 := by
      refine List.prod_eq_one ?_
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, -, rfl⟩ := hx
      by_cases hj : j = m - 1
      · subst hj
        rw [htop, ← Scheme.IdealSheafData.one_eq_top, one_pow]
      · rw [if_neg hj, pow_zero]
    rw [h1, Scheme.IdealSheafData.one_eq_top]
  rw [sum_le_of_ideal_scheme_lem]
  exact top_le_iff.mp (le_trans (le_of_eq mvpoly_poly_tot_deg_le_lem_206.symm)
    (le_iSup (fun c : {c : ℕ → ℕ // s ≤ ∑ j ∈ Finset.range m, (m - j) * c j} =>
      ((List.range m).map (fun j => idealAbsDef_28 k p j I ^ (c.1 j))).prod)
      ⟨fun j => if j = m - 1 then s else 0, hsum⟩))

theorem schemes_curves_eq_of_ideal_scheme_lem_432 (k : Type u) [Field k] [CharZero k]
    [IsNoetherianRing k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p] (I : X.IdealSheafData) {m : ℕ}
    (hm : 1 ≤ m) (h : IsIdealAbsIdealIffPred2 I m = (∅ : Set X)) :
    idealIdealSchemeDef_16 k p I m = ⊤ := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_424]
  exact schemes_curves_eq_of_ideal_scheme_lem_678 k p I hm (IsSchemesCurvesLePred40 m) h

theorem schemes_curves_eq_of_ideal_scheme_lem_634 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m s : ℕ) :
    idealIdealSchemeDef_10 k (h ≫ p) (I.comap h) m s = (idealIdealSchemeDef_10 k p I m s).comap h := by
  rw [sum_le_of_ideal_scheme_lem_2 k (h ≫ p) (I.comap h) m s, sum_le_of_ideal_scheme_lem_2 k p I m s,
    Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_128]
  refine iSup_congr fun t => ?_
  have h_eq_hyp_9734 : (fun j : ℕ =>
        idealAbsDef_28 k (h ≫ p) j (I.comap h) ^ IsSchemesCurvesLtPred10 m s t.1 j)
      = (fun J : X.IdealSheafData => J.comap h) ∘
        (fun j : ℕ => idealAbsDef_28 k p j I ^ IsSchemesCurvesLtPred10 m s t.1 j) := by
    funext j
    show idealAbsDef_28 k (h ≫ p) j (I.comap h) ^ IsSchemesCurvesLtPred10 m s t.1 j
        = (idealAbsDef_28 k p j I ^ IsSchemesCurvesLtPred10 m s t.1 j).comap h
    rw [schemes_curves_eq_of_ideal_scheme_lem_64 k p h j I, Scheme.IdealSheafData.schemes_curves_eq_of_ideal_lem_36]
  rw [Scheme.IdealSheafData.schemes_curves_eq_of_ideal_scheme_lem_728, List.map_map]
  exact congrArg List.prod
    (congrArg (fun F : ℕ → Y.IdealSheafData => List.map F (List.range m)) h_eq_hyp_9734)

theorem schemes_curves_eq_of_ideal_scheme_lem_940 (k : Type u) [Field k] [IsNoetherianRing k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.Smooth p] [LocallyOfFiniteType p]
    (h : Y ⟶ X) [AlgebraicGeometry.Smooth h] [LocallyOfFiniteType (h ≫ p)]
    (I : X.IdealSheafData) (m : ℕ) :
    idealIdealSchemeDef_16 k (h ≫ p) (I.comap h) m = (idealIdealSchemeDef_16 k p I m).comap h := by
  rw [schemes_curves_eq_of_ideal_scheme_lem_424, schemes_curves_eq_of_ideal_scheme_lem_424]
  exact schemes_curves_eq_of_ideal_scheme_lem_634 k p h I m (IsSchemesCurvesLePred40 m)

end SchemesCurvesNs936
