import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936SchemesCurvesMemPart10

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

private def schemesCurvesDef_836 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k T T) :
    Derivation k S T :=
  Derivation.mk' (D.toLinearMap.comp (IsScalarTower.toAlgHom k S T).toLinearMap) (by
    intro a b
    show D (algebraMap S T (a * b)) = a • D (algebraMap S T b) + b • D (algebraMap S T a)
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])

private theorem schemes_curves_eq_lem_2672 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k T T) (s : S) :
    schemesCurvesDef_836 k S T D s = D (algebraMap S T s) := rfl

private def schemesCurvesDef_510 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k S S) :
    Derivation k S T :=
  Derivation.mk' ((IsScalarTower.toAlgHom k S T).toLinearMap.comp D.toLinearMap) (by
    intro a b
    show algebraMap S T (D (a * b)) = a • algebraMap S T (D b) + b • algebraMap S T (D a)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def])

private theorem schemes_curves_eq_lem_3600 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k S S) (s : S) :
    schemesCurvesDef_510 k S T D s = algebraMap S T (D s) := rfl

theorem schemes_curves_eq_of_mvpoly_poly_lem_126 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (M : Type*) [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]
    (D₁ D₂ : Derivation k S M)
    (h : ∀ i : ι, D₁ (artinGaloisDef_50 k ι S i) = D₂ (artinGaloisDef_50 k ι S i)) : D₁ = D₂ := by
  have key : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (schemesCurvesDef_34 k ι S).ext ?_
    intro i
    rw [schemes_curves_eq_lem_2342, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  refine Derivation.ext fun x => ?_
  rw [← Derivation.liftKaehlerDifferential_comp_D D₁ x,
    ← Derivation.liftKaehlerDifferential_comp_D D₂ x, key]

theorem mvpoly_poly_eq_lem_2168 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) T] [Algebra S T]
    [IsScalarTower (MvPolynomial ι k) S T] (i : ι) :
    algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι T i := by
  rw [schemes_curves_eq_lem_2450, schemes_curves_eq_lem_2450, ← IsScalarTower.algebraMap_apply]

theorem schemes_curves_prop_of_mvpoly_poly_lem_130 (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (i : ι) (s : S) :
    schemesCurvesDef_188 k ι T i (algebraMap S T s) = algebraMap S T (schemesCurvesDef_188 k ι S i s) := by
  have key : schemesCurvesDef_836 k S T (schemesCurvesDef_188 k ι T i) = schemesCurvesDef_510 k S T (schemesCurvesDef_188 k ι S i) := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S T _ _ ?_
    intro j
    rw [schemes_curves_eq_lem_2672, schemes_curves_eq_lem_3600, mvpoly_poly_eq_lem_2168 k ι S T j]
    by_cases hij : i = j
    · subst hij
      rw [schemes_curves_eq_lem_2056, schemes_curves_eq_lem_2056, map_one]
    · rw [schemes_curves_eq_zero_lem_90 k ι T i j hij, schemes_curves_eq_zero_lem_90 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [schemes_curves_eq_lem_2672, schemes_curves_eq_lem_3600] at h2
  exact h2

theorem schemes_curves_prop_of_mvpoly_poly_lem_40 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealIdealDef_28 k J) = idealIdealDef_28 k (Ideal.map (algebraMap S T) J) := by
  have artin_galois_eq_lem_6348 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ idealIdealDef_28 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have mvpoly_poly_submodule_exists_lem_6 : D ∈ Submodule.span S (Set.range (schemesCurvesDef_188 k ι S)) := by
      rw [submodule_eq_lem_246]
      exact Submodule.mem_top
    induction mvpoly_poly_submodule_exists_lem_6 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← schemes_curves_prop_of_mvpoly_poly_lem_130 k ι S T i y]
        exact schemes_curves_mem_of_ideal_lem_52 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (idealIdealDef_28 k J) := by
    intro D' y hy
    have mvpoly_poly_submodule_exists_lem_6 : D' ∈ Submodule.span T (Set.range (schemesCurvesDef_188 k ι T)) := by
      rw [submodule_eq_lem_246]
      exact Submodule.mem_top
    induction mvpoly_poly_submodule_exists_lem_6 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [schemes_curves_prop_of_mvpoly_poly_lem_130 k ι S T i y]
        exact Ideal.mem_map_of_mem _
          (schemes_curves_mem_of_ideal_lem_52 k J (schemesCurvesDef_188 k ι S i) hy)
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, schemes_curves_mem_of_ideal_lem_114]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (schemes_curves_le_of_ideal_lem_54 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (artin_galois_eq_lem_6348 D y hy)
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J), ?_⟩
    intro D' z hz
    have h_mem_hyp_2074 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_mem_hyp_2074] at hz
    refine schemes_curves_mem_of_ideal_lem_112 D' ?_ ?_ hz
    · rw [← h_mem_hyp_2074]
      exact Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact core_arithmetic_eq_of_matrix_lem_356 D' y hy

theorem schemes_curves_prop_of_mvpoly_poly_lem_66 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealAbsDef_12 k r J)
      = idealAbsDef_12 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [schemes_curves_eq_of_ideal_lem_372, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148, ← ih]
      exact schemes_curves_prop_of_mvpoly_poly_lem_40 k ι S T _

theorem schemes_curves_prop_of_mvpoly_poly_lem_22 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_hyp_46074 : ∀ i : ι, algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k (ι ⊕ κ) T (Sum.inl i))
    (j : κ) (s : S) :
    schemesCurvesDef_188 k (ι ⊕ κ) T (Sum.inr j) (algebraMap S T s) = 0 := by
  have key : schemesCurvesDef_836 k S T (schemesCurvesDef_188 k (ι ⊕ κ) T (Sum.inr j)) = 0 := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S T _ _ ?_
    intro i
    rw [schemes_curves_eq_lem_2672, h_step_hyp_46074 i,
      schemes_curves_eq_zero_lem_90 k (ι ⊕ κ) T (Sum.inr j) (Sum.inl i) (by simp)]
    have h0 : ((0 : Derivation k S T)) (artinGaloisDef_50 k ι S i) = 0 := rfl
    rw [h0]
  have h2 := DFunLike.congr_fun key s
  rw [schemes_curves_eq_lem_2672] at h2
  have h0 : ((0 : Derivation k S T)) s = 0 := rfl
  rw [h0] at h2
  exact h2

theorem schemes_curves_prop_of_mvpoly_poly_lem_64 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_hyp_46074 : ∀ i : ι, algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k (ι ⊕ κ) T (Sum.inl i))
    (i : ι) (s : S) :
    schemesCurvesDef_188 k (ι ⊕ κ) T (Sum.inl i) (algebraMap S T s)
      = algebraMap S T (schemesCurvesDef_188 k ι S i s) := by
  have key : schemesCurvesDef_836 k S T (schemesCurvesDef_188 k (ι ⊕ κ) T (Sum.inl i))
      = schemesCurvesDef_510 k S T (schemesCurvesDef_188 k ι S i) := by
    refine schemes_curves_eq_of_mvpoly_poly_lem_126 k ι S T _ _ ?_
    intro j
    rw [schemes_curves_eq_lem_2672, schemes_curves_eq_lem_3600, h_step_hyp_46074 j]
    by_cases hij : i = j
    · subst hij
      rw [schemes_curves_eq_lem_2056, schemes_curves_eq_lem_2056, map_one]
    · rw [schemes_curves_eq_zero_lem_90 k (ι ⊕ κ) T (Sum.inl i) (Sum.inl j) (by simpa using hij),
        schemes_curves_eq_zero_lem_90 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [schemes_curves_eq_lem_2672, schemes_curves_eq_lem_3600] at h2
  exact h2

theorem schemes_curves_prop_of_mvpoly_poly_lem_124 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_hyp_46074 : ∀ i : ι, algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k (ι ⊕ κ) T (Sum.inl i))
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealIdealDef_28 k J) = idealIdealDef_28 k (Ideal.map (algebraMap S T) J) := by
  have artin_galois_eq_lem_6348 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ idealIdealDef_28 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have mvpoly_poly_submodule_exists_lem_6 : D ∈ Submodule.span S (Set.range (schemesCurvesDef_188 k ι S)) := by
      rw [submodule_eq_lem_246]
      exact Submodule.mem_top
    induction mvpoly_poly_submodule_exists_lem_6 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← schemes_curves_prop_of_mvpoly_poly_lem_64 k ι κ S T h_step_hyp_46074 i y]
        exact schemes_curves_mem_of_ideal_lem_52 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (idealIdealDef_28 k J) := by
    intro D' y hy
    have mvpoly_poly_submodule_exists_lem_6 : D' ∈ Submodule.span T (Set.range (schemesCurvesDef_188 k (ι ⊕ κ) T)) := by
      rw [submodule_eq_lem_246]
      exact Submodule.mem_top
    induction mvpoly_poly_submodule_exists_lem_6 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨x, rfl⟩ := hD
        cases x with
        | inl i =>
            rw [schemes_curves_prop_of_mvpoly_poly_lem_64 k ι κ S T h_step_hyp_46074 i y]
            exact Ideal.mem_map_of_mem _
              (schemes_curves_mem_of_ideal_lem_52 k J (schemesCurvesDef_188 k ι S i) hy)
        | inr j =>
            rw [schemes_curves_prop_of_mvpoly_poly_lem_22 k ι κ S T h_step_hyp_46074 j y]
            exact Submodule.zero_mem _
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, schemes_curves_mem_of_ideal_lem_114]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (schemes_curves_le_of_ideal_lem_54 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (artin_galois_eq_lem_6348 D y hy)
  · rw [schemes_curves_mem_of_ideal_lem_114]
    refine ⟨Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J), ?_⟩
    intro D' z hz
    have h_mem_hyp_2074 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_mem_hyp_2074] at hz
    refine schemes_curves_mem_of_ideal_lem_112 D' ?_ ?_ hz
    · rw [← h_mem_hyp_2074]
      exact Ideal.map_mono (schemes_curves_le_of_ideal_lem_54 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact core_arithmetic_eq_of_matrix_lem_356 D' y hy

theorem schemes_curves_prop_of_mvpoly_poly_lem_4 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_hyp_46074 : ∀ i : ι, algebraMap S T (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k (ι ⊕ κ) T (Sum.inl i))
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealAbsDef_12 k r J)
      = idealAbsDef_12 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [schemes_curves_eq_of_ideal_lem_372, schemes_curves_eq_of_ideal_lem_372]
  | succ r ih =>
      rw [schemes_curves_eq_of_ideal_lem_148, schemes_curves_eq_of_ideal_lem_148, ← ih]
      exact schemes_curves_prop_of_mvpoly_poly_lem_124 k ι κ S T h_step_hyp_46074 _

end SchemesCurvesNs228
end SchemesCurvesNs936
