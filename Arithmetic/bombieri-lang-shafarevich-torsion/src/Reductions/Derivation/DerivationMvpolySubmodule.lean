import Mathlib
import Reductions.Derivation.DerivationKaehlerMvpoly2
import Reductions.Derivation.DerivationKaehlerSubmoduleMem3

namespace AuxNs6572
namespace AuxNs1605

private def derivationAlgHomDef_33 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k T T) :
    Derivation k S T :=
  Derivation.mk' (D.toLinearMap.comp (IsScalarTower.toAlgHom k S T).toLinearMap) (by
    intro a b
    show D (algebraMap S T (a * b)) = a • D (algebraMap S T b) + b • D (algebraMap S T a)
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])

private theorem alg_hom_eq_of_derivation_lem_27 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k T T) (s : S) :
    derivationAlgHomDef_33 k S T D s = D (algebraMap S T s) := rfl

private def derivationAlgHomDef_17 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k S S) :
    Derivation k S T :=
  Derivation.mk' ((IsScalarTower.toAlgHom k S T).toLinearMap.comp D.toLinearMap) (by
    intro a b
    show algebraMap S T (D (a * b)) = a • algebraMap S T (D b) + b • algebraMap S T (D a)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def])

private theorem alg_hom_eq_of_derivation_lem_36 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k S S) (s : S) :
    derivationAlgHomDef_17 k S T D s = algebraMap S T (D s) := rfl

theorem eq_of_derivation_mvpoly_lem_13 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (M : Type*) [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]
    (D₁ D₂ : Derivation k S M)
    (h : ∀ i : ι, D₁ (aux_sym_271 k ι S i) = D₂ (aux_sym_271 k ι S i)) : D₁ = D₂ := by
  have key : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (kaehlerDef k ι S).ext ?_
    intro i
    rw [kaehler_eq_lem_10, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  refine Derivation.ext fun x => ?_
  rw [← Derivation.liftKaehlerDifferential_comp_D D₁ x,
    ← Derivation.liftKaehlerDifferential_comp_D D₂ x, key]

theorem alg_hom_eq_lem_330 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) T] [Algebra S T]
    [IsScalarTower (MvPolynomial ι k) S T] (i : ι) :
    algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k ι T i := by
  rw [aux_lem_19845, aux_lem_19845, ← IsScalarTower.algebraMap_apply]

theorem alg_hom_eq_of_mvpoly_lem_22 (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (i : ι) (s : S) :
    derivationDef_29 k ι T i (algebraMap S T s) = algebraMap S T (derivationDef_29 k ι S i s) := by
  have key : derivationAlgHomDef_33 k S T (derivationDef_29 k ι T i) = derivationAlgHomDef_17 k S T (derivationDef_29 k ι S i) := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S T _ _ ?_
    intro j
    rw [alg_hom_eq_of_derivation_lem_27, alg_hom_eq_of_derivation_lem_36, alg_hom_eq_lem_330 k ι S T j]
    by_cases hij : i = j
    · subst hij
      rw [aux_eq_lem_8308, aux_eq_lem_8308, map_one]
    · rw [aux_eq_zero_lem_1106 k ι T i j hij, aux_eq_zero_lem_1106 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [alg_hom_eq_of_derivation_lem_27, alg_hom_eq_of_derivation_lem_36] at h2
  exact h2

theorem ideal_eq_lem_30 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealDef_67 k J) = idealDef_67 k (Ideal.map (algebraMap S T) J) := by
  have aux_sym_6793 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ idealDef_67 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have aux_sym_2720 : D ∈ Submodule.span S (Set.range (derivationDef_29 k ι S)) := by
      rw [derivation_submodule_eq_lem_2]
      exact Submodule.mem_top
    induction aux_sym_2720 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← alg_hom_eq_of_mvpoly_lem_22 k ι S T i y]
        exact mem_of_derivation_ideal_lem_9 k _ _ (Ideal.mem_map_of_mem _ hy)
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
  have aux_sym_4295 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (idealDef_67 k J) := by
    intro D' y hy
    have aux_sym_2720 : D' ∈ Submodule.span T (Set.range (derivationDef_29 k ι T)) := by
      rw [derivation_submodule_eq_lem_2]
      exact Submodule.mem_top
    induction aux_sym_2720 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [alg_hom_eq_of_mvpoly_lem_22 k ι S T i y]
        exact Ideal.mem_map_of_mem _
          (mem_of_derivation_ideal_lem_9 k J (derivationDef_29 k ι S i) hy)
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
  · rw [Ideal.map_le_iff_le_comap, derivation_iff_of_ideal_lem]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (le_of_ideal_lem_43 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (aux_sym_6793 D y hy)
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨Ideal.map_mono (le_of_ideal_lem_43 k J), ?_⟩
    intro D' z hz
    have h_step_26873 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_step_26873] at hz
    refine mem_of_derivation_ideal_lem_21 D' ?_ ?_ hz
    · rw [← h_step_26873]
      exact Ideal.map_mono (le_of_ideal_lem_43 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact aux_sym_4295 D' y hy

theorem ideal_lem_20 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealDef_43 k r J)
      = idealDef_43 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [eq_of_ideal_lem_76, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29, ← ih]
      exact ideal_eq_lem_30 k ι S T _

theorem alg_hom_eq_zero_of_mvpoly_lem (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_40667 : ∀ i : ι, algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k (ι ⊕ κ) T (Sum.inl i))
    (j : κ) (s : S) :
    derivationDef_29 k (ι ⊕ κ) T (Sum.inr j) (algebraMap S T s) = 0 := by
  have key : derivationAlgHomDef_33 k S T (derivationDef_29 k (ι ⊕ κ) T (Sum.inr j)) = 0 := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S T _ _ ?_
    intro i
    rw [alg_hom_eq_of_derivation_lem_27, h_step_40667 i,
      aux_eq_zero_lem_1106 k (ι ⊕ κ) T (Sum.inr j) (Sum.inl i) (by simp)]
    have h0 : ((0 : Derivation k S T)) (aux_sym_271 k ι S i) = 0 := rfl
    rw [h0]
  have h2 := DFunLike.congr_fun key s
  rw [alg_hom_eq_of_derivation_lem_27] at h2
  have h0 : ((0 : Derivation k S T)) s = 0 := rfl
  rw [h0] at h2
  exact h2

theorem alg_hom_eq_of_mvpoly_lem_11 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_40667 : ∀ i : ι, algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k (ι ⊕ κ) T (Sum.inl i))
    (i : ι) (s : S) :
    derivationDef_29 k (ι ⊕ κ) T (Sum.inl i) (algebraMap S T s)
      = algebraMap S T (derivationDef_29 k ι S i s) := by
  have key : derivationAlgHomDef_33 k S T (derivationDef_29 k (ι ⊕ κ) T (Sum.inl i))
      = derivationAlgHomDef_17 k S T (derivationDef_29 k ι S i) := by
    refine eq_of_derivation_mvpoly_lem_13 k ι S T _ _ ?_
    intro j
    rw [alg_hom_eq_of_derivation_lem_27, alg_hom_eq_of_derivation_lem_36, h_step_40667 j]
    by_cases hij : i = j
    · subst hij
      rw [aux_eq_lem_8308, aux_eq_lem_8308, map_one]
    · rw [aux_eq_zero_lem_1106 k (ι ⊕ κ) T (Sum.inl i) (Sum.inl j) (by simpa using hij),
        aux_eq_zero_lem_1106 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [alg_hom_eq_of_derivation_lem_27, alg_hom_eq_of_derivation_lem_36] at h2
  exact h2

theorem ideal_alg_hom_eq_of_mvpoly_lem_7 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_40667 : ∀ i : ι, algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k (ι ⊕ κ) T (Sum.inl i))
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealDef_67 k J) = idealDef_67 k (Ideal.map (algebraMap S T) J) := by
  have aux_sym_6793 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ idealDef_67 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have aux_sym_2720 : D ∈ Submodule.span S (Set.range (derivationDef_29 k ι S)) := by
      rw [derivation_submodule_eq_lem_2]
      exact Submodule.mem_top
    induction aux_sym_2720 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← alg_hom_eq_of_mvpoly_lem_11 k ι κ S T h_step_40667 i y]
        exact mem_of_derivation_ideal_lem_9 k _ _ (Ideal.mem_map_of_mem _ hy)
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
  have aux_sym_4295 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (idealDef_67 k J) := by
    intro D' y hy
    have aux_sym_2720 : D' ∈ Submodule.span T (Set.range (derivationDef_29 k (ι ⊕ κ) T)) := by
      rw [derivation_submodule_eq_lem_2]
      exact Submodule.mem_top
    induction aux_sym_2720 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨x, rfl⟩ := hD
        cases x with
        | inl i =>
            rw [alg_hom_eq_of_mvpoly_lem_11 k ι κ S T h_step_40667 i y]
            exact Ideal.mem_map_of_mem _
              (mem_of_derivation_ideal_lem_9 k J (derivationDef_29 k ι S i) hy)
        | inr j =>
            rw [alg_hom_eq_zero_of_mvpoly_lem k ι κ S T h_step_40667 j y]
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
  · rw [Ideal.map_le_iff_le_comap, derivation_iff_of_ideal_lem]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (le_of_ideal_lem_43 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (aux_sym_6793 D y hy)
  · rw [derivation_iff_of_ideal_lem]
    refine ⟨Ideal.map_mono (le_of_ideal_lem_43 k J), ?_⟩
    intro D' z hz
    have h_step_26873 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [h_step_26873] at hz
    refine mem_of_derivation_ideal_lem_21 D' ?_ ?_ hz
    · rw [← h_step_26873]
      exact Ideal.map_mono (le_of_ideal_lem_43 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact aux_sym_4295 D' y hy

theorem ideal_alg_hom_eq_of_mvpoly_lem (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_step_40667 : ∀ i : ι, algebraMap S T (aux_sym_271 k ι S i) = aux_sym_271 k (ι ⊕ κ) T (Sum.inl i))
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (idealDef_43 k r J)
      = idealDef_43 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [eq_of_ideal_lem_76, eq_of_ideal_lem_76]
  | succ r ih =>
      rw [eq_of_ideal_lem_29, eq_of_ideal_lem_29, ← ih]
      exact ideal_alg_hom_eq_of_mvpoly_lem_7 k ι κ S T h_step_40667 _

end AuxNs1605
end AuxNs6572
