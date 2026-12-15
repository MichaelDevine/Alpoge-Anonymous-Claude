import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50Part2
import Reductions.SchemesCurves.SchemesCurvesNs936CoordArtinGalois50
import Reductions.SchemesCurves.SchemesCurvesNs936ProdMemIdeal

open scoped TensorProduct

namespace SchemesCurvesNs936
namespace SchemesCurvesNs228

section h_step_hyp_56446

private theorem submodule_ne_of_card_lem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [DecidableEq ι] (C : Set V) (matrix_det_ne_zero_of_lin_indep_lem_4 : ι → V) :
    ∀ (n : ℕ) (J : Finset ι), J.card ≤ n →
      Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑J : Set ι)) = ⊤ →
      ∃ J' : Finset ι, Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑J' : Set ι)) = ⊤ ∧
        ∀ j ∈ J', Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑(J'.erase j) : Set ι)) ≠ ⊤ := by
  intro n
  induction n with
  | zero =>
      intro J hcard matrix_eq_zero_lem_168
      refine ⟨J, matrix_eq_zero_lem_168, fun j hj => ?_⟩
      have hpos : 0 < J.card := Finset.card_pos.mpr ⟨j, hj⟩
      exact absurd hcard (by omega)
  | succ n ih =>
      intro J hcard matrix_eq_zero_lem_168
      by_cases hs : ∃ j ∈ J, Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑(J.erase j) : Set ι)) = ⊤
      · obtain ⟨j, h_mem_hyp_632, h_step_hyp_54458⟩ := hs
        refine ih (J.erase j) ?_ h_step_hyp_54458
        have hce : (J.erase j).card = J.card - 1 := Finset.card_erase_of_mem h_mem_hyp_632
        omega
      · push Not at hs
        exact ⟨J, matrix_eq_zero_lem_168, hs⟩

private theorem submodule_eq_lem_154 {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} [DecidableEq ι] {C : Set V} {matrix_det_ne_zero_of_lin_indep_lem_4 : ι → V} {J : Finset ι} {ideal_zmod_eventually_lem : ι}
    (h_step_hyp_53178 : Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑J : Set ι)) = ⊤)
    (hb : matrix_det_ne_zero_of_lin_indep_lem_4 ideal_zmod_eventually_lem ∈ Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑(J.erase ideal_zmod_eventually_lem) : Set ι))) :
    Submodule.span K (C ∪ matrix_det_ne_zero_of_lin_indep_lem_4 '' (↑(J.erase ideal_zmod_eventually_lem) : Set ι)) = ⊤ := by
  refine le_antisymm le_top ?_
  rw [← h_step_hyp_53178, Submodule.span_le]
  rintro v (core_arithmetic_eq_lem_15176 | ⟨j, hj, rfl⟩)
  · exact Submodule.subset_span (Set.mem_union_left _ core_arithmetic_eq_lem_15176)
  · by_cases h_step_hyp_38906 : j = ideal_zmod_eventually_lem
    · rw [h_step_hyp_38906]
      exact hb
    · exact Submodule.subset_span (Set.mem_union_right _
        ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨h_step_hyp_38906, Finset.mem_coe.mp hj⟩), rfl⟩)

theorem schemes_curves_mem_of_lin_indep_lem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (h : ℕ)
    (c : Fin h → V) (hc : LinearIndependent K c) :
    ∃ (J : Finset ι) (B : Module.Basis (Fin h ⊕ {j : ι // j ∈ J}) K V),
      (∀ i : Fin h, B (Sum.inl i) = c i) ∧
        ∀ j : {j : ι // j ∈ J}, B (Sum.inr j) = b (j : ι) := by
  classical
  have h_submodule_hyp_32 : Submodule.span K
      (Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι)) = ⊤ := by
    refine le_antisymm le_top ?_
    have hsub : Set.range (⇑b) ⊆ Set.range c ∪ (⇑b) '' (↑(Finset.univ : Finset ι) : Set ι) := by
      rintro _ ⟨i, rfl⟩
      exact Set.mem_union_right _ ⟨i, Finset.mem_coe.mpr (Finset.mem_univ i), rfl⟩
    calc (⊤ : Submodule K V) = Submodule.span K (Set.range (⇑b)) := b.span_eq.symm
      _ ≤ _ := Submodule.span_mono hsub
  obtain ⟨J, h_step_hyp_53178, h_step_hyp_57212⟩ :=
    submodule_ne_of_card_lem (K := K) (Set.range c) (⇑b)
      (Finset.univ : Finset ι).card Finset.univ le_rfl h_submodule_hyp_32
  have hrange : Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))
      = Set.range c ∪ (⇑b) '' (↑J : Set ι) := by
    ext v
    constructor
    · rintro ⟨x, rfl⟩
      cases x with
      | inl i => exact Set.mem_union_left _ ⟨i, rfl⟩
      | inr j => exact Set.mem_union_right _ ⟨(j : ι), Finset.mem_coe.mpr j.2, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr ⟨j, Finset.mem_coe.mp hj⟩, rfl⟩
  have hli : LinearIndependent K (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (∑ i : Fin h, g (Sum.inl i) • c i)
        + (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 := by
      rw [Fintype.sum_sum_type] at hg
      exact hg
    have hz : ∀ j : {j : ι // j ∈ J}, g (Sum.inr j) = 0 := by
      by_contra hcon
      push Not at hcon
      obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hcon
      have hsplit : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι))
          = g (Sum.inr ideal_zmod_eventually_lem) • b (ideal_zmod_eventually_lem : ι)
            + ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, g (Sum.inr j) • b (j : ι) :=
        (Finset.add_sum_erase Finset.univ
          (fun j : {j : ι // j ∈ J} => g (Sum.inr j) • b (j : ι)) (Finset.mem_univ ideal_zmod_eventually_lem)).symm
      rw [hsplit] at hg'
      have hA : (∑ i : Fin h, g (Sum.inl i) • c i)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ideal_zmod_eventually_lem : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
        exact Submodule.subset_span (Set.mem_union_left _ ⟨i, rfl⟩)
      have hB : (∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, g (Sum.inr j) • b (j : ι))
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ideal_zmod_eventually_lem : ι)) : Set ι)) := by
        refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
        have coeff_ne_zero_of_val_lem : (j : ι) ≠ (ideal_zmod_eventually_lem : ι) := by
          intro hh
          exact (Finset.ne_of_mem_erase hj) (Subtype.ext hh)
        exact Submodule.subset_span (Set.mem_union_right _
          ⟨(j : ι), Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨coeff_ne_zero_of_val_lem, j.2⟩), rfl⟩)
      have h_step_hyp_59856 : g (Sum.inr ideal_zmod_eventually_lem) • b (ideal_zmod_eventually_lem : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ideal_zmod_eventually_lem : ι)) : Set ι)) := by
        have coreArithmeticDef_2274 : g (Sum.inr ideal_zmod_eventually_lem) • b (ideal_zmod_eventually_lem : ι)
            = ((∑ i : Fin h, g (Sum.inl i) • c i)
                + (g (Sum.inr ideal_zmod_eventually_lem) • b (ideal_zmod_eventually_lem : ι)
                  + ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, g (Sum.inr j) • b (j : ι)))
              - (∑ i : Fin h, g (Sum.inl i) • c i)
              - ∑ j ∈ Finset.univ.erase ideal_zmod_eventually_lem, g (Sum.inr j) • b (j : ι) := by
          abel
        rw [coreArithmeticDef_2274, hg']
        exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.zero_mem _) hA) hB
      have h_step_hyp_58688 : b (ideal_zmod_eventually_lem : ι)
          ∈ Submodule.span K (Set.range c ∪ (⇑b) '' (↑(J.erase (ideal_zmod_eventually_lem : ι)) : Set ι)) := by
        have polynomial_rings_eq_of_mvpoly_poly_lem_560 := Submodule.smul_mem _ (g (Sum.inr ideal_zmod_eventually_lem))⁻¹ h_step_hyp_59856
        rwa [smul_smul, inv_mul_cancel₀ hj0, one_smul] at polynomial_rings_eq_of_mvpoly_poly_lem_560
      exact h_step_hyp_57212 (ideal_zmod_eventually_lem : ι) ideal_zmod_eventually_lem.2 (submodule_eq_lem_154 h_step_hyp_53178 h_step_hyp_58688)
    intro x
    cases x with
    | inl i =>
        have witt_subspace_eq_zero_lem_174 : (∑ j : {j : ι // j ∈ J}, g (Sum.inr j) • b (j : ι)) = 0 :=
          Finset.sum_eq_zero fun j _ => by rw [hz j, zero_smul]
        rw [witt_subspace_eq_zero_lem_174, add_zero] at hg'
        exact Fintype.linearIndependent_iff.mp hc (fun i => g (Sum.inl i)) hg' i
    | inr j => exact hz j
  have mvpoly_poly_submodule_exists_lem_6 : (⊤ : Submodule K V)
      ≤ Submodule.span K (Set.range (Sum.elim c (fun j : {j : ι // j ∈ J} => b (j : ι)))) := by
    rw [hrange]
    exact le_of_eq h_step_hyp_53178.symm
  refine ⟨J, Module.Basis.mk hli mvpoly_poly_submodule_exists_lem_6, fun i => ?_, fun j => ?_⟩
  · exact Module.Basis.mk_apply hli mvpoly_poly_submodule_exists_lem_6 (Sum.inl i)
  · exact Module.Basis.mk_apply hli mvpoly_poly_submodule_exists_lem_6 (Sum.inr j)

end h_step_hyp_56446

section h_step_hyp_37400

variable (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S'] [Algebra S S']
  [IsScalarTower (MvPolynomial ι k) S S']

theorem schemes_curves_eq_lem_2076 (i : ι) :
    algebraMap S S' (artinGaloisDef_50 k ι S i) = artinGaloisDef_50 k ι S' i := by
  rw [schemes_curves_eq_lem_2450, schemes_curves_eq_lem_2450]
  exact (IsScalarTower.algebraMap_apply (MvPolynomial ι k) S S' (MvPolynomial.X i)).symm

end h_step_hyp_37400

section h_step_hyp_47512

variable (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
  (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
  [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
  [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
  [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
  [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']

private theorem schemes_curves_prop_of_mvpoly_poly_lem_42
    (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (S' : Type*) [CommRing S']
    [Algebra k S] [Algebra k S'] [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) S']
    [Algebra S S'] [IsScalarTower k (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S']
    [IsScalarTower k S S'] [IsScalarTower (MvPolynomial ι k) S S']
    [Algebra.FormallyEtale (MvPolynomial ι k) S] [Algebra.FormallyEtale (MvPolynomial ι k) S']
    (ω : KaehlerDifferential k S) (i : ι) :
    (schemesCurvesDef_34 k ι S').repr (KaehlerDifferential.map k k S S' ω) i
      = algebraMap S S' ((schemesCurvesDef_34 k ι S).repr ω i) := by
  have hb : ∀ j : ι, KaehlerDifferential.map k k S S' (schemesCurvesDef_34 k ι S j)
      = schemesCurvesDef_34 k ι S' j := by
    intro j
    simp only [schemes_curves_eq_lem_2342, KaehlerDifferential.map_D,
      schemes_curves_eq_lem_2076]
  have hω : ω = ∑ j : ι, (schemesCurvesDef_34 k ι S).repr ω j • schemesCurvesDef_34 k ι S j :=
    ((schemesCurvesDef_34 k ι S).sum_repr ω).symm
  have key : KaehlerDifferential.map k k S S' ω
      = ∑ j : ι, algebraMap S S' ((schemesCurvesDef_34 k ι S).repr ω j) • schemesCurvesDef_34 k ι S' j := by
    conv_lhs => rw [hω]
    rw [map_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [map_smul, hb j]
    exact algebra_compatible_smul S' ((schemesCurvesDef_34 k ι S).repr ω j) (schemesCurvesDef_34 k ι S' j)
  rw [key]
  simp only [Module.Basis.repr_sum_self]

theorem schemes_curves_eq_of_det_lem (v : ι → S) :
    algebraMap S S' ((schemesCurvesDef_34 k ι S).det fun i : ι => KaehlerDifferential.D k S (v i)) =
      (schemesCurvesDef_34 k ι S').det
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
  have h_eq_hyp_8270 : (algebraMap S S').mapMatrix
        ((schemesCurvesDef_34 k ι S).toMatrix fun i : ι => KaehlerDifferential.D k S (v i))
      = (schemesCurvesDef_34 k ι S').toMatrix
        fun i : ι => KaehlerDifferential.D k S' (algebraMap S S' (v i)) := by
    ext i j
    have h0 : KaehlerDifferential.D k S' (algebraMap S S' (v j))
        = KaehlerDifferential.map k k S S' (KaehlerDifferential.D k S (v j)) := by
      simp only [KaehlerDifferential.map_D]
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Module.Basis.toMatrix_apply, h0]
    exact (schemes_curves_prop_of_mvpoly_poly_lem_42 k ι S S' (KaehlerDifferential.D k S (v j)) i).symm
  rw [Module.Basis.det_apply, Module.Basis.det_apply, RingHom.map_det, h_eq_hyp_8270]

end h_step_hyp_47512

section Criterion

theorem mvpoly_poly_prop_lem_388 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι]
    [DecidableEq ι] (T : Type*) [CommRing T] [Algebra k T] [Algebra (MvPolynomial ι k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (hw : ∀ i : ι, w i = SchemesCurvesCoordNs.artinGaloisDef_50 k ι T i)
    (diff_det_eq_of_matrix_lem_6 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  have h_eq_hyp_9734 : (fun i : ι => KaehlerDifferential.D k T (SchemesCurvesCoordNs.artinGaloisDef_50 k ι T i)) =
      fun i : ι => KaehlerDifferential.D k T (w i) := by
    funext i
    rw [hw i]
  have h : IsUnit (e.det fun i : ι =>
      KaehlerDifferential.D k T (SchemesCurvesCoordNs.artinGaloisDef_50 k ι T i)) := by
    rw [h_eq_hyp_9734]
    exact diff_det_eq_of_matrix_lem_6
  exact SchemesCurvesCoordNs.mvpoly_poly_prop_of_det_lem_4 k ι T e h

theorem mvpoly_poly_prop_of_det_lem_2 {k : Type*} [CommRing k] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Type*} [CommRing T] [Algebra k T] [Algebra.FormallySmooth k T]
    (e : Module.Basis ι T (KaehlerDifferential k T)) (w : ι → T)
    (diff_det_eq_of_matrix_lem_6 : IsUnit (e.det fun i : ι => KaehlerDifferential.D k T (w i))) :
    letI : Algebra (MvPolynomial ι k) T :=
      (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  let h_step_hyp_2244 : Algebra (MvPolynomial ι k) T :=
    (MvPolynomial.aeval w : MvPolynomial ι k →ₐ[k] T).toRingHom.toAlgebra
  have mvpoly_poly_coeff_eq_lem_106 : ∀ p : MvPolynomial ι k,
      algebraMap (MvPolynomial ι k) T p = MvPolynomial.aeval w p := fun _ => rfl
  have h_step_hyp_8108 : IsScalarTower k (MvPolynomial ι k) T :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [mvpoly_poly_coeff_eq_lem_106, MvPolynomial.algebraMap_eq, MvPolynomial.aeval_C]
  show Algebra.FormallyEtale (MvPolynomial ι k) T
  refine mvpoly_poly_prop_lem_388 k ι T e w (fun i => ?_) diff_det_eq_of_matrix_lem_6
  show w i = algebraMap (MvPolynomial ι k) T (MvPolynomial.X i)
  rw [mvpoly_poly_coeff_eq_lem_106, MvPolynomial.aeval_X]

end Criterion

section Generators

theorem ideal_eq_lem_338 {A : Type*} [CommRing A] {n : ℕ}
    (y z c : Fin n → A) (hc : ∀ i, IsUnit (c i)) (hz : ∀ i, z i = y i * c i) :
    Ideal.span (Set.range z) = Ideal.span (Set.range y) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    rw [SetLike.mem_coe, hz i]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
  · rw [Ideal.span_le]
    rintro w ⟨i, rfl⟩
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := hc i
    have hy : y i = z i * (↑v⁻¹ : A) := by
      rw [hz i, ← core_arithmetic_eq_lem_15176, mul_assoc, Units.mul_inv, mul_one]
    rw [SetLike.mem_coe, hy]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

theorem schemes_curves_prop_of_ideal_lin_indep_lem (k : Type*) [CommRing k] (S : Type*) [CommRing S] [Algebra k S]
    (q : Ideal S) [q.IsPrime] (A : Type*) [CommRing A] [Algebra S A] [Algebra k A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (h : ℕ) (y : Fin h → A)
    (h_mem_hyp_2074 : Ideal.span (Set.range y) = IsLocalRing.maximalIdeal A)
    (hindep : LinearIndependent (IsLocalRing.ResidueField A)
      fun i : Fin h =>
        (1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) :
    ∃ s : Fin h → S,
      (∀ i : Fin h, s i ∈ q) ∧
      Ideal.span (Set.range fun i : Fin h => algebraMap S A (s i)) =
        IsLocalRing.maximalIdeal A ∧
      LinearIndependent (IsLocalRing.ResidueField A)
        fun i : Fin h =>
          (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
            KaehlerDifferential.D k A (algebraMap S A (s i)) := by
  classical
  choose p hp using fun i : Fin h =>
    IsLocalization.surj (M := q.primeCompl) (S := A) (y i)
  obtain ⟨s, c, hcu, hmul⟩ : ∃ (s : Fin h → S) (c : Fin h → A),
      (∀ i, IsUnit (c i)) ∧ ∀ i, algebraMap S A (s i) = y i * c i :=
    ⟨fun i => (p i).1, fun i => algebraMap S A ((p i).2 : S),
      fun i => IsLocalization.map_units (M := q.primeCompl) (S := A) ((p i).2),
      fun i => (hp i).symm⟩
  have h_mem_hyp_1954 : ∀ i : Fin h, y i ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← h_mem_hyp_2074]
    exact Ideal.subset_span ⟨i, rfl⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · intro i
    by_contra hni
    have hunit : IsUnit (algebraMap S A (s i)) :=
      IsLocalization.map_units (M := q.primeCompl) (S := A) ⟨s i, hni⟩
    have hmem : algebraMap S A (s i) ∈ IsLocalRing.maximalIdeal A := by
      rw [hmul i]
      exact Ideal.mul_mem_right _ _ (h_mem_hyp_1954 i)
    exact mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal _).mp hmem) hunit
  · refine Eq.trans ?_ h_mem_hyp_2074
    exact ideal_eq_lem_338 y
      (fun i : Fin h => algebraMap S A (s i)) c hcu hmul
  · have coeff_ne_zero_of_val_lem : ∀ i : Fin h, IsLocalRing.residue A (c i) ≠ 0 := fun i =>
      ((hcu i).map (IsLocalRing.residue A)).ne_zero
    have h_eq_hyp_9734 : (fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
        KaehlerDifferential.D k A (algebraMap S A (s i))) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      rw [hmul i]
      exact KaehlerDifferential.schemes_curves_eq_of_ideal_lem_48 k A (y i) (c i) (h_mem_hyp_1954 i)
    have supp_deg_mem_lem : ((fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (coeff_ne_zero_of_val_lem i)) •
        fun i : Fin h => (1 : IsLocalRing.ResidueField A) ⊗ₜ[A]
          KaehlerDifferential.D k A (y i)) =
        fun i : Fin h => IsLocalRing.residue A (c i) •
          ((1 : IsLocalRing.ResidueField A) ⊗ₜ[A] KaehlerDifferential.D k A (y i)) := by
      funext i
      simp [Units.smul_def]
    have key := hindep.units_smul
      (fun i : Fin h => Units.mk0 (IsLocalRing.residue A (c i)) (coeff_ne_zero_of_val_lem i))
    rw [h_eq_hyp_9734, ← supp_deg_mem_lem]
    exact key

end Generators

end SchemesCurvesNs228
end SchemesCurvesNs936
