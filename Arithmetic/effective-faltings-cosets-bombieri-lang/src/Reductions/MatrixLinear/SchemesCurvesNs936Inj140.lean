import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936Ideal136
import Reductions.SchemesCurves.SchemesCurvesNs936MvpolyPolyStruct218
import Reductions.MatrixLinear.IsRegularLocalRingIdealSubmoduleCard
import Reductions.SchemesCurves.SchemesCurvesNs936UniverseSchemesCurvesNs714

universe u

namespace SchemesCurvesNs936

private theorem inj_prop_lem_140 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S]
    [Nontrivial S] : Function.Injective (algebraMap (MvpolyPolyStruct218 k m) S) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra h
  have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S)
    (mem_nonZeroDivisors_of_ne_zero h)
  have h1 : (1 : S) = 0 := by
    apply hreg
    show a • (1 : S) = a • (0 : S)
    rw [smul_zero, Algebra.smul_def, ha, zero_mul]
  exact one_ne_zero h1

private theorem ideal_prop_of_prime_lem_10 {S : Type u} [CommRing S] (a : S)
    (h : ∀ (Q : Ideal S) [Q.IsPrime],
      (Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S))).IsRadical) :
    (Ideal.span ({a} : Set S)).IsRadical := by
  intro x hx
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp hx
  by_contra hxI
  obtain ⟨K, h_iff_hyp_38⟩ : ∃ K : Ideal S, ∀ b : S, b ∈ K ↔ b * x ∈ Ideal.span ({a} : Set S) :=
    ⟨{ carrier := {s : S | s * x ∈ Ideal.span ({a} : Set S)}
       zero_mem' := by
         show (0 : S) * x ∈ Ideal.span ({a} : Set S)
         rw [zero_mul]
         exact Ideal.zero_mem _
       add_mem' := by
         intro b c hb hc
         show (b + c) * x ∈ Ideal.span ({a} : Set S)
         rw [add_mul]
         exact Ideal.add_mem _ hb hc
       smul_mem' := by
         intro c b hb
         show (c • b) * x ∈ Ideal.span ({a} : Set S)
         rw [smul_eq_mul, mul_assoc]
         exact Ideal.mul_mem_left _ c hb },
     fun b => Iff.rfl⟩
  have h_ne_zero_hyp_120 : K ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ K := by rw [htop]; exact Submodule.mem_top
    have h2 := (h_iff_hyp_38 1).mp h1
    rw [one_mul] at h2
    exact hxI h2
  obtain ⟨Q, h_step_hyp_44898, h_step_hyp_35326⟩ := Ideal.exists_le_maximal K h_ne_zero_hyp_120
  have hQp : Q.IsPrime := h_step_hyp_44898.isPrime
  have h_integral_hyp_2 := h Q
  have deriv_coeff_nat_deg_le_lem_6 : (algebraMap S (Localization.AtPrime Q) x) ^ n ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) := by
    rw [← map_pow]
    exact Ideal.mem_map_of_mem _ hn
  have h_step_hyp_59856 : algebraMap S (Localization.AtPrime Q) x ∈
      Ideal.map (algebraMap S (Localization.AtPrime Q)) (Ideal.span ({a} : Set S)) :=
    h_integral_hyp_2 (Ideal.mem_radical_iff.mpr ⟨n, deriv_coeff_nat_deg_le_lem_6⟩)
  rw [Ideal.map_span, Set.image_singleton] at h_step_hyp_59856
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h_step_hyp_59856
  obtain ⟨⟨y, s⟩, core_arithmetic_eq_lem_9086⟩ := IsLocalization.surj (M := Q.primeCompl) c
  have key : algebraMap S (Localization.AtPrime Q) (x * (s : S)) =
      algebraMap S (Localization.AtPrime Q) (a * y) := by
    have h1 : algebraMap S (Localization.AtPrime Q) (x * (s : S))
        = (c * algebraMap S (Localization.AtPrime Q) (s : S)) *
            algebraMap S (Localization.AtPrime Q) a := by
      rw [map_mul, ← hc]; ring
    rw [h1, core_arithmetic_eq_lem_9086, map_mul]; ring
  obtain ⟨mvpoly_poly_det_exists_lem_2, hd⟩ := (IsLocalization.eq_iff_exists Q.primeCompl (Localization.AtPrime Q)).mp key
  have h_step_hyp_62996 : ((mvpoly_poly_det_exists_lem_2 : S) * (s : S)) * x ∈ Ideal.span ({a} : Set S) := by
    have heq : ((mvpoly_poly_det_exists_lem_2 : S) * (s : S)) * x = (mvpoly_poly_det_exists_lem_2 : S) * (x * (s : S)) := by ring
    rw [heq, hd]
    exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self a))
  have hmem : ((mvpoly_poly_det_exists_lem_2 : S) * (s : S)) ∈ K := (h_iff_hyp_38 _).mpr h_step_hyp_62996
  have h_step_hyp_63258 : ((mvpoly_poly_det_exists_lem_2 : S) * (s : S)) ∈ Q := h_step_hyp_35326 hmem
  rcases hQp.mem_or_mem h_step_hyp_63258 with h_mem_hyp_3830 | h_mem_hyp_3830
  · exact mvpoly_poly_det_exists_lem_2.2 h_mem_hyp_3830
  · exact s.2 h_mem_hyp_3830

theorem inj_prop_lem_174 (k : Type u) [Field k] (m : ℕ) (S : Type u) [CommRing S]
    [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S]
    [Nontrivial S] : Function.Injective (schemesCurvesDef_648 k m S) := by
  have hinj := inj_prop_lem_140 k m S
  intro i j hij
  have h : (MvPolynomial.X (ULift.up i) : MvpolyPolyStruct218 k m)
      = MvPolynomial.X (ULift.up j) := by
    apply hinj
    rw [← mvpoly_poly_eq_lem_1606, ← mvpoly_poly_eq_lem_1606]
    exact hij
  exact congrArg ULift.down (MvPolynomial.X_injective h)

theorem lin_indep_prop_of_ideal_prime_lem (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S]
    (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A] [Algebra S A]
    [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ q)
    (h_mem_hyp_3576 : ∀ j ∈ J, algebraMap S A (schemesCurvesDef_648 k m S j) ∈ IsLocalRing.maximalIdeal A) :
    LinearIndependent (IsLocalRing.ResidueField A)
      (fun j : { x : Fin m // x ∈ J } =>
          (IsLocalRing.maximalIdeal A).toCotangent
            ⟨algebraMap S A (schemesCurvesDef_648 k m S (j : Fin m)), h_mem_hyp_3576 (j : Fin m) j.2⟩ :
        { x : Fin m // x ∈ J } → IsLocalRing.CotangentSpace A) := by
  classical
  have hreg : IsRegularLocalRing A := schemes_curves_prop_of_ideal_prime_lem_16 k m S q A
  have hnt : Nontrivial S := by
    rcases subsingleton_or_nontrivial S with hs | hs
    · exfalso
      have := hs
      have h_step_hyp_48100 : (1 : S) = (0 : S) := Subsingleton.elim _ _
      have hA : (1 : A) = 0 := by
        calc (1 : A) = algebraMap S A 1 := (map_one _).symm
          _ = algebraMap S A 0 := by rw [h_step_hyp_48100]
          _ = 0 := map_zero _
      exact one_ne_zero hA
    · exact hs
  obtain ⟨d, w, hwq, h_ideal_hyp_148, h_mem_hyp_2074, hdim⟩ :=
    ideal_exists_of_prime_lem_10 k m S q A J matrix_eq_zero_lem_168
  have h_lt_hyp_1256 : ∀ i, algebraMap S A (w i) ∈ IsLocalRing.maximalIdeal A := by
    intro i
    rw [← h_mem_hyp_2074]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : Fin d → IsLocalRing.CotangentSpace A,
      ∀ i, y i = (IsLocalRing.maximalIdeal A).toCotangent ⟨algebraMap S A (w i), h_lt_hyp_1256 i⟩ :=
    ⟨_, fun i => rfl⟩
  have key : ∀ (b : A), b ∈ Ideal.span (Set.range fun i => algebraMap S A (w i)) →
      ∀ (hb : b ∈ IsLocalRing.maximalIdeal A),
        (IsLocalRing.maximalIdeal A).toCotangent ⟨b, hb⟩ ∈
          Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro b polynomial_rings_eq_lem_496
    have hb' : b ∈ Submodule.span A (Set.range fun i => algebraMap S A (w i)) := polynomial_rings_eq_lem_496
    clear polynomial_rings_eq_lem_496
    induction hb' using Submodule.span_induction with
    | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        intro hz'
        exact Submodule.subset_span ⟨i, by rw [hy i]⟩
    | zero =>
        intro hz'
        have h0 : (⟨(0 : A), hz'⟩ : IsLocalRing.maximalIdeal A) = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add z z' hz hz' ihz h_step_hyp_49370 =>
        intro h_ne_zero_hyp_1932
        have h_norm_sum_le_hyp_2 : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_mem_hyp_2074]; exact hz
        have h_ideal_mem_hyp_2 : z' ∈ IsLocalRing.maximalIdeal A := by rw [← h_mem_hyp_2074]; exact hz'
        have hsum : (⟨z + z', h_ne_zero_hyp_1932⟩ : IsLocalRing.maximalIdeal A) = ⟨z, h_norm_sum_le_hyp_2⟩ + ⟨z', h_ideal_mem_hyp_2⟩ := rfl
        rw [hsum, map_add]
        exact Submodule.add_mem _ (ihz h_norm_sum_le_hyp_2) (h_step_hyp_49370 h_ideal_mem_hyp_2)
    | smul c z hz ih =>
        intro h_ne_zero_hyp_1932
        have h_norm_sum_le_hyp_2 : z ∈ IsLocalRing.maximalIdeal A := by rw [← h_mem_hyp_2074]; exact hz
        have polynomial_rings_eq_of_mvpoly_poly_lem_560 : (⟨c • z, h_ne_zero_hyp_1932⟩ : IsLocalRing.maximalIdeal A) = c • ⟨z, h_norm_sum_le_hyp_2⟩ := rfl
        rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, map_smul, ← IsScalarTower.algebraMap_smul (IsLocalRing.ResidueField A) c]
        exact Submodule.smul_mem _ _ (ih h_norm_sum_le_hyp_2)
  have h_submodule_le_hyp_4 : ⊤ ≤ Submodule.span (IsLocalRing.ResidueField A) (Set.range y) := by
    intro v _
    obtain ⟨⟨b, hb⟩, rfl⟩ := Ideal.toCotangent_surjective (IsLocalRing.maximalIdeal A) v
    exact key b (by rw [h_mem_hyp_2074]; exact hb) hb
  have hcard0 : ((d : ℕ) : WithBot ℕ∞) =
      ((Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) : ℕ) :
        WithBot ℕ∞) :=
    hdim.trans ((IsRegularLocalRing.iff_finrank_cotangentSpace A).mp ‹_›).symm
  have hcard : Fintype.card (Fin d) =
      Module.finrank (IsLocalRing.ResidueField A) (IsLocalRing.CotangentSpace A) := by
    rw [Fintype.card_fin]
    exact_mod_cast hcard0
  have h_lin_indep_hyp_98 : LinearIndependent (IsLocalRing.ResidueField A) y :=
    linearIndependent_of_top_le_span_of_card_eq_finrank h_submodule_le_hyp_4 hcard
  have h_step_hyp_49644 : ∀ j : { x : Fin m // x ∈ J },
      ∃ i : Fin d, w i = schemesCurvesDef_648 k m S (j : Fin m) := fun j => h_ideal_hyp_148 (j : Fin m) j.2
  choose f hf using h_step_hyp_49644
  have hfinj : Function.Injective f := by
    intro j₁ j₂ h_step_hyp_38906
    have h1 : schemesCurvesDef_648 k m S (j₁ : Fin m) = schemesCurvesDef_648 k m S (j₂ : Fin m) := by
      rw [← hf j₁, ← hf j₂, h_step_hyp_38906]
    exact Subtype.ext (inj_prop_lem_174 k m S h1)
  have hcomp := h_lin_indep_hyp_98.comp f hfinj
  have heq : y ∘ f = fun j : { x : Fin m // x ∈ J } =>
      (IsLocalRing.maximalIdeal A).toCotangent
        ⟨algebraMap S A (schemesCurvesDef_648 k m S (j : Fin m)), h_mem_hyp_3576 (j : Fin m) j.2⟩ := by
    funext j
    have h1 : (⟨algebraMap S A (w (f j)), h_lt_hyp_1256 (f j)⟩ : IsLocalRing.maximalIdeal A)
        = ⟨algebraMap S A (schemesCurvesDef_648 k m S (j : Fin m)), h_mem_hyp_3576 (j : Fin m) j.2⟩ :=
      Subtype.ext (congrArg (algebraMap S A) (hf j))
    show y (f j) = _
    rw [hy (f j)]
    exact congrArg _ h1
  rw [← heq]
  exact hcomp

theorem ideal_prod_mem_of_prime_lem_2 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (J : Finset (Fin m))
    (matrix_eq_zero_lem_168 : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ q) :
    (Ideal.span ({∏ j ∈ J, algebraMap S A (schemesCurvesDef_648 k m S j)} : Set A)).IsRadical := by
  classical
  have hreg : IsRegularLocalRing A := schemes_curves_prop_of_ideal_prime_lem_16 k m S q A
  have h_mem_hyp_3576 : ∀ j ∈ J, algebraMap S A (schemesCurvesDef_648 k m S j) ∈ IsLocalRing.maximalIdeal A := by
    intro j hj
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff A q
      (schemesCurvesDef_648 k m S j)).mpr (matrix_eq_zero_lem_168 j hj)
  have hli := lin_indep_prop_of_ideal_prime_lem k m S q A J matrix_eq_zero_lem_168 h_mem_hyp_3576
  have h_eq_hyp_1326 := _root_.IsRegularLocalRing.ideal_prod_prop_of_lin_indep_lem_2
    (fun j : { x : Fin m // x ∈ J } => algebraMap S A (schemesCurvesDef_648 k m S (j : Fin m)))
    (fun j => h_mem_hyp_3576 (j : Fin m) j.2) hli
  rw [← Finset.prod_coe_sort J (fun j => algebraMap S A (schemesCurvesDef_648 k m S j))]
  exact h_eq_hyp_1326

theorem ideal_prod_mem_of_prime_lem_8 (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (q : Ideal S) [q.IsPrime] (A : Type u) [CommRing A]
    [Algebra S A] [IsLocalization q.primeCompl A] [IsLocalRing A] (T : Finset (Fin m)) :
    (Ideal.map (algebraMap S A)
      (Ideal.span ({∏ j ∈ T, schemesCurvesDef_648 k m S j} : Set S))).IsRadical := by
  classical
  obtain ⟨J, h_log_height_sum_hyp_2⟩ : ∃ J : Finset (Fin m),
      J = T.filter (fun j => schemesCurvesDef_648 k m S j ∈ q) := ⟨_, rfl⟩
  have h_subset_hyp_4 : J ⊆ T := by rw [h_log_height_sum_hyp_2]; exact Finset.filter_subset _ _
  have matrix_eq_zero_lem_168 : ∀ j ∈ J, schemesCurvesDef_648 k m S j ∈ q := by
    intro j hj
    rw [h_log_height_sum_hyp_2] at hj
    exact (Finset.mem_filter.mp hj).2
  have hunit : IsUnit (∏ j ∈ T \ J, algebraMap S A (schemesCurvesDef_648 k m S j)) := by
    refine Finset.prod_induction _ _ (fun u v hu core_arithmetic_eq_lem_15176 => hu.mul core_arithmetic_eq_lem_15176) isUnit_one ?_
    intro j hj
    have h1 := Finset.mem_sdiff.mp hj
    have hj' : schemesCurvesDef_648 k m S j ∉ q := by
      intro hmem
      exact h1.2 (by rw [h_log_height_sum_hyp_2]; exact Finset.mem_filter.mpr ⟨h1.1, hmem⟩)
    exact IsLocalization.map_units A (⟨schemesCurvesDef_648 k m S j, hj'⟩ : q.primeCompl)
  have hsplit : ∏ j ∈ T, algebraMap S A (schemesCurvesDef_648 k m S j)
      = (∏ j ∈ T \ J, algebraMap S A (schemesCurvesDef_648 k m S j)) *
        ∏ j ∈ J, algebraMap S A (schemesCurvesDef_648 k m S j) := by
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset h_subset_hyp_4]
  rw [Ideal.map_span, Set.image_singleton, map_prod, hsplit,
    Ideal.span_singleton_mul_left_unit hunit _]
  exact ideal_prod_mem_of_prime_lem_2 k m S q A J matrix_eq_zero_lem_168

theorem ideal_prod_mem_lem_14 (k : Type u) [Field k] (m : ℕ) (S : Type u)
    [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S] [Algebra.Etale (MvpolyPolyStruct218 k m) S]
    (T : Finset (Fin m)) :
    (Ideal.span ({∏ j ∈ T, schemesCurvesDef_648 k m S j} : Set S)).IsRadical := by
  refine ideal_prop_of_prime_lem_10 (∏ j ∈ T, schemesCurvesDef_648 k m S j) ?_
  intro Q hQ
  have : Q.IsPrime := hQ
  exact ideal_prod_mem_of_prime_lem_8 k m S Q (Localization.AtPrime Q) T

theorem ideal_prod_mem_lem (k : Type u) [Field k] (m : ℕ)
    (S : Type u) [CommRing S] [Algebra (MvpolyPolyStruct218 k m) S]
    [Algebra.Etale (MvpolyPolyStruct218 k m) S] (T : Finset (Fin m)) :
    IsReduced (S ⧸ Ideal.span ({∏ j ∈ T, schemesCurvesDef_648 k m S j} : Set S)) :=
  (Ideal.isRadical_iff_quotient_reduced _).mp
    (ideal_prod_mem_lem_14 k m S T)

end SchemesCurvesNs936
