import Proofs.CoreArithmetic.ArtinGaloisNs2112CoreArithmeticIff
import Proofs.ArtinGalois.ArtinGaloisNs2752CoreArithmeticInj

noncomputable section

open Arithmetic2.V.SchemeSetting Arithmetic2.ArtinGaloisNs2722.ArtinGaloisNs2752

namespace Arithmetic2.ArtinGaloisNs2112.ArtinGaloisNs3090

variable {L K : Type} [Field L] [Field K] [Algebra L K] {X : ArtinGaloisNs80 L K} {b : Fin (X.M + 1)}

theorem artin_galois_iff_lem_264 {R : Set K} {ι : Type} [Fintype ι] [Unique ι] (z : ι → K) (w : K) :
    w ∈ submodule_abs_le_of_matrix_lem R z ↔ ∃ c ∈ R, w = c * z default :=
  ⟨fun ⟨c, hc, h⟩ => ⟨c default, hc _, by simpa using h⟩, fun ⟨c, hc, h⟩ => ⟨fun _ => c, fun _ => hc, by simpa using h⟩⟩

theorem artin_galois_eq_of_ideal_prime_lem_12 (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) (g : X.artin_galois_eq_lem_7100 b) (hg : g ∈ q.asIdeal)
    (h : ∀ a ∈ q.asIdeal, ∃ t ∉ q.asIdeal, ∃ c, t * a = c * g) : submodule_abs_le_of_matrix_lem (X.localRing b q) ![(g : K)] = polynomial_rings_eq_lem_76 X b q := by
  ext w
  rw [artin_galois_iff_lem_264]
  constructor
  · rintro ⟨c, ⟨s, hs, hc⟩, rfl⟩
    exact ⟨s, ⟨_, hc⟩ * g, hs, q.asIdeal.mul_mem_left _ hg, by simp [mul_assoc]⟩
  · rintro ⟨s, a, hs, ha, hw⟩
    obtain ⟨t, ht, c, hc⟩ := h a ha
    have hc' : (t : K) * a = c * g := congrArg Subtype.val hc
    have h1 := zmod_exists_lem_38 hs
    have h2 := zmod_exists_lem_38 ht
    refine ⟨c * (s : K)⁻¹ * (t : K)⁻¹, (core_arithmetic_eq_lem_236 q).mul_mem ((core_arithmetic_eq_lem_236 q).mul_mem (ideal_prime_mem_lem_18 q c.2)
      (artin_galois_mem_of_ideal_prime_lem_4 hs)) (artin_galois_mem_of_ideal_prime_lem_4 ht), ?_⟩
    rw [← hw] at hc'
    simp only [Matrix.cons_val_fin_one]
    field_simp
    linear_combination hc'

theorem combinatorics_graph_exists_of_submodule_zmod_lem (Δ : PolynomialRingsNs1372 X) [Unique (Fin Δ.count)] [Unique (Fin Δ.size)]
    [IsPrincipalIdealRing (X.artin_galois_eq_lem_7100 b)] (e : X.artin_galois_eq_lem_7100 b) (he : Squarefree e) (hΔ : ∀ j l, mvpolyPolyDef_636 Δ b j l = e)
    (q : PrimeSpectrum (X.artin_galois_eq_lem_7100 b)) : ∃ (z : Fin 1 → K) (ι : _), PolynomialRingsNs1616 Δ b q z ι := by
  obtain ⟨P, hP⟩ := (IsPrincipalIdealRing.principal q.asIdeal).principal
  have hmem : ∀ a, a ∈ q.asIdeal ↔ ∃ c, c * P = a := fun a => by rw [hP]; exact Ideal.mem_span_singleton'
  have h1 : (1 : X.artin_galois_eq_lem_7100 b) ∉ q.asIdeal := fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  by_cases hq : e ∈ q.asIdeal
  · obtain ⟨h, hh⟩ := (hmem e).1 hq
    have h_ideal_hyp_76 : h ∉ q.asIdeal := fun hn => by
      obtain ⟨c, hc⟩ := (hmem h).1 hn
      have hu : IsUnit P := he P ⟨c, by rw [← hh, ← hc]; ring⟩
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ ((hmem P).2 ⟨1, one_mul _⟩) hu)
    refine ⟨![(e : K)], fun _ => some 0, artin_galois_eq_of_ideal_prime_lem_12 q e hq fun a ha => ?_,
      fun j j' _ _ _ => Subsingleton.elim j j', fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨h, h_ideal_hyp_76, c, by rw [← hh, ← hc]; ring⟩
    · ext w
      simp [artin_galois_iff_lem_264, hΔ]
  · refine ⟨![(P : K)], fun _ => none, artin_galois_eq_of_ideal_prime_lem_12 q P ((hmem P).2 ⟨1, one_mul _⟩) fun a ha => ?_,
      fun j j' _ h _ => by simp at h, fun j => ?_⟩
    · obtain ⟨c, hc⟩ := (hmem a).1 ha
      exact ⟨1, h1, c, by rw [hc, one_mul]⟩
    · ext w
      rw [artin_galois_iff_lem_264, artin_galois_iff_lem_264, hΔ]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * e, (core_arithmetic_eq_lem_236 q).mul_mem hc (ideal_prime_mem_lem_18 q e.2), by simp⟩
      · rintro ⟨c, hc, rfl⟩
        exact ⟨c * (e : K)⁻¹, (core_arithmetic_eq_lem_236 q).mul_mem hc (artin_galois_mem_of_ideal_prime_lem_4 hq), by simp [zmod_exists_lem_38 hq]⟩

theorem polynomial_rings_prop_lem_1754 {A : Subalgebra L K} {s : K} (hs : Transcendental L s) (hA : A = Algebra.adjoin L {s}) :
    ∃ φ : Polynomial L ≃ₐ[L] A, ∀ P, (φ P : K) = Polynomial.aeval s P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA
  subst hA
  exact ⟨AlgEquiv.ofInjective _ (transcendental_iff_injective.1 hs), fun _ => rfl⟩

theorem artin_galois_eq_lem_6874 (s : K) (v : Fin 2 → K) (h : ∀ i, v i = 1 ∨ v i = s) (hs : ∃ i, v i = s) :
    Algebra.adjoin L (Set.range v) = Algebra.adjoin L {s} := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hs))
  rintro _ ⟨i, rfl⟩
  rcases h i with h | h <;> rw [h]
  exacts [one_mem _, Algebra.subset_adjoin rfl]

def complex_analytic_ne_zero_lem_6 : PolynomialRingsNs1372 poly_eq_lem_2 :=
  ⟨1, 1, fun _ _ => mvpolyPolyDef_68, fun _ => 6, 2, fun _ => 1, two_pos, artinGaloisDef_1570.homogeneous, artinGaloisDef_1570.proper⟩

theorem matrix_linear_prop_lem_2094 (b : Fin 2) : ∃ (s : RatFunc ℚ) (ε : ℚ), Transcendental ℚ s ∧ poly_eq_lem_2.artin_galois_eq_lem_7100 b = Algebra.adjoin ℚ {s} ∧
    ε ≠ 0 ∧ ∀ j l, mvpolyPolyDef_636 complex_analytic_ne_zero_lem_6 b j l = Polynomial.aeval s (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have he : ∀ j l, mvpolyPolyDef_636 complex_analytic_ne_zero_lem_6 b j l = artinGaloisDef_608 / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b ^ 6 := fun j l => by
    rw [← artin_galois_eq_lem_5354]; rfl
  have hc : poly_eq_lem_2.artin_galois_eq_lem_7100 b = Algebra.adjoin ℚ (Set.range fun i : Fin 2 =>
    (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) i / (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) b) := rfl
  rw [hc]
  simp only [he]
  fin_cases b
  · refine ⟨RatFunc.X, 1, RatFunc.transcendental_X, artin_galois_eq_lem_6874 _ _ (fun i => ?_) ⟨1, by simp⟩, one_ne_zero,
      fun _ _ => by simp [artinGaloisDef_608]⟩
    fin_cases i <;> simp
  · refine ⟨RatFunc.X⁻¹, -1, fun h => RatFunc.transcendental_X (K := ℚ) (IsAlgebraic.inv_iff.1 h),
      artin_galois_eq_lem_6874 _ _ (fun i => ?_) ⟨0, by simp⟩, by norm_num, fun _ _ => ?_⟩
    · fin_cases i <;> simp [hX]
    · simp [artinGaloisDef_608]
      field_simp

theorem artin_galois_eq_lem_5710 : IsIdealPrimeExistsPred22 complex_analytic_ne_zero_lem_6 1 := by
  refine ⟨⟨ArtinGaloisStruct12, ?_⟩, fun b => ?_, fun _ => one_le_two, fun b q _ => ?_⟩
  · have hind : AlgebraicIndependent ℚ ArtinGaloisStruct12 :=
      algebraicIndependent_unique_type_iff.2 (RatFunc.transcendental_X (K := ℚ))
    have hr : Set.range ArtinGaloisStruct12 = {RatFunc.X} := Set.range_const
    rw [hind.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top, hr,
      RatFunc.adjoin_X]
    infer_instance
  · obtain ⟨s, ε, hs, hA, -⟩ := matrix_linear_prop_lem_2094 b
    obtain ⟨φ, -⟩ := polynomial_rings_prop_lem_1754 hs hA
    have : Algebra.Smooth ℚ (Polynomial ℚ) := ⟨inferInstance, inferInstance⟩
    exact Algebra.Smooth.of_equiv φ
  · obtain ⟨s, ε, hs, hA, hε, he⟩ := matrix_linear_prop_lem_2094 b
    obtain ⟨φ, hφ⟩ := polynomial_rings_prop_lem_1754 hs hA
    have : IsPrincipalIdealRing (poly_eq_lem_2.artin_galois_eq_lem_7100 b) := IsPrincipalIdealRing.of_surjective φ φ.surjective
    let _ : Unique (Fin complex_analytic_ne_zero_lem_6.count) := inferInstanceAs (Unique (Fin 1))
    let _ : Unique (Fin complex_analytic_ne_zero_lem_6.size) := inferInstanceAs (Unique (Fin 1))
    refine combinatorics_graph_exists_of_submodule_zmod_lem complex_analytic_ne_zero_lem_6 (φ (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C 1))) ?_
      (fun j l => by rw [he, hφ]) q
    have hsq : Squarefree (Polynomial.C ε * (Polynomial.X ^ 6 - Polynomial.C (1 : ℚ))) :=
      (associated_unit_mul_left _ _ (Polynomial.isUnit_C.2 hε.isUnit)).squarefree_iff.2
        (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    intro a ⟨c, hc⟩
    have := hsq (φ.symm a) ⟨φ.symm c, by rw [← map_mul, ← map_mul, ← hc, φ.symm_apply_apply]⟩
    simpa using this.map φ

end Arithmetic2.ArtinGaloisNs2112.ArtinGaloisNs3090

namespace Arithmetic2.ArtinGaloisNs2112

theorem artin_galois_eq_lem_7114 : IsArtinGaloisEqPred1978 := by
  intro h h₂
  obtain ⟨h₁, -⟩ := h ℚ (RatFunc ℚ) poly_eq_lem_2 ArtinGaloisNs3090.complex_analytic_ne_zero_lem_6 1 ArtinGaloisNs3090.artin_galois_eq_lem_5710
  refine ⟨RatFunc ℚ, inferInstance, h_step_hyp_3702, poly_eq_lem_2, ArtinGaloisNs3090.complex_analytic_ne_zero_lem_6, rfl, fun _ => rfl, ArtinGaloisNs3090.artin_galois_eq_lem_5710,
    fun hs => h₁.1 hs ⟨1, 2, ArtinGaloisStruct12, coeff, (h₂ _ _ _ _ 1 1 2 ArtinGaloisStruct12 coeff ArtinGaloisNs3090.artin_galois_eq_lem_5710).2 coeff_eq_lem_504⟩,
    fun G e _ hG => ?_⟩
  have h0 : core_arithmetic_prop_of_inj_lem G = 0 := Polynomial.funext fun t => by
    have := hG (![1, t] : Fin 2 → ℚ) (val_exists_lem_110 t)
    simpa using (poly_eq_of_mvpoly_lem_86 G t).symm.trans this
  exact (poly_eq_of_mvpoly_lem_86 G RatFunc.X).trans (by rw [h0, map_zero])

end Arithmetic2.ArtinGaloisNs2112
