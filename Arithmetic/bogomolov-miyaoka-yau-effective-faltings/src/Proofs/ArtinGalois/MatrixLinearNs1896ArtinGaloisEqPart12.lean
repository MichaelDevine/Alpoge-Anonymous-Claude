import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisNs2956

variable {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ρ : ℕ}

theorem artin_galois_eq_zero_of_submodule_abs_lem (e : Basis (Fin ρ) K W) {i j : Fin ρ} {z : W}
    (hz : z ∈ Submodule.span K (e '' {k | k < i})) (hj : i ≤ j) : e.repr z j = 0 := by
  rw [e.mem_span_image] at hz
  by_contra h
  exact absurd (hz (Finsupp.mem_support_iff.mpr h)) (not_lt.mpr hj)

theorem core_arithmetic_iff_lem_174 (e : Basis (Fin ρ) K W) (S : Set W) (i : Fin ρ) (a : K) :
    (∃ z ∈ Submodule.span K (e '' {k | k < i}), a • e i + z ∈ S) ↔
      ∃ w ∈ S, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = a := by
  constructor
  · rintro ⟨z, hz, hw⟩
    refine ⟨_, hw, fun j hj => ?_, ?_⟩
    · simp [artin_galois_eq_zero_of_submodule_abs_lem e hz hj.le, hj.ne]
    · simp [artin_galois_eq_zero_of_submodule_abs_lem e hz le_rfl]
  · rintro ⟨w, hw, mvpoly_poly_ideal_exists_lem_42, hi⟩
    refine ⟨w - a • e i, ?_, by simpa using hw⟩
    rw [e.mem_span_image]
    intro j hj
    rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
    simp only [Set.mem_ofPred_eq]
    by_contra hji
    rcases (not_lt.mp hji).lt_or_eq with h | h
    · exact hj (by simp [mvpoly_poly_ideal_exists_lem_42 j h, h.ne])
    · subst h
      exact hj (by simp [hi])

end ArtinGaloisNs2956

theorem ArtinGaloisNs2956 : IsArtinGaloisEqPred1500 := by
  intro L Ω K _ _ _ _ _ t x _ hx W _ _ ρ G e o M h_step_hyp_62250
  have := hx.closed
  have hA : ∀ i : Fin ρ, {j | ArtinGaloisNormNs2 o j i} = {j | j < i} := fun i => Set.ext fun j => h_step_hyp_62250 j i
  have key : ∀ (V : ValuationSubring K) i a,
      (∃ z ∈ Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j i}), a • e i + z ∈ convex_measure_mem_lem_12 V 1 (G : Set W)) ↔
        CombinatoricsGraphNs888 G e V i a := by
    intro V i a
    rw [hA i]
    refine (ArtinGaloisNs2956.core_arithmetic_iff_lem_174 e (convex_measure_mem_lem_12 V 1 (G : Set W)) i a).trans ?_
    simp only [CombinatoricsGraphNs888, artin_galois_iff_lem_378, SetLike.mem_coe]
  have h_submodule_hyp_60 : ∀ i, e i ∉ Submodule.span K (e '' {j | ArtinGaloisNormNs2 o j i}) := by
    intro i h
    rw [hA i, e.mem_span_image, e.repr_self, Finsupp.support_single_ne_zero _ one_ne_zero] at h
    exact lt_irrefl i (h (Finset.mem_singleton_self i))
  have h_iff_hyp_10 : Chain2 L Ω o G e M ↔
      ∀ V, Over L Ω V → ∀ i a, CombinatoricsGraphNs888 G e V i a ↔ V.valuation a ≤ matrix_linear_le_lem_4 (M i) V := by
    constructor
    · intro h V hV i a
      rw [← key]
      exact (h i).2 V hV a
    · intro h i
      exact ⟨h_submodule_hyp_60 i, fun V hV a => (key V i a).trans (h V hV i a)⟩
  refine ⟨?_, fun h => ?_⟩
  · rw [h_iff_hyp_10]
    constructor
    · rintro ⟨hab, hle⟩ V hV i a
      obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem (M i) V
      have hu0 := artin_galois_ne_zero_lem_104 hu
      have core_arithmetic_eq_lem_15176 := prime_iff_lem_2.mp hu
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr hu0
      constructor
      · intro ha
        have h1 := (V.valuation_le_one_iff _).mpr (hle V hV i u a hu ha)
        calc V.valuation a = V.valuation (a / u) * V.valuation u := by
              rw [← map_mul, div_mul_cancel₀ a hu0]
          _ ≤ 1 * V.valuation u := mul_le_mul_left h1 _
          _ = matrix_linear_le_lem_4 (M i) V := by rw [one_mul, core_arithmetic_eq_lem_15176]
      · intro ha
        rw [← core_arithmetic_eq_lem_15176] at ha
        have h1 : V.valuation (a / u) ≤ 1 := by
          rw [map_div₀, div_eq_mul_inv]
          calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left ha _
            _ = 1 := mul_inv_cancel₀ hvu
        obtain ⟨w, hw, mvpoly_poly_ideal_exists_lem_42, hi⟩ := hab V hV i u hu
        refine ⟨(a / u) • w, artin_galois_iff_lem_378.mpr (witt_subspace_iff_lem_2 _ (by simpa using h1) (artin_galois_iff_lem_378.mp hw)),
          fun j hj => by simp [mvpoly_poly_ideal_exists_lem_42 j hj], ?_⟩
        simp [hi, div_mul_cancel₀ a hu0]
    · intro h
      refine ⟨fun V hV i u hu => (h V hV i u).mpr (prime_iff_lem_2.mp hu).le,
        fun V hV i u u' hu hu' => ?_⟩
      have h1 := (h V hV i u').mp hu'
      rw [← prime_iff_lem_2.mp hu] at h1
      have hvu : V.valuation u ≠ 0 := (map_ne_zero _).mpr (artin_galois_ne_zero_lem_104 hu)
      rw [← V.valuation_le_one_iff, map_div₀, div_eq_mul_inv]
      calc _ ≤ V.valuation u * (V.valuation u)⁻¹ := mul_le_mul_left h1 _
        _ = 1 := mul_inv_cancel₀ hvu
  · have core_arithmetic_eq_lem_7230 : ∀ i, e i ∈ Submodule.span K (G : Set W) := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        obtain ⟨u, hu0, hu⟩ := val_ne_zero_lem_98 (M i) (⊤ : ValuationSubring K)
        obtain ⟨z, hz, hw⟩ := ((h i).2 ⊤ artin_galois_eq_lem_1272 u).mpr hu.le
        have h_step_hyp_24340 : z ∈ Submodule.span K (G : Set W) := by
          refine Submodule.span_le.mpr ?_ hz
          rintro _ ⟨j, hj, rfl⟩
          exact ih j ((h_step_hyp_62250 j i).mp hj)
        have h2 : u • e i ∈ Submodule.span K (G : Set W) := by
          simpa using Submodule.sub_mem _ (submodule_mem_lem_4 hw) h_step_hyp_24340
        exact (Submodule.smul_mem_iff _ hu0).mp h2
    rw [eq_top_iff, ← e.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact core_arithmetic_eq_lem_7230 i

end Arithmetic2.Parshin.MatrixLinearNs1896
