module
public import Proofs.WittSubspace.WittSubspaceNs1056MvpolyPolyPrime
public import Proofs.WittSubspace.WittSubspaceNs1048RingConvexMeasureLt

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem coeff_eq_of_mvpoly_poly_lem_80 {σ R : Type} [CommSemiring R] {w : σ → ℝ}
    {G : MvPolynomial σ R} {g : ℝ} (hG : G.IsWeightedHomogeneous w g) (A : MvPolynomial σ R) (c : ℝ)
    (d : σ →₀ ℕ) :
    (G * weightedHomogeneousComponent w c A).coeff d =
      if Finsupp.weight w d = g + c then (G * A).coeff d else 0 := by
  classical
  split_ifs with h
  · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · rfl
    · by_cases h_ne_zero_hyp_1506 : G.coeff x.1 = 0
      · rw [h_ne_zero_hyp_1506, zero_mul, zero_mul]
      · exfalso
        apply h2
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_ne_zero_hyp_1506] at h
        linarith
  · rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [MvPolynomial.coeff_weightedHomogeneousComponent]
    split_ifs with h2
    · by_cases h_ne_zero_hyp_1506 : G.coeff x.1 = 0
      · rw [h_ne_zero_hyp_1506, zero_mul]
      · exfalso
        apply h
        have hx' : x.1 + x.2 = d := by simpa using hx
        rw [← hx', map_add, hG h_ne_zero_hyp_1506, h2]
    · rw [mul_zero]

theorem weighted_homog_mem_lem : IsPrimeSumExistsPred6 := by
  intro p _ ω n F G A w g hF hG hsum
  classical
  have hom : ∀ {Q : CoreArithmeticNs16 (CoreArithmeticNs2718 p) wittPrimeDef_4} {γ : ℝ}, Q ∈ submoduleAbsDef_16 p wittPrimeDef_4 (CoreArithmeticNs2718 p) ω γ →
      Q.IsWeightedHomogeneous (fun v : ConvexMeasureNs106 wittPrimeDef_4 => ω v.1.1 * val_iff_lem_160 p v) γ :=
    fun h _ hd => supp_iff_lem_32.1 h _ (mem_support_iff.2 hd)
  refine ⟨fun j => weightedHomogeneousComponent (fun v : ConvexMeasureNs106 wittPrimeDef_4 => ω v.1.1 * val_iff_lem_160 p v) (w - g j) (A j),
    fun j => supp_iff_lem_50.2 fun m hm =>
      (weightedHomogeneousComponent_isWeightedHomogeneous _ _ (mem_support_iff.1 hm)).le, ?_⟩
  refine MvPolynomial.ext _ _ fun d => ?_
  have key := fun j => coeff_eq_of_mvpoly_poly_lem_80 (hom (hG j)) (A j) (w - g j) d
  simp only [MvPolynomial.coeff_sum]
  by_cases h : Finsupp.weight (fun v : ConvexMeasureNs106 wittPrimeDef_4 => ω v.1.1 * val_iff_lem_160 p v) d = w
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : ConvexMeasureNs106 wittPrimeDef_4 => ω v.1.1 * val_iff_lem_160 p v) (w - g j) (A j)).coeff d =
        (G j * A j).coeff d := fun j _ => by
      rw [key j]
      exact if_pos (by rw [h]; ring)
    rw [Finset.sum_congr rfl e, hsum, MvPolynomial.coeff_sum]
  · have e : ∀ j ∈ Finset.range (n + 1), (G j *
        weightedHomogeneousComponent (fun v : ConvexMeasureNs106 wittPrimeDef_4 => ω v.1.1 * val_iff_lem_160 p v) (w - g j) (A j)).coeff d = 0 :=
      fun j _ => by
        rw [key j]
        exact if_neg fun h' => h (by linarith)
    rw [Finset.sum_congr rfl e, Finset.sum_const_zero]
    by_contra coeff_ne_zero_of_val_lem
    exact h (hom hF coeff_ne_zero_of_val_lem)

end Arithmetic2.Roth.WittSubspaceNs1056
