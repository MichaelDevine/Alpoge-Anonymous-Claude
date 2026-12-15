import Proofs.PolynomialRings.WArtinGaloisNs2734
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1172.W
open IntermediateField Set UniformPoints2.W
open UniformBounds (ArtinGaloisNs1316 IsMvpolyPolyValNeZeroPred WittSubspacePointsNs4)
open ArtinGaloisNs3042 (Over)
section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]
def polynomialRingsDef_504 (A : Finset K) : Subalgebra k K where
  carrier := {a | ArtinGaloisNs846 k A a}
  mul_mem' := fun a b O o m => O.mul_mem _ _ (a O o m) (b O o m)
  add_mem' := fun a b O o m => O.add_mem _ _ (a O o m) (b O o m)
  algebraMap_mem' := fun c _ o _ => o c
variable {k}
theorem polynomial_rings_eq_lem_780 {A : Finset K} {b : K} (h : b ∈ A) : ArtinGaloisNs846 k A b := fun _ _ m => m b h
theorem polynomial_rings_eq_lem_6602 {A : Finset K} {x : K} (h : IsIntegral (polynomialRingsDef_504 k A) x) : ArtinGaloisNs846 k A x := fun O o m => by
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O)
    (h.map_of_comp_eq ((algebraMap (polynomialRingsDef_504 k A) K).codRestrict O fun r => r.2 O o m) (RingHom.id K) rfl)
  exact y.2
theorem polynomial_rings_eq_lem_6790 {σ : Type} {A : Finset K} {h : σ → K} (tb : IsTranscendenceBasis k h) (m : ∀ i, h i ∈ A) : adjoin k (polynomialRingsDef_504 k A : Set K) = ⊤ := eq_top_iff.2 fun x _ => by
  obtain ⟨b, matrix_linear_eq_lem_4104, hb⟩ := ((tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := polynomialRingsDef_504 k A)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => polynomial_rings_eq_lem_780 (m i)))).exists_integral_multiple
  have mvpoly_poly_eq_lem_1986 : (b : K) ≠ 0 := fun e => matrix_linear_eq_lem_4104 (Subtype.ext e)
  have := div_mem (subset_adjoin k (polynomialRingsDef_504 k A : Set K) (polynomial_rings_eq_lem_6602 hb)) (subset_adjoin k (polynomialRingsDef_504 k A : Set K) b.2)
  rwa [Subalgebra.smul_def, smul_eq_mul, mul_div_cancel_left₀ _ mvpoly_poly_eq_lem_1986] at this
theorem abs_eq_lem_302 {σ : Type} [Fintype σ] [DecidableEq σ] {O : ValuationSubring K} {u : σ → K} {i : σ} (h : IsMvpolyPolyValNeZeroPred k O u i) : Over k O := fun c => by
  rcases eq_or_ne c 0 with rfl | c0
  · rw [map_zero]; exact O.zero_mem
  · have := h.2.2 (MvPolynomial.C c) (MvPolynomial.C_ne_zero.2 c0) (by simp [MvPolynomial.vars_C])
    rw [MvPolynomial.aeval_C] at this
    exact (O.valuation_le_one_iff _).1 this.le
end

theorem polynomial_rings_eq_lem_5734 (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) : UniformPoints2.W.IsValLePred8 := by
  intro k K _ _ _ _ fg σ _ _ h D polynomial_rings_iff_lem_218 T A β ⟨⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩, un, D', h_step_hyp_38630, de⟩
  obtain rfl : D = D' := (matrixLinearDef_1116 k K fg σ h polynomial_rings_iff_lem_218.tb).1.unique polynomial_rings_iff_lem_218 h_step_hyp_38630
  have matrix_linear_eventually_lem_124 : ∀ O, ArtinGaloisNs1868 k σ A O → Over k O := fun O ⟨_, _, _, d, _⟩ => abs_eq_lem_302 d
  have abs_ne_zero_lem_140 : ∀ O, ArtinGaloisNs1868 k σ A O → ∀ i, ∀ a ∈ O, h i * D i a ∈ O := fun O pa i a ha =>
    (artin_galois_eq_lem_4852 k K fg σ A O (h i • D i) pa).1 (polynomialRingsDef_504 k A) (fun b => polynomial_rings_eq_lem_780) (polynomial_rings_eq_lem_6790 polynomial_rings_iff_lem_218.tb abelian_heights_eq_lem_2914) (fun a ha => ⟨ha O (matrix_linear_eventually_lem_124 O pa) pa.1, (de i).2 a ha⟩) a trivial ha
  have matrixLinearDef_900 : ∀ O, ArtinGaloisNs1868 k σ A O → O.valuation β < 1 → ∀ i c, O.valuation (h i * D i c) ≤ O.valuation c := fun O pa l i =>
    (artin_galois_eq_lem_4852 k K fg σ A O (h i • D i) pa).2 β log_sum_prod_exists_lem l (fun b hb => abs_ne_zero_lem_140 O pa i b (pa.1 b hb)) ((de i).1 O (matrix_linear_eventually_lem_124 O pa) pa.1)
  refine ⟨fun i τ hτ => polynomial_rings_eq_lem_2624 k K fg σ h D polynomial_rings_iff_lem_218 A ⟨fun x => (polynomial_rings_iff_lem_218.tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le (B := (adjoin k (A : Set K)).toSubalgebra)
    (Algebra.adjoin_le (range_subset_iff.2 fun i => subset_adjoin k (A : Set K) (abelian_heights_eq_lem_2914 i)))⟩ _ fun O pa => ?_,
    fun O pa => ⟨fun e => ⟨fun i => pa.1 _ (abelian_heights_eq_lem_2914 i), D, polynomial_rings_iff_lem_218, fun i a _ ha => ?_⟩, matrixLinearDef_900 O pa⟩⟩
  · rw [← O.valuation_le_one_iff, map_div₀]
    refine div_le_one_of_le₀ ?_ zero_le'
    rcases ((O.valuation_le_one_iff _).2 (pa.1 β m1)).eq_or_lt with e | l
    · have u := un O (matrix_linear_eventually_lem_124 O pa) pa.1 e τ (.inl hτ)
      rw [u]
      exact (O.valuation_le_one_iff _).2 (abs_ne_zero_lem_140 O pa i τ ((O.valuation_le_one_iff _).1 u.le))
    · exact matrixLinearDef_900 O pa l i τ
  · have := (O.valuation_le_one_iff _).2 (abs_ne_zero_lem_140 O pa i a ha)
    rwa [map_mul, un O (matrix_linear_eventually_lem_124 O pa) pa.1 e _ (.inr ⟨i, rfl⟩), one_mul, O.valuation_le_one_iff] at this
end UniformPoints2.ArtinGaloisNs1172.W
