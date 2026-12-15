module
public import Proofs.WittSubspace.LogCotangentSchemesCurvesNs168
public import Proofs.WittSubspace.PolynomialRingsNs1850FinPlaceNe
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs620
open NumberField Height Module MvPolynomial

variable {k : Type} [Field k] {r : ℕ} {h_step_hyp_20042 : Type} {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k}

theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

section val
variable {K F : Type} [Field K] [Field F] (z : Arithmetic2.V.CoreArithmeticNs62 K F)

theorem artin_galois_mem_lem_22 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y + y') = z.val y + z.val y' := by
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos hy, dif_pos hy', dif_pos (z.A.add_mem hy hy')]
  rw [← map_add]
  rfl

theorem artin_galois_mem_lem_24 {y y' : K} (hy : y ∈ z.A) (hy' : y' ∈ z.A) : z.val (y * y') = z.val y * z.val y' := by
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos hy, dif_pos hy', dif_pos (z.A.mul_mem hy hy')]
  rw [← map_mul]
  rfl

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by
  simp only [Arithmetic2.V.CoreArithmeticNs62.val, dif_pos z.A.one_mem]
  exact map_one z.φ

theorem abs_ne_zero_lem {y : K} (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  have h1 : z.val y * z.val y⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z hy hy', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
  exact eq_inv_of_mul_eq_one_right h1

theorem mvpoly_poly_mem_lem_304 [Algebra k K] [Algebra k F]
    (hk : ∀ c : k, algebraMap k K c ∈ z.A ∧ z.val (algebraMap k K c) = algebraMap k F c)
    {n : Type} (y : n → K) (hy : ∀ l, y l ∈ z.A) (p : MvPolynomial n k) :
    aeval y p ∈ z.A ∧ z.val (aeval y p) = aeval (fun l => z.val (y l)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa [aeval_C] using hk c
  | add p p' hp hp' =>
    refine ⟨by rw [map_add]; exact z.A.add_mem hp.1 hp'.1, ?_⟩
    rw [map_add, map_add, artin_galois_mem_lem_22 z hp.1 hp'.1, hp.2, hp'.2]
  | mul_X p l hp =>
    refine ⟨by rw [map_mul, aeval_X]; exact z.A.mul_mem hp.1 (hy l), ?_⟩
    rw [map_mul, map_mul, aeval_X, aeval_X, artin_galois_mem_lem_24 z hp.1 (hy l), hp.2]

theorem artin_galois_mem_of_mvpoly_poly_lem_126 {n : Type} [Algebra k K] (ξ : n → K) (hA : ∀ p : MvPolynomial n k, aeval ξ p ∈ z.A)
    {q a : MvPolynomial n k} (hq : (aeval ξ q)⁻¹ ∈ z.A) (matrix_det_le_of_cont_lem : a ∣ q) (h0 : aeval ξ q ≠ 0) :
    (aeval ξ a)⁻¹ ∈ z.A := by
  obtain ⟨c, rfl⟩ := matrix_det_le_of_cont_lem
  have hc : aeval ξ c ≠ 0 := fun h => h0 (by rw [map_mul, h, mul_zero])
  have : (aeval ξ a)⁻¹ = aeval ξ c * (aeval ξ (a * c))⁻¹ := by
    rw [map_mul, mul_inv, mul_left_comm, mul_inv_cancel₀ hc, mul_one]
  rw [this]
  exact z.A.mul_mem (hA c) hq

end val

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_42 (ω : PolynomialRingsNs1216 ρ) (hρ : Homogeneous2 ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hg : ω.IsMvpolyPolyEqZeroPred o ξ) {F : Type} [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (hz : ∀ i, aeval z (ρ i) = 0) (h_coeff_ne_hyp : z o ≠ 0) (p : MvPolynomial (Fin (r + 1)) k)
    (hp : aeval ξ p = 0) : aeval (fun l => z l / z o) p = 0 := by
  classical
  have hx : (fun l => z l / z o) = (z o)⁻¹ • z := by
    funext l
    simp [div_eq_inv_mul]
  have hxo : (fun l => z l / z o) o = 1 := div_self h_coeff_ne_hyp
  have h_lt_hyp_2280 : ∀ i, aeval (fun l => z l / z o) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hz i, mul_zero]
  obtain ⟨P, hP⟩ := PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_lt_hyp_2280 ⟨o, hg.1.1, by rw [hxo]; exact one_ne_zero⟩
  obtain ⟨p', hp', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 p o p.totalDegree le_rfl
  have h1 : aeval ξ p' = 0 := by rw [matrix_linear_eq_of_mvpoly_poly_lem_12 K ξ hg.1.2.1, hp]
  have h2 := hg.2.2 F P p' p.totalDegree hp' h1
  have h3 := (PolynomialRingsNs1216.CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 (σ := fun _ : Unit => p') (fun _ => ⟨_, hp'⟩) hP).1 (fun _ => h2) ()
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12 F _ hxo]
  exact h3

theorem core_arithmetic_ne_zero_lem_692 {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (hξ : IntermediateField.adjoin k (Set.range ξ) = ⊤) (h_step_hyp_59752 : ξ o = 1) (g : K) :
    ∃ (Q P : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Q.IsHomogeneous m ∧ aeval ξ Q ≠ 0 ∧
      g * aeval ξ Q = aeval ξ P := by
  have hg : g ∈ IntermediateField.adjoin k (Set.range ξ) := by
    rw [hξ]
    exact IntermediateField.mem_top
  obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_range_iff k ξ g).1 hg
  by_cases hQ : aeval ξ Q = 0
  · exact ⟨1, 0, 0, isHomogeneous_one _ _, by simp, by simp [hPQ, hQ]⟩
  · obtain ⟨Q', hQ', matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := mvpoly_poly_eq_lem_2184 Q o Q.totalDegree le_rfl
    refine ⟨Q', P, Q.totalDegree, hQ', by rwa [matrix_linear_eq_of_mvpoly_poly_lem_12 K ξ h_step_hyp_59752], ?_⟩
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12 K ξ h_step_hyp_59752, hPQ, div_mul_cancel₀ _ hQ]

theorem artin_galois_eq_lem_3098 (ω : PolynomialRingsNs1216 ρ) {F : Type} [Field F] [NumberField F] (z : Fin (r + 1) → F) {c : F}
    (hc : c ≠ 0) : ω.IsPrimeSpectrumIdealNormIdealExistsPred14 (c • z) = ω.IsPrimeSpectrumIdealNormIdealExistsPred14 z := by
  classical
  rw [PolynomialRingsNs1850.fin_place_ideal_norm_exists_of_sum_lem_2, PolynomialRingsNs1850.fin_place_ideal_norm_exists_of_sum_lem_2]
  refine finsum_congr fun w => ?_
  have hw : 0 < w c := (FinitePlace.pos_iff).2 hc
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, mul_lt_mul_iff_of_pos_left hw]

theorem artin_galois_eq_lem_5792 [CharZero k] (ω : PolynomialRingsNs1216 ρ) {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.SchemesCurvesNs168 o ξ) : (Φ.n : Cardinal) = Algebra.trdeg k K := by
  obtain ⟨t, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (E := k) (C := K) (K := K) Φ.adjoin
  obtain ⟨b, -⟩ := MatrixLinearNs1930.schemes_curves_eq_of_deriv_lem_2 (K := K) hy
  have h1 : Φ.n = t := by
    have := (Module.finrank_eq_card_basis Φ.D).symm.trans (Module.finrank_eq_card_basis b)
    simpa using this
  rw [h1, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem artin_galois_prop_of_mvpoly_poly_lem_34 [CharZero k] (ω : PolynomialRingsNs1216 ρ) (hρ : Homogeneous2 ρ) {K : Type} [Field K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.IsAbelianHeightsEqZeroPred8 o ξ) (Φ : ω.SchemesCurvesNs168 o ξ) {ι' : Type}
    {σ : ι' → MvPolynomial (Fin (r + 1)) k} (h_step_hyp_55714 : ω.MvpolyPolyStruct128 K σ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅)
    (h_mem_hyp_2296 : ξ b ≠ 0) (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L)
    (hx : PolynomialRingsNs808 k (fun l => ξ l / ξ b) x) (hσ : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n := by
  have core_arithmetic_prop_lem_2620 : ω.IsAbelianHeightsEqZeroPred8 b x := by
    refine ⟨hb, ?_, fun i => ?_⟩
    · have := hx (X b - 1) (by simp [h_mem_hyp_2296])
      simpa [sub_eq_zero] using this
    · obtain ⟨e, he⟩ := hρ i
      apply hx
      have : (fun l => ξ l / ξ b) = (ξ b)⁻¹ • ξ := by
        funext l
        simp [div_eq_inv_mul]
      rw [this, polynomial_rings_eq_of_mvpoly_poly_lem_662 he, hξ.2.2 i, mul_zero]
  rw [artin_galois_eq_lem_5792 ω Φ]
  exact h_step_hyp_55714 L b x core_arithmetic_prop_lem_2620 hσ

end Corollaries.LogCotangent.WittSubspaceNs620
