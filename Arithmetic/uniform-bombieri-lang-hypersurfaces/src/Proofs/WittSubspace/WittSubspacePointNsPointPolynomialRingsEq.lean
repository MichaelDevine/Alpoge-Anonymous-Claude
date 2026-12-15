import Proofs.CoreArithmetic.WittSubspaceNs904PolynomialRingsNs2308

open MvPolynomial Arithmetic2.V Arithmetic2.V.SchemeSetting NumberField Module

namespace Arithmetic2.WittSubspaceNs904.WittSubspacePointNs

section Point

variable {K F : Type} [Field K] [Field F]

theorem polynomial_rings_eq_lem_4206 (z : CoreArithmeticNs62 K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

theorem artin_galois_mem_lem_22 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem artin_galois_mem_lem_24 (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy, polynomial_rings_eq_lem_4206 z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem tensor_liouville_eq_zero_lem_2 (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem coeff_mem_lem (z : CoreArithmeticNs62 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have core_arithmetic_eq_lem_15176 := hk a
    simp only [CoreArithmeticNs62.val, h, ↓reduceDIte] at core_arithmetic_eq_lem_15176
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp core_arithmetic_eq_lem_15176.symm)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_264 {σ : Type} (z : CoreArithmeticNs62 K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨coeff_mem_lem z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [artin_galois_mem_lem_22 z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [artin_galois_mem_lem_24 z hP.1 (hx i), hP.2]⟩

end Point

theorem matrix_linear_eq_lem_5798 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ArtinGaloisNs80 k K} (Δ : PolynomialRingsNs1372 Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem witt_subspace_iff_of_fin_place_lem_4 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.IsIdealNormIdealFinPlaceExistsPred (r • y) w ↔ Δ.IsIdealNormIdealFinPlaceExistsPred y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [matrix_linear_eq_lem_5798 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [PolynomialRingsNs1372.IsIdealNormIdealFinPlaceExistsPred, key]

theorem witt_subspace_eq_lem_2548 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.primeSpectrumIdealNormIdealDef_4 (r • y) = Δ.primeSpectrumIdealNormIdealDef_4 y := by
  unfold PolynomialRingsNs1372.primeSpectrumIdealNormIdealDef_4
  congr 1
  funext w
  rw [witt_subspace_iff_of_fin_place_lem_4 Δ y hr w]

theorem log_le_lem_406 (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.primeSpectrumIdealNormIdealDef_4 y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end Arithmetic2.WittSubspaceNs904.WittSubspacePointNs

namespace Arithmetic2.WittSubspaceNs904

open WittSubspacePointNs

theorem witt_subspace_eq_zero_lem_36 : IsCoreArithmeticEqPred920 := by
  intro hap h_step_hyp_24802 k K _ _ _ _ Y Δ p m e τ f q c h_step_hyp_26934 hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (log_le_lem_406 Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f h_step_hyp_26934 ε hε
  obtain ⟨G, g, h_step_hyp_59874, h_nonempty_hyp_28, hG⟩ := h_step_hyp_24802 k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, h_step_hyp_59874, h_nonempty_hyp_28, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy h_mem_hyp_4320 => ?_⟩
  obtain ⟨z, h_eq_hyp_6356, matrix_linear_eq_lem_8390, hzx⟩ := hG F y hy h_mem_hyp_4320
  have h_step_hyp_61688 : c ∈ z.A := h_eq_hyp_6356 c (by simp)
  have h_mem_hyp_1484 : c⁻¹ ∈ z.A := h_eq_hyp_6356 _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => h_eq_hyp_6356 _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have h_step_hyp_19990 : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [h_step_hyp_19990, h0, zero_smul]
  have deriv_card_coeff_prop_lem : z.val c ≠ 0 := by
    intro h
    have core_arithmetic_eq_lem_15176 := artin_galois_mem_lem_24 z h_step_hyp_61688 h_mem_hyp_1484
    rw [mul_inv_cancel₀ hc, tensor_liouville_eq_zero_lem_2, h, zero_mul] at core_arithmetic_eq_lem_15176
    exact one_ne_zero core_arithmetic_eq_lem_15176
  have h_step_hyp_36240 : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [h_step_hyp_19990, matrix_linear_eq_lem_5798 (hq i).1, ← (polynomial_rings_mem_of_mvpoly_poly_lem_264 z matrix_linear_eq_lem_8390 Y.x hxA (q i)).2, (hq i).2,
      artin_galois_mem_lem_24 z h_step_hyp_61688 (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h_step_hyp_36240, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) deriv_card_coeff_prop_lem), h_step_hyp_19990,
    witt_subspace_eq_lem_2548 Δ _ matrix_linear_exists_lem_1318]
  exact hC F hd z (fun a ha => h_eq_hyp_6356 a (by simp [ha])) matrix_linear_eq_lem_8390

end Arithmetic2.WittSubspaceNs904
