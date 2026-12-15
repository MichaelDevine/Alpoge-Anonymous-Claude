module
public import Proofs.WittSubspace.WittSubspaceNs1084MvpolyPoly1186

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190
open AbcStatement MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

theorem matrix_linear_eq_lem_226 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem artin_galois_eq_zero_lem_6 : z.val 0 = 0 := by rw [matrix_linear_eq_lem_226 z (zero_mem _)]; exact map_zero z.φ

theorem tensor_liouville_eq_zero_lem_2 : z.val 1 = 1 := by rw [matrix_linear_eq_lem_226 z (one_mem _)]; exact map_one z.φ

theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [matrix_linear_eq_lem_226 z ha, matrix_linear_eq_lem_226 z hb, matrix_linear_eq_lem_226 z (add_mem ha hb), ← map_add]; rfl

theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [matrix_linear_eq_lem_226 z ha, matrix_linear_eq_lem_226 z hb, matrix_linear_eq_lem_226 z (mul_mem ha hb), ← map_mul]; rfl

theorem artin_galois_eq_zero_lem_8 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, tensor_liouville_eq_zero_lem_2]
  | succ n ih => rw [pow_succ, pow_succ, artin_galois_mem_lem_24 z (pow_mem ha n) ha, ih]

theorem sum_mem_lem (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, artin_galois_eq_zero_lem_6]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, artin_galois_mem_lem_22 z (natCast_mem _ n) (one_mem _), ih, tensor_liouville_eq_zero_lem_2]

theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, artin_galois_eq_zero_lem_6]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, artin_galois_mem_lem_22 z (h a) (sum_mem fun i _ => h i), ih]

theorem prod_mem_lem_162 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, tensor_liouville_eq_zero_lem_2]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, artin_galois_mem_lem_24 z (h a) (prod_mem fun i _ => h i), ih]

theorem abs_ne_zero_lem {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← artin_galois_mem_lem_24 z ha ha', mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem mvpoly_poly_mem_lem_304 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_hyp_3112 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_hyp_3112 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_hyp_3112 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_hyp_3112 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_hyp_3112) = fun i => z.val (ξ i) := funext fun i => (matrix_linear_eq_lem_226 z (hξ i)).symm
  rw [matrix_linear_eq_lem_226 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : CoreArithmeticNs62 P.K F)

theorem polynomial_rings_mem_of_mvpoly_poly_lem_120 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    mvpolyPolyDef_1186 P b p ∈ z.A ∧ z.val (mvpolyPolyDef_1186 P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := mvpoly_poly_mem_lem_304 z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), artin_galois_mem_lem_24 z (hx i) (hxi b), (abs_ne_zero_lem z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [mvpolyPolyDef_1186, h2, h3]

theorem sum_eq_lem_2012 {m k N : ℕ} {f : Fin N → P.K} (C : CombinatoricsGraphNs30 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.artin_galois_eq_lem_7100 t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← sum_mem_lem z C.den, ← C.partition b,
    sum_mem_lem_4 z _ (fun t => mvpolyPolyDef_1186 P b (C.r t * C.s t)) fun t => (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi b _).2).symm

theorem sum_prod_eq_lem_164 {m k N : ℕ} {f : Fin N → P.K} (C : CombinatoricsGraphNs30 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (matrix_eq_zero_lem_168 : ∀ t a l, P.matrixDetDef_90 (C.u t a l) ∈ z.A)
    (t : Fin C.convexMeasureDef_460) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.c t i a) *
        ∏ l, z.val (P.matrixDetDef_90 (C.u t a l)) := by
  have he : f i / P.x (C.artin_galois_eq_lem_7100 t) ^ k = f i * (P.x (C.artin_galois_eq_lem_7100 t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.artin_galois_eq_lem_7100 t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (mvpolyPolyDef_1186 P (C.artin_galois_eq_lem_7100 t) (C.s t) * (f i / P.x (C.artin_galois_eq_lem_7100 t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.artin_galois_eq_lem_7100 t)) ^ k) := by
    rw [artin_galois_mem_lem_24 z (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).1 hm, (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2, he,
      artin_galois_mem_lem_24 z (hf i) (pow_mem (hxi _) k), artin_galois_eq_zero_lem_8 z (hxi _), (abs_ne_zero_lem z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, mvpolyPolyDef_1186 P (C.artin_galois_eq_lem_7100 t) (C.c t i a) * ∏ l, P.matrixDetDef_90 (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.c t i a) *
        ∏ l, z.val (P.matrixDetDef_90 (C.u t a l)) := by
    rw [sum_mem_lem_4 z _ (fun a => mvpolyPolyDef_1186 P (C.artin_galois_eq_lem_7100 t) (C.c t i a) * ∏ l, P.matrixDetDef_90 (C.u t a l))
      fun a => mul_mem (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).1 (prod_mem fun l _ => matrix_eq_zero_lem_168 t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [artin_galois_mem_lem_24 z (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).1 (prod_mem fun l _ => matrix_eq_zero_lem_168 t a l), (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2,
      prod_mem_lem_162 z _ _ fun l => matrix_eq_zero_lem_168 t a l]
  rw [← hL, ← hR, C.expand t i]

theorem mvpoly_poly_exists_lem_220 {m k N : ℕ} {f : Fin N → P.K} (C : CombinatoricsGraphNs30 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.convexMeasureDef_460) (a : Fin C.sum_eq_lem_2612) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.artin_galois_eq_lem_7100 t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have core_arithmetic_eq_lem_15176 := abs_ne_zero_lem z (hu t a l i) (hui t a l i) hu0
  refine ⟨core_arithmetic_eq_lem_15176.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [artin_galois_mem_lem_24 z (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).1 (hu t a l i), (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2,
      (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [artin_galois_mem_lem_24 z (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).1 (hui t a l i), (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2,
      (polynomial_rings_mem_of_mvpoly_poly_lem_120 P z hx hxi _ _).2, map_mul, map_pow, core_arithmetic_eq_lem_15176.1] at h
    exact h

end Cover

end Arithmetic2.V.WittSubspaceNs1084.CoreArithmeticNs190
