import Proofs.CoreArithmetic.MatrixLinearNs110CoreArithmeticEqPart3

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.MatrixLinearNs110
open Hyperbolic (Space2 convexMeasureDef_898 mvpolyPolyDef_778)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {n : ℕ}

private lemma poly_eq_of_mvpoly_lem_40 (ξ : Fin n → K) (t : K) (a : MvPolynomial (Fin n) k) :
    mvpolyPolyDef_778 ξ t (Polynomial.C a) = MvPolynomial.aeval ξ a := by
  simp [mvpolyPolyDef_778]

private lemma mvpoly_poly_eq_zero_lem_74 (ξ : Fin n → K) (t : K) :
    mvpolyPolyDef_778 ξ t (0 : Polynomial (MvPolynomial (Fin n) k)) = 0 := by
  simp [mvpolyPolyDef_778]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_220 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (p + q) = mvpolyPolyDef_778 ξ t p + mvpolyPolyDef_778 ξ t q := by
  simp [mvpolyPolyDef_778, Polynomial.eval₂_add]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_834 (ξ : Fin n → K) (t : K) (p q : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (p * q) = mvpolyPolyDef_778 ξ t p * mvpolyPolyDef_778 ξ t q := by
  simp [mvpolyPolyDef_778, Polynomial.eval₂_mul]

private lemma poly_eq_of_mvpoly_lem_16 (ξ : Fin n → K) (t : K) (p : Polynomial (MvPolynomial (Fin n) k)) :
    mvpolyPolyDef_778 ξ t (p * Polynomial.X) = mvpolyPolyDef_778 ξ t p * t := by
  simp [mvpolyPolyDef_778]

private lemma poly_deriv_eq_of_mvpoly_lem_60 (p : Polynomial (MvPolynomial (Fin n) k)) :
    Polynomial.derivative (p * Polynomial.X) = Polynomial.derivative p * Polynomial.X + p := by
  simp [Polynomial.derivative_mul]

private lemma artin_galois_mem_lem_260 (D : Derivation k K K) {S : Set K} (hS : S ⊆ R)
    (hD : ∀ s ∈ S, D s ∈ R) {s : K} (hs : s ∈ Algebra.adjoin k S) : D s ∈ R := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact hD x hx
  | algebraMap r => simp [R.zero_mem]
  | add x y _ _ ihx ihy => rw [map_add]; exact R.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact R.add_mem (R.mul_mem (Algebra.adjoin_le hS hx) ihy) (R.mul_mem (Algebra.adjoin_le hS hy) ihx)

private lemma poly_deriv_mem_of_mvpoly_lem_2 (D : Derivation k K K) (ξ : Fin n → K) (t : K)
    (hξ : ∀ a : MvPolynomial (Fin n) k, D (MvPolynomial.aeval ξ a) ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    D (mvpolyPolyDef_778 ξ t S) - mvpolyPolyDef_778 ξ t (Polynomial.derivative S) * D t ∈ R := by
  induction S using Polynomial.induction_on with
  | C a => simpa [poly_eq_of_mvpoly_lem_40, mvpoly_poly_eq_zero_lem_74] using hξ a
  | add p q hp hq =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_220, map_add, Polynomial.derivative_add, polynomial_rings_eq_of_mvpoly_poly_lem_220]
    convert R.add_mem hp hq using 1
    ring
  | monomial m a ih =>
    rw [pow_succ, ← mul_assoc, poly_eq_of_mvpoly_lem_16, poly_deriv_eq_of_mvpoly_lem_60, polynomial_rings_eq_of_mvpoly_poly_lem_220, poly_eq_of_mvpoly_lem_16,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    convert R.mul_mem ht ih using 1
    ring

private lemma artin_galois_mem_of_mvpoly_poly_lem_28 (ξ : Fin n → K) (a : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ a ∈ Algebra.adjoin k (range ξ) := by
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨a, rfl⟩

variable [Algebra k ℂ]

private lemma polynomial_rings_eq_lem_4206 (φ : PolynomialRingsNs1702 R) {s : K} (h : s ∈ R) :
    φ.val s = (show R →ₐ[k] ℂ from φ) ⟨s, h⟩ := by
  simp [PolynomialRingsNs1702.val, h]

private lemma artin_galois_mem_lem_22 (φ : PolynomialRingsNs1702 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x + y) = φ.val x + φ.val y := by
  rw [polynomial_rings_eq_lem_4206 φ hx, polynomial_rings_eq_lem_4206 φ hy, polynomial_rings_eq_lem_4206 φ (R.add_mem hx hy), ← map_add]
  rfl

private lemma artin_galois_mem_lem_24 (φ : PolynomialRingsNs1702 R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  rw [polynomial_rings_eq_lem_4206 φ hx, polynomial_rings_eq_lem_4206 φ hy, polynomial_rings_eq_lem_4206 φ (R.mul_mem hx hy), ← map_mul]
  rfl

private lemma polynomial_rings_mem_lem (φ : PolynomialRingsNs1702 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [polynomial_rings_eq_lem_4206 φ (R.algebraMap_mem c)]
  exact (show R →ₐ[k] ℂ from φ).commutes c

private lemma artin_galois_eq_zero_lem_6 (φ : PolynomialRingsNs1702 R) : φ.val (0 : K) = 0 := by
  simpa using polynomial_rings_mem_lem φ 0

private lemma tensor_liouville_eq_zero_lem_2 (φ : PolynomialRingsNs1702 R) : φ.val (1 : K) = 1 := by
  simpa using polynomial_rings_mem_lem φ 1

private def defect (D : Derivation k K K) (τ : Space2 n → PolynomialRingsNs1702 R) (ζ : Space2 n) (j : Fin n) (s : K) : ℂ :=
  fderiv ℂ (PolynomialRingsNs1702.val s ∘ τ) ζ (convexMeasureDef_898 j) - (τ ζ).val (D s)

section IsFinrankCoeffValExistsPred
variable (D : Derivation k K K) (τ : Space2 n → PolynomialRingsNs1702 R) (ζ : Space2 n) (j : Fin n)

private lemma polynomial_rings_eq_zero_lem_222 (c : k) : defect D τ ζ j (algebraMap k K c) = 0 := by
  have hf : PolynomialRingsNs1702.val (algebraMap k K c) ∘ τ = fun _ => algebraMap k ℂ c :=
    funext fun z => polynomial_rings_mem_lem (τ z) c
  simp [defect, hf, artin_galois_eq_zero_lem_6]

private lemma convex_measure_le_lem_1772 : defect D τ ζ j 0 = 0 := by
  simpa using polynomial_rings_eq_zero_lem_222 D τ ζ j 0

private lemma convex_measure_eq_lem_908 : defect D τ ζ j 1 = 0 := by
  simpa using polynomial_rings_eq_zero_lem_222 D τ ζ j 1

variable (hdiff : ∀ s ∈ R, DifferentiableAt ℂ (PolynomialRingsNs1702.val s ∘ τ) ζ) (h_le_hyp_866 : ∀ s ∈ R, D s ∈ R)
include hdiff h_le_hyp_866

private lemma sum_mem_lem_1176 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    defect D τ ζ j (x + y) = defect D τ ζ j x + defect D τ ζ j y := by
  have hf : PolynomialRingsNs1702.val (x + y) ∘ τ = PolynomialRingsNs1702.val x ∘ τ + PolynomialRingsNs1702.val y ∘ τ :=
    funext fun z => artin_galois_mem_lem_22 (τ z) hx hy
  simp only [defect]
  rw [hf, fderiv_add (hdiff x hx) (hdiff y hy), map_add, artin_galois_mem_lem_22 _ (h_le_hyp_866 x hx) (h_le_hyp_866 y hy)]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma val_lt_lem_180 {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    defect D τ ζ j (x * y) = (τ ζ).val x * defect D τ ζ j y + (τ ζ).val y * defect D τ ζ j x := by
  have hf : PolynomialRingsNs1702.val (x * y) ∘ τ = (PolynomialRingsNs1702.val x ∘ τ) * (PolynomialRingsNs1702.val y ∘ τ) :=
    funext fun z => artin_galois_mem_lem_24 (τ z) hx hy
  simp only [defect]
  rw [hf, fderiv_mul (hdiff x hx) (hdiff y hy), Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    artin_galois_mem_lem_22 _ (R.mul_mem hx (h_le_hyp_866 y hy)) (R.mul_mem hy (h_le_hyp_866 x hx)), artin_galois_mem_lem_24 _ hx (h_le_hyp_866 y hy),
    artin_galois_mem_lem_24 _ hy (h_le_hyp_866 x hx)]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply]
  ring

private lemma polynomial_rings_eq_zero_lem_402 {S : Set K} (hS : S ⊆ R) (h : ∀ s ∈ S, defect D τ ζ j s = 0)
    {s : K} (hs : s ∈ Algebra.adjoin k S) : defect D τ ζ j s = 0 := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact polynomial_rings_eq_zero_lem_222 D τ ζ j r
  | add x y hx hy ihx ihy =>
    rw [sum_mem_lem_1176 D τ ζ j hdiff h_le_hyp_866 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy, add_zero]
  | mul x y hx hy ihx ihy =>
    rw [val_lt_lem_180 D τ ζ j hdiff h_le_hyp_866 (Algebra.adjoin_le hS hx) (Algebra.adjoin_le hS hy), ihx, ihy]
    ring

private lemma poly_deriv_eq_of_mvpoly_lem_46 (ξ : Fin n → K) (t : K) (hξ : ∀ a : MvPolynomial (Fin n) k, defect D τ ζ j (MvPolynomial.aeval ξ a) = 0)
    (zmodDef_48 : ∀ S : Polynomial (MvPolynomial (Fin n) k), mvpolyPolyDef_778 ξ t S ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) :
    defect D τ ζ j (mvpolyPolyDef_778 ξ t S) = (τ ζ).val (mvpolyPolyDef_778 ξ t (Polynomial.derivative S)) * defect D τ ζ j t := by
  induction S using Polynomial.induction_on with
  | C a => simp [poly_eq_of_mvpoly_lem_40, mvpoly_poly_eq_zero_lem_74, hξ, artin_galois_eq_zero_lem_6]
  | add p q hp hq =>
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_220, sum_mem_lem_1176 D τ ζ j hdiff h_le_hyp_866 (zmodDef_48 p) (zmodDef_48 q), hp, hq, Polynomial.derivative_add,
      polynomial_rings_eq_of_mvpoly_poly_lem_220, artin_galois_mem_lem_22 _ (zmodDef_48 _) (zmodDef_48 _)]
    ring
  | monomial m a ih =>
    have hp := zmodDef_48 (Polynomial.C a * Polynomial.X ^ m)
    rw [pow_succ, ← mul_assoc, poly_eq_of_mvpoly_lem_16, val_lt_lem_180 D τ ζ j hdiff h_le_hyp_866 hp ht, ih, poly_deriv_eq_of_mvpoly_lem_60,
      polynomial_rings_eq_of_mvpoly_poly_lem_220, poly_eq_of_mvpoly_lem_16, artin_galois_mem_lem_22 _ (R.mul_mem (zmodDef_48 _) ht) hp, artin_galois_mem_lem_24 _ (zmodDef_48 _) ht]
    ring

end IsFinrankCoeffValExistsPred

theorem polynomial_rings_eq_lem_5818 : IsCoreArithmeticEqPred728 := by
  intro h_step_hyp_14516 h_step_hyp_32066 k K _ _ _ _ n ξ t Δ Z IsConvexMeasureExistsPred82 D hD
  obtain ⟨-, -, hδ, zmodDef_48, -⟩ := h_step_hyp_14516 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  obtain ⟨-, -, absDef_164⟩ := h_step_hyp_32066 k K n ξ t Δ Z IsConvexMeasureExistsPred82
  obtain ⟨-, ⟨P, -, ⟨a, b, hab⟩, hdvd⟩, -⟩ := IsConvexMeasureExistsPred82
  set δ := MvPolynomial.aeval ξ Δ with h_step_hyp_59250
  have zmodDef_48 : ∀ S, mvpolyPolyDef_778 ξ t S ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := fun S => (zmodDef_48 S).1
  have ht : t ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)
  have hinv : δ⁻¹ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))
  have hrange : range ξ ⊆ mvpolyPolyMvpolyDef_406 ξ t Δ := fun _ hx =>
    Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ hx))
  have hgen : insert t (insert δ⁻¹ (range ξ)) ⊆ mvpolyPolyMvpolyDef_406 ξ t Δ := Algebra.subset_adjoin
  have hP0 : mvpolyPolyDef_778 ξ t P = 0 := (hdvd P).2 dvd_rfl
  have h_step_hyp_22856 : mvpolyPolyDef_778 ξ t b * mvpolyPolyDef_778 ξ t (Polynomial.derivative P) = δ := by
    have := congrArg (mvpolyPolyDef_778 ξ t) hab
    rwa [polynomial_rings_eq_of_mvpoly_poly_lem_220, polynomial_rings_eq_of_mvpoly_poly_lem_834, polynomial_rings_eq_of_mvpoly_poly_lem_834, hP0, mul_zero, zero_add, poly_eq_of_mvpoly_lem_40] at this
  have h_step_hyp_6860 : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
  have hunit : mvpolyPolyDef_778 ξ t (Polynomial.derivative P) * (mvpolyPolyDef_778 ξ t b * δ⁻¹) = 1 := by
    rw [← h_step_hyp_6860, ← h_step_hyp_22856]
    ring
  have h_le_hyp_866 : ∀ j, ∀ s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ, D j s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := by
    intro j
    have h_ne_zero_hyp_490 : ∀ a, D j (MvPolynomial.aeval ξ a) ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := fun a =>
      artin_galois_mem_lem_260 (D j) hrange
        (by rintro _ ⟨i, rfl⟩; rw [hD]; split_ifs <;> simp)
        (artin_galois_mem_of_mvpoly_poly_lem_28 ξ a)
    have h_step_hyp_24056 : D j t ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := by
      have h := poly_deriv_mem_of_mvpoly_lem_2 (D j) ξ t h_ne_zero_hyp_490 ht P
      rw [hP0, map_zero, zero_sub] at h
      have he : D j t = -(-(mvpolyPolyDef_778 ξ t (Polynomial.derivative P) * D j t) * (mvpolyPolyDef_778 ξ t b * δ⁻¹)) := by
        linear_combination (-(D j t)) * hunit
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ h (Subalgebra.mul_mem _ (zmodDef_48 b) hinv))
    have h_mem_hyp_990 : D j δ⁻¹ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := by
      have h := congrArg (D j) h_step_hyp_6860
      rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
      have he : D j δ⁻¹ = -(δ⁻¹ * δ⁻¹ * D j δ) := by
        linear_combination δ⁻¹ * h - D j δ⁻¹ * h_step_hyp_6860
      rw [he]
      exact Subalgebra.neg_mem _ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ hinv hinv) (h_ne_zero_hyp_490 Δ))
    intro s hs
    refine artin_galois_mem_lem_260 (D j) hgen ?_ hs
    rintro _ (rfl | rfl | ⟨i, rfl⟩)
    · exact h_step_hyp_24056
    · exact h_mem_hyp_990
    · simpa using h_ne_zero_hyp_490 (MvPolynomial.X i)
  intro s hs j
  refine ⟨h_le_hyp_866 j s hs, fun O τ hτ ζ hζ => ?_⟩
  have hdiff : ∀ s ∈ mvpolyPolyMvpolyDef_406 ξ t Δ, DifferentiableAt ℂ (PolynomialRingsNs1702.val s ∘ τ) ζ := fun s hs =>
    ((absDef_164 s hs).1 O τ hτ).differentiableAt (hτ.1.mem_nhds hζ)
  have hξ : ∀ i, defect (D j) τ ζ j (ξ i) = 0 := by
    intro i
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : PolynomialRingsNs1702.val (ξ i) ∘ τ =ᶠ[𝓝 ζ] fun z : Space2 n => z i := by
      filter_upwards [hτ.1.mem_nhds hζ] with z hz
      exact congrFun (hτ.2.2 z hz).2 i
    have h_step_hyp_27034 : (fun z : Space2 n => z i) = ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i) :=
      rfl
    simp only [defect]
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, h_step_hyp_27034, ContinuousLinearMap.fderiv, hD]
    split_ifs with h
    · subst h; simp [convexMeasureDef_898, tensor_liouville_eq_zero_lem_2]
    · simp [convexMeasureDef_898, h, artin_galois_eq_zero_lem_6]
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ a, defect (D j) τ ζ j (MvPolynomial.aeval ξ a) = 0 := fun a =>
    polynomial_rings_eq_zero_lem_402 (D j) τ ζ j hdiff (h_le_hyp_866 j) hrange (by rintro _ ⟨i, rfl⟩; exact hξ i)
      (artin_galois_mem_of_mvpoly_poly_lem_28 ξ a)
  have h_step_hyp_36054 : (τ ζ).val (mvpolyPolyDef_778 ξ t (Polynomial.derivative P)) ≠ 0 := by
    intro h0
    have := congrArg (τ ζ).val hunit
    rw [artin_galois_mem_lem_24 _ (zmodDef_48 _) (Subalgebra.mul_mem _ (zmodDef_48 b) hinv), h0, zero_mul, tensor_liouville_eq_zero_lem_2] at this
    exact zero_ne_one this
  have hdt : defect (D j) τ ζ j t = 0 := by
    have h := poly_deriv_eq_of_mvpoly_lem_46 (D j) τ ζ j hdiff (h_le_hyp_866 j) ξ t matrix_linear_eq_of_mvpoly_poly_lem_444 zmodDef_48 ht P
    rw [hP0, convex_measure_le_lem_1772 (D j) τ ζ j] at h
    exact (mul_eq_zero.1 h.symm).resolve_left h_step_hyp_36054
  have h_step_hyp_11768 : defect (D j) τ ζ j δ⁻¹ = 0 := by
    have h_le_hyp_14022 : δ ∈ mvpolyPolyMvpolyDef_406 ξ t Δ := Algebra.adjoin_le hrange (artin_galois_mem_of_mvpoly_poly_lem_28 ξ Δ)
    have h := val_lt_lem_180 (D j) τ ζ j hdiff (h_le_hyp_866 j) h_le_hyp_14022 hinv
    rw [h_step_hyp_6860, convex_measure_eq_lem_908 (D j) τ ζ j, matrix_linear_eq_of_mvpoly_poly_lem_444 Δ, mul_zero, add_zero] at h
    have h_ne_zero_hyp_1180 : (τ ζ).val δ ≠ 0 := by
      intro h0
      have := congrArg (τ ζ).val h_step_hyp_6860
      rw [artin_galois_mem_lem_24 _ h_le_hyp_14022 hinv, h0, zero_mul, tensor_liouville_eq_zero_lem_2] at this
      exact zero_ne_one this
    exact (mul_eq_zero.1 h.symm).resolve_left h_ne_zero_hyp_1180
  have core_arithmetic_eq_lem_7230 := polynomial_rings_eq_zero_lem_402 (D j) τ ζ j hdiff (h_le_hyp_866 j) hgen
    (by rintro _ (rfl | rfl | ⟨i, rfl⟩); exacts [hdt, h_step_hyp_11768, hξ i]) hs
  exact sub_eq_zero.1 core_arithmetic_eq_lem_7230

end Arithmetic2.MilnorWood.MatrixLinearNs110
