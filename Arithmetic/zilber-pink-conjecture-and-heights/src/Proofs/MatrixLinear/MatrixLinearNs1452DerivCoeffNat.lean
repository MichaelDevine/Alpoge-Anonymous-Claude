import Proofs.MatrixLinear.MatrixLinearNs1452Std
import Proofs.MatrixLinear.LMvpolyPolyCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]

theorem deriv_coeff_nat_deg_eq_lem_10 (i : Fin n) : ad H.L R (Pi.single i 1) = (H.L.c i).map (Int.cast : ℤ → R) := by simp [ad, Pi.single_apply]
theorem matrix_linear_eq_lem_11628 (y : IsPolynomialRingsEqPred490 n R) : ad H.L R y = ∑ i, y i • ad H.L R (Pi.single i 1) := by simp only [deriv_coeff_nat_deg_eq_lem_10]; rfl
theorem polynomial_rings_prop_lem_102 {g : CoreArithmeticNs1920 n R} (h : ∀ i, g * ad H.L R (Pi.single i 1) = ad H.L R (g *ᵥ Pi.single i 1) * g) : MatrixLinearNs2814 H.L g := fun y => by
  conv_rhs => rw [pi_eq_sum_univ' y, mulVec_sum, sum_mem_lem_2116, Finset.sum_mul]
  rw [matrix_linear_eq_lem_11628, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mulVec_smul, matrix_linear_eq_zero_lem_1314, mul_smul_comm, smul_mul_assoc, h]
variable (H R) in
structure ArtinGaloisNs636 : Prop where
  two : IsUnit (2 : R)
  three : IsUnit (3 : R)
  matrix_linear_mem_lem_2370 : IsUnit (matrix_linear_mem_lem_2370 H.L R).det
  convexMeasureDef_696 : ∀ i, H.wt i ≠ 0 → ad H.L R (Pi.single i 1) ^ 3 = 0
theorem ArtinGaloisNs636.inj (γ : ArtinGaloisNs636 H R) {y : IsPolynomialRingsEqPred490 n R} (h : ad H.L R y = 0) : y = 0 :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) (funext fun i => by
    rw [mulVec_zero, ← single_one_dotProduct i (_ *ᵥ _), matrix_linear_eq_lem_12614, h, mul_zero, trace_zero]; rfl)
theorem ArtinGaloisNs636.tot_deg_ne_zero_lem_2 (γ : ArtinGaloisNs636 H R) {δ : CoreArithmeticNs1920 n R} (d : ∀ i, ad H.L R (δ *ᵥ Pi.single i 1) = δ * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * δ) :
    ∃ y, δ = ad H.L R y := by
  obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) fun j => (ad H.L R (Pi.single j 1) * δ).trace
  have h1 : ∀ w, (ad H.L R w * (δ - ad H.L R y)).trace = 0 := fun w => by
    rw [mul_sub, trace_sub, ← matrix_linear_eq_lem_12614, hy, matrix_linear_eq_lem_11628, Finset.sum_mul, trace_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, smul_eq_mul]
  refine ⟨y, sub_eq_zero.1 (Matrix.ext fun a i => ?_)⟩
  have : (δ - ad H.L R y) *ᵥ Pi.single i 1 = 0 :=
    mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.matrix_linear_mem_lem_2370) (funext fun j => by
      have := h1 (ad H.L R (Pi.single i 1) *ᵥ Pi.single j 1)
      rw [matrix_linear_eq_lem_4996, sub_mul, trace_sub, mul_assoc, trace_mul_comm, mul_assoc, mul_assoc, ← trace_sub, ← mul_sub] at this
      rw [mulVec_zero, ← single_one_dotProduct j (_ *ᵥ _), matrix_linear_eq_lem_12614, sub_mulVec, matrix_linear_eq_lem_7996, d, matrix_linear_eq_lem_4996, Pi.zero_apply, ← this]
      congr 2; noncomm_ring)
  simpa using congrFun this a

theorem ArtinGaloisNs636.coeff_abs_exists_lem_6 (γ : ArtinGaloisNs636 H R) {i} (hi : H.wt i ≠ 0) (a b : R) : x H i a * x H i b = x H i (a + b) := by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.convexMeasureDef_696 i hi
  have combinatoricsGraphDef_634 : ad H.L R (Pi.single i 1) ^ 4 = 0 := by rw [pow_succ, c, zero_mul]
  simp only [x, mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, ← pow_two, ← pow_succ, ← pow_succ', ← pow_mul]
  norm_num only
  rw [c, combinatoricsGraphDef_634]
  match_scalars <;> first | ring1 | linear_combination (-a * b) * h
theorem matrix_linear_ne_zero_lem_14 (i) : x H i (0 : R) = 1 := by simp [x]
theorem ArtinGaloisNs636.matrix_linear_eq_lem_4884 (γ : ArtinGaloisNs636 H R) {i} (hi : H.wt i ≠ 0) (a : R) : MatrixLinearNs2814 H.L (x H i a) := fun y => by
  have h := Ring.mul_inverse_cancel _ γ.two
  have c := γ.convexMeasureDef_696 i hi
  have c1 := congrArg (fun M => ad H.L R (M *ᵥ y)) c
  simp only [pow_succ, pow_zero, one_mul, ← mulVec_mulVec, matrix_linear_eq_lem_4996, zero_mulVec, sum_eq_zero_lem_176] at c c1
  simp only [x, add_mulVec, smul_mulVec, one_mulVec, pow_two (ad H.L R (Pi.single i 1)), ← mulVec_mulVec, matrix_linear_eq_lem_7480, matrix_linear_eq_zero_lem_1314, matrix_linear_eq_lem_4996]
  generalize ad H.L R (Pi.single i 1) = D at *
  generalize ad H.L R y = Y at *
  have c0 : ∀ M, D * (D * (D * M)) = 0 := fun M => by rw [← mul_assoc, ← mul_assoc, c, zero_mul]
  rw [mul_assoc] at c
  have c2 : D * (D * (Y * D)) = D * (Y * (D * D)) := γ.three.smul_left_cancel.1 (by
    simp only [mul_sub, sub_mul, mul_assoc, c, c0, mul_zero] at c1
    linear_combination (norm := module) -c1)
  have matrix_linear_eq_lem_12938 : D * (D * (Y * (D * D))) = 0 := by rw [← c2, c0]
  simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, mul_assoc, c, c0, c2, matrix_linear_eq_lem_12938,
    mul_zero]
  match_scalars <;> first | ring1 | linear_combination (a ^ 2) * h | linear_combination (-a ^ 2) * h

variable (H R) in
def PolynomialRingsNs1658 (S : Set (Fin l → ℤ)) : Submodule R (CoreArithmeticNs1920 n R) where
  carrier := {M | ∀ i j, H.wt i - H.wt j ∉ S → M i j = 0}
  add_mem' := fun a b i j h => by rw [Matrix.add_apply, a i j h, b i j h, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c _ a i j h => by rw [Matrix.smul_apply, a i j h, smul_zero]
variable {S S' S'' : Set (Fin l → ℤ)} {M M' g : CoreArithmeticNs1920 n R}
theorem mono_le_lem_8 (h : M ∈ PolynomialRingsNs1658 H R S) (k : ∀ v ∈ S, v ∈ S') : M ∈ PolynomialRingsNs1658 H R S' := fun i j a => h i j fun b => a (k _ b)
theorem matrix_abs_lt_lem_56 (h : M ∈ PolynomialRingsNs1658 H R S) (h' : M' ∈ PolynomialRingsNs1658 H R S') (k : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : M * M' ∈ PolynomialRingsNs1658 H R S'' :=
  fun i j a => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun m _ => by
    by_cases b : H.wt i - H.wt m ∈ S
    · rw [h' m j fun c => a (sub_add_sub_cancel (H.wt i) _ _ ▸ k _ b _ c), mul_zero]
    · rw [h i m b, zero_mul]
theorem matrix_linear_eq_zero_lem_1540 {i} (h : H.wt i ∈ S) : ad H.L R (Pi.single i 1) ∈ PolynomialRingsNs1658 H R S := fun a b c => by
  rw [deriv_coeff_nat_deg_eq_lem_10, map_apply, show H.L.c i a b = 0 from by_contra fun e => c (by rwa [H.matrixLinearDef_1292 _ _ _ e, add_sub_cancel_right]),
    Int.cast_zero]
theorem submodule_eq_zero_lem_20 {y : IsPolynomialRingsEqPred490 n R} (h : ∀ i, H.wt i ∉ S → y i = 0) : ad H.L R y ∈ PolynomialRingsNs1658 H R S := matrix_linear_eq_lem_11628 y ▸ sum_mem fun i _ => by
  by_cases b : H.wt i ∈ S
  · exact Submodule.smul_mem _ _ (matrix_linear_eq_zero_lem_1540 b)
  · rw [h i b, zero_smul]; exact zero_mem _
theorem convex_measure_le_lem_3750 (h : M ∈ PolynomialRingsNs1658 H R S) (h' : M ∈ PolynomialRingsNs1658 H R S') (k : ∀ v ∈ S, v ∉ S') : M = 0 := Matrix.ext fun i j =>
  (em _).elim (fun a => h' i j (k _ a)) (h i j)
theorem ArtinGaloisNs636.coreArithmeticDef_100 (γ : ArtinGaloisNs636 H R) {y : IsPolynomialRingsEqPred490 n R} (h : ad H.L R y ∈ PolynomialRingsNs1658 H R S) {i} (hi : H.wt i ∉ S) : y i = 0 := by
  classical
  have := γ.inj (y := y - fun i => if H.wt i ∈ S then y i else 0) (convex_measure_le_lem_3750 (S := S) (S' := Sᶜ)
    (matrix_linear_eq_lem_7996 y _ ▸ sub_mem h (submodule_eq_zero_lem_20 fun i a => if_neg a)) (submodule_eq_zero_lem_20 fun i a => by simp [not_not.1 a]) fun _ => not_not.2)
  simpa [hi] using congrFun this i

def convex_measure_le_lem_54 (S : Set (Fin l → ℤ)) (ν : Fin l → ℤ) (k : ℕ) : Set (Fin l → ℤ) := {v | v ∈ S ∧ (k : ℤ) < v ⬝ᵥ ν}
variable {ν : Fin l → ℤ} {k : ℕ}
theorem matrix_linear_exists_lem_836 (γ : ArtinGaloisNs636 H R) (h : MatrixLinearNs2814 H.L (1 + M)) (hM : M ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 S ν k)) :
    ∃ y, ad H.L R y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 S ν k) ∧ M - ad H.L R y ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 S ν (k + 1)) := by
  obtain ⟨D, Q, rfl, d0, d1, q⟩ : ∃ D Q, M = D + Q ∧ D ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 S ν k) ∧ D ∈ PolynomialRingsNs1658 H R {v | v ⬝ᵥ ν = k + 1} ∧
      Q ∈ PolynomialRingsNs1658 H R (convex_measure_le_lem_54 S ν (k + 1)) :=
    ⟨of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then M i j else 0,
      of fun i j => if (H.wt i - H.wt j) ⬝ᵥ ν = k + 1 then 0 else M i j, by ext i j; simp only [Matrix.add_apply, of_apply]; split_ifs <;> simp,
      fun i j a => by simp [hM i j a], fun i j a => if_neg a, fun i j a => by
        rw [of_apply]; split_ifs with b
        exacts [rfl, hM i j fun c => a ⟨c.1, by have := c.2; push_cast; omega⟩]⟩
  obtain ⟨y, rfl⟩ := γ.tot_deg_ne_zero_lem_2 (δ := D) fun i => sub_eq_zero.1 (by
    have e := matrix_linear_eq_zero_lem_1540 (H := H) (R := R) (S := {H.wt i}) rfl
    have col : ∀ {P : CoreArithmeticNs1920 n R} {T : Set (Fin l → ℤ)}, P ∈ PolynomialRingsNs1658 H R T → ad H.L R (P *ᵥ Pi.single i 1) ∈ PolynomialRingsNs1658 H R {v | v - H.wt i ∈ T} :=
      fun p => submodule_eq_zero_lem_20 fun j a => by simpa using p j i a
    refine convex_measure_le_lem_3750 (S := {v | (v - H.wt i) ⬝ᵥ ν = k + 1}) (S' := {v | (k + 1 : ℤ) < (v - H.wt i) ⬝ᵥ ν})
      (sub_mem (col d1) (sub_mem (matrix_abs_lt_lem_56 d1 e ?_) (matrix_abs_lt_lem_56 e d1 ?_))) ?_ fun v a b => (a.symm.trans_gt b).false
    · rintro v a _ rfl; simpa using a
    · rintro _ rfl v a; simpa using a
    have := h (Pi.single i 1)
    rw [show ad H.L R (D *ᵥ Pi.single i 1) - (D * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * D) = Q * ad H.L R (Pi.single i 1) - ad H.L R (Pi.single i 1) * Q -
        ad H.L R (Q *ᵥ Pi.single i 1) - ad H.L R ((D + Q) *ᵥ Pi.single i 1) * (D + Q) by
      simp only [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480, mul_add, add_mul, mul_one, one_mul] at this ⊢
      linear_combination (norm := abel1) -this]
    refine sub_mem (sub_mem (sub_mem (matrix_abs_lt_lem_56 q e ?_) (matrix_abs_lt_lem_56 e q ?_)) (mono_le_lem_8 (col q) fun v a => a.2)) (matrix_abs_lt_lem_56 (col hM) hM ?_)
    · rintro v a _ rfl; simpa using a.2
    · rintro _ rfl v a; simpa using a.2
    · intro v a w b
      have := a.2; have := b.2
      simp only [Set.mem_setOf_eq, sub_dotProduct, add_dotProduct] at *
      omega)
  exact ⟨y, d0, by rwa [add_sub_cancel_left]⟩

end PureShimura.MatrixLinearNs1452
