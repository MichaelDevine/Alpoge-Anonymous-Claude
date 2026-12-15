import Proofs.MatrixLinear.CoreArithmeticNs300MatrixLinearLePart2
import Proofs.LinearRecurrence.PolynomialRingsNs1734LinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs300
open Matrix Finset
variable {n : ℕ} {Z R : Type} [CommRing Z] [Algebra ℚ Z] {ψ a e : M n ℚ} {A C : Subalgebra ℚ (M n ℚ)} {U : Fin 2 → Submodule ℚ (M n ℚ)}
  {Ψ : M n (MvPolynomial (Fin n × Fin n) ℚ)}
variable (Ψ) in
def PolynomialRingsNs1928 (X : M n Z) : M n Z := Ψ.map (MvPolynomial.aeval fun i => X i.1 i.2)
theorem witt_subspace_eq_lem_746 {Z' : Type} [CommRing Z'] [Algebra ℚ Z'] (f : Z →+* Z') (X : M n Z) : f.mapMatrix (PolynomialRingsNs1928 Ψ X) = PolynomialRingsNs1928 Ψ (f.mapMatrix X) :=
  Matrix.ext fun _ _ => AlgHom.congr_fun (MvPolynomial.comp_aeval _ f.toRatAlgHom) _
theorem matrix_linear_eq_lem_11028 {V : Type} [AddCommGroup V] [Module ℚ V] {k : ℕ} (linear_recurrence_eq_lem_476 : 0 < k) {x y : V} (h : k • x = k • y) : x = y :=
  smul_right_injective V (Nat.cast_ne_zero (R := ℚ).2 linear_recurrence_eq_lem_476.ne') (by simpa only [Nat.cast_smul_eq_nsmul] using h)
theorem matrix_linear_eq_of_submodule_lem_42 {X : M n ℂ} (h : ∀ i j, IsIntegral ℤ (X i j)) : ∀ ζ ∈ Submonoid.closure (spectrum ℂ (1 + 3 • X)), IsOfFinOrder ζ → ζ = 1 := by
  intro ζ m o
  obtain ⟨w, i, rfl⟩ : ∃ w, IsIntegral ℤ w ∧ ζ = 1 + 3 * w := by
    clear o
    induction m using Submonoid.closure_induction with
    | mem _ m => exact linear_recurrence_exists_lem_10 h m
    | one => exact ⟨0, isIntegral_zero, by simp⟩
    | mul _ _ _ _ u v =>
      obtain ⟨s, p, rfl⟩ := u
      obtain ⟨t, q, rfl⟩ := v
      exact ⟨_, (p.add q).add ((p.mul q).nsmul 3), by ring⟩
  obtain ⟨d, d0, k⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  simp [MatrixLinearNs826.PolynomialRingsNs1734.abelian_heights_eq_zero_lem_208 d d0 w 0 i isIntegral_zero (by simpa using k)]
variable (ψ a e A C U Ψ) in
structure MatrixLinearNs2076 : Prop where
  fx : SchemesCurvesNs450 ψ a
  le : A ≤ B a ∧ C ≤ B a ∧ a ∈ C ∧ ∀ j, ∀ x ∈ U j, x ∈ B a
  nd : CombinatoricsGraphNs1088 A.toSubmodule
  polynomialRingsDef_124 : ∀ y, (∀ x ∈ A, Commute x y) → y ∈ C ∧ e * y = y * e
  complexAnalyticDef_42 : e * e = e ∧ matrix_linear_le_lem_12 ψ e = e ∧ e ∈ C
  discrDef_14 : ∀ c ∈ C, matrix_linear_le_lem_12 ψ c ∈ C
  pos : ∀ c ∈ C, e * c * e = c → c ≠ 0 → 0 < (matrix_linear_le_lem_12 ψ c * c).trace
  ext : ∀ g : M n ℂ, matrix_linear_le_lem_12 ψ g * g = 1 → g * (1 - up ℂ e) = 1 - up ℂ e → (∀ c ∈ C, e * c * e = c → Commute (up ℂ c) g) →
    (∀ p ∈ Algebra.adjoin ℂ {up ℂ a}, p * p = p → (1 - p + p * g).det = 1) →
    (∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) → (g = 1 → PolynomialRingsNs1928 Ψ g = 1) ∧ PolynomialRingsNs1928 Ψ g * up ℂ e = g * up ℂ e ∧
      matrix_linear_le_lem_12 ψ (PolynomialRingsNs1928 Ψ g) * PolynomialRingsNs1928 Ψ g = 1 ∧ (∀ c ∈ C, Commute (up ℂ c) (PolynomialRingsNs1928 Ψ g)) ∧
      ∀ j, ∀ x ∈ U j, ∃ x' ∈ Submodule.span ℂ (up ℂ '' U j), PolynomialRingsNs1928 Ψ g * up ℂ x = x' * PolynomialRingsNs1928 Ψ g
theorem MatrixLinearNs2076.mvpoly_poly_eq_lem (f : MatrixLinearNs2076 ψ a e A C U Ψ) : PolynomialRingsNs1928 Ψ (1 : M n Z) = 1 := by
  have : PolynomialRingsNs1928 Ψ (1 : M n ℚ) = 1 := Matrix.map_injective (algebraMap ℚ ℂ).injective ((witt_subspace_eq_lem_746 (algebraMap ℚ ℂ) 1).trans (by
    rw [map_one, (f.ext 1 (by rw [f.fx.sk.mvpoly_poly_eq_lem, one_mul]) (one_mul _) (fun _ _ _ => .one_right _) (by simp)
      (by simpa only [smul_zero, add_zero] using matrix_linear_eq_of_submodule_lem_42 (n := n) (X := 0) fun _ _ => isIntegral_zero)).1 rfl]
    exact (map_one (up ℂ)).symm))
  simpa only [this, map_one] using (witt_subspace_eq_lem_746 (Ψ := Ψ) (algebraMap ℚ Z) 1).symm
def matrixLinearDef_710 (O : Subring Z) : Subalgebra ℚ Z where
  carrier := {z | ∃ k : ℕ, 0 < k ∧ k • z ∈ O}
  mul_mem' := fun ⟨k, p, u⟩ ⟨l, q, v⟩ => ⟨k * l, mul_pos p q, by simpa only [smul_mul_smul_comm] using mul_mem u v⟩
  add_mem' := fun ⟨k, p, u⟩ ⟨l, q, v⟩ => ⟨k * l, mul_pos p q, by
    simpa only [smul_add, smul_smul, mul_comm l] using add_mem (nsmul_mem u l) (nsmul_mem v k)⟩
  algebraMap_mem' c := ⟨c.den, c.den_pos, by rw [← map_nsmul, nsmul_eq_mul, Rat.den_mul_eq_num, map_intCast]; exact intCast_mem O _⟩
theorem MatrixLinearNs2076.pull (f : MatrixLinearNs2076 ψ a e A C U Ψ) {O : Subring Z} (τ : Z →+* ℂ) (h_lt_hyp_930 : ∀ z ∈ O, IsIntegral ℤ z ∧ (τ z = 0 → z = 0))
    {g N₁ N₂ y : M n Z} {l₁ l₂ : Z} (e1 : g = 1 + N₁ + N₂) (e2 : g = 1 + 3 • y) (m : ∀ i j, y i j ∈ O) (o : N₁ * N₂ = 0)
    (a1 : up Z a * N₁ = l₁ • N₁) (a2 : up Z a * N₂ = l₂ • N₂) (d1 : (1 + N₁).det = 1) (d2 : (1 + N₂).det = 1) (u : matrix_linear_le_lem_12 ψ g * g = 1)
    (v : g * (1 - up Z e) = 1 - up Z e) (w : ∀ c ∈ C, e * c * e = c → Commute (up Z c) g) :
    PolynomialRingsNs1928 Ψ g * up Z e = g * up Z e ∧ matrix_linear_le_lem_12 ψ (PolynomialRingsNs1928 Ψ g) * PolynomialRingsNs1928 Ψ g = 1 ∧ (∀ c ∈ C, Commute (up Z c) (PolynomialRingsNs1928 Ψ g)) ∧ ∀ j, ∀ x ∈ U j,
      ∃ (z : Fin n × Fin n → Z) (p : _ → M n ℚ), (∀ i, p i ∈ U j) ∧ PolynomialRingsNs1928 Ψ g * up Z x * matrix_linear_le_lem_12 ψ (PolynomialRingsNs1928 Ψ g) = ∑ i, z i • up Z (p i) := by
  have matrix_linear_le_lem_2338 : ∀ (z : Z) (X : M n Z), τ.mapMatrix (z • X) = τ z • τ.mapMatrix X := fun z X => Matrix.ext fun _ _ => map_mul τ _ _
  obtain ⟨-, h1, h2, h3, h4⟩ := f.ext (τ.mapMatrix g) (by rw [← polynomial_rings_eq_lem_6472, ← map_mul, u, map_one])
    (by simpa only [map_mul, map_sub, map_one, matrix_eq_lem_1210] using congrArg τ.mapMatrix v)
    (fun c p q => by simpa only [matrix_eq_lem_1210] using (w c p q).map τ.mapMatrix) (fun p m i => by
      have d : ∀ {N : M n Z} {l : Z}, up Z a * N = l • N → (1 + N).det = 1 → (p * τ.mapMatrix N = τ.mapMatrix N ∨ p * τ.mapMatrix N = 0) ∧
          (1 + p * τ.mapMatrix N).det = 1 := fun k d => by
        have := norm_le_of_matrix_abs_lem_2 m i (by simpa only [map_mul, matrix_eq_lem_1210, matrix_linear_le_lem_2338] using congrArg τ.mapMatrix k)
        refine ⟨this, this.elim (fun k => ?_) fun k => by rw [k, add_zero, det_one]⟩
        rw [k, ← map_one τ.mapMatrix, ← map_add, ← RingHom.map_det, d, map_one]
      have : p * τ.mapMatrix N₁ * (p * τ.mapMatrix N₂) = 0 := by
        rcases (d a2 d2).1 with k | k <;> simp only [k, mul_assoc, ← map_mul, o, map_zero, mul_zero]
      rw [← mul_one (1 : ℂ), ← congrArg₂ (· * ·) (d a1 d1).2 (d a2 d2).2, ← det_mul, e1, map_add, map_add, map_one]
      congr 1
      linear_combination (norm := noncomm_ring) -this)
    (by rw [e2, map_add, map_one, map_nsmul]; exact matrix_linear_eq_of_submodule_lem_42 fun i j => (h_lt_hyp_930 _ (m i j)).1.map τ.toIntAlgHom)
  let K := (matrixLinearDef_710 O).toSubring.matrix (n := Fin n)
  have inj : ∀ {X Y}, X ∈ K → Y ∈ K → τ.mapMatrix X = τ.mapMatrix Y → X = Y := fun p q k => Matrix.ext fun i j => by
    obtain ⟨l, convexMeasureDef_642, r⟩ := (matrixLinearDef_710 O).sub_mem (p i j) (q i j)
    exact sub_eq_zero.1 (matrix_linear_eq_lem_11028 convexMeasureDef_642 (((h_lt_hyp_930 _ r).2 (by
      rw [map_nsmul, map_sub, sub_eq_zero.2 (show τ _ = τ _ from congrFun₂ k i j), smul_zero])).trans (smul_zero _).symm))
  have IsMatrixCardIffPred : ∀ x, up Z x ∈ K := fun x _ _ => (matrixLinearDef_710 O).algebraMap_mem _
  have convexMeasureDef_680 : g ∈ K := e2 ▸ add_mem (one_mem K) (nsmul_mem (fun i j => ⟨1, one_pos, by simpa using m i j⟩) 3)
  have absDef_488 : PolynomialRingsNs1928 Ψ g ∈ K := fun i j => by
    obtain ⟨Y, rfl⟩ : ∃ Y : M n (matrixLinearDef_710 O), (matrixLinearDef_710 O).val.toRingHom.mapMatrix Y = g := ⟨fun i j => ⟨_, convexMeasureDef_680 i j⟩, rfl⟩
    rw [← witt_subspace_eq_lem_746]
    exact (PolynomialRingsNs1928 Ψ Y i j).2
  have abelianHeightsDef_568 : matrix_linear_le_lem_12 ψ (PolynomialRingsNs1928 Ψ g) ∈ K := mul_mem (mul_mem (IsMatrixCardIffPred _) fun i j => absDef_488 j i) (IsMatrixCardIffPred _)
  refine ⟨inj (mul_mem absDef_488 (IsMatrixCardIffPred _)) (mul_mem convexMeasureDef_680 (IsMatrixCardIffPred _)) (by simpa only [map_mul, matrix_eq_lem_1210, witt_subspace_eq_lem_746]), inj (mul_mem abelianHeightsDef_568 absDef_488) (one_mem K)
    (by simpa only [map_mul, polynomial_rings_eq_lem_6472, witt_subspace_eq_lem_746, map_one]), fun c p => inj (mul_mem (IsMatrixCardIffPred _) absDef_488) (mul_mem absDef_488 (IsMatrixCardIffPred _))
    (by simpa only [map_mul, matrix_eq_lem_1210, witt_subspace_eq_lem_746] using (h3 c p).eq), fun j x p => ?_⟩
  obtain ⟨P, p1, p2⟩ := matrix_linear_iff_of_submodule_lem_24 (U j)
  obtain ⟨x', q, k⟩ := h4 j x p
  have PolynomialRingsNs2020 := mul_mem (mul_mem absDef_488 (IsMatrixCardIffPred x)) abelianHeightsDef_568
  obtain rfl : τ.mapMatrix (PolynomialRingsNs1928 Ψ g * up Z x * matrix_linear_le_lem_12 ψ (PolynomialRingsNs1928 Ψ g)) = x' := by
    simp only [map_mul, polynomial_rings_eq_lem_6472, witt_subspace_eq_lem_746, matrix_eq_lem_1210, k, mul_assoc x', mul_eq_one_comm.1 h2, mul_one]
  refine ⟨_, P, p1, inj PolynomialRingsNs2020 (sum_mem fun i _ r s => (matrixLinearDef_710 O).mul_mem (PolynomialRingsNs2020 i.1 i.2) (IsMatrixCardIffPred _ r s)) ((p2 _ q).symm.trans ?_)⟩
  simp only [map_sum, matrix_linear_le_lem_2338, matrix_eq_lem_1210]
  rfl

variable [Ring R] [Algebra ℚ R] [StarRing R]
structure ArtinGaloisNs1916 (q : ℕ) (Λ₀ Λ : Subring R) (E : AddSubgroup R) (tr : R →ₗ[ℚ] ℝ) : Prop where
  val_lt_lem_128 : ∃ A A', A' * A = 1 ∧ A * A' = 1 ∧ ∀ x, x ∈ Λ ↔ A * x * A' ∈ Λ₀
  st : ∀ x ∈ Λ, q • star x ∈ Λ ∧ IsIntegral ℤ x ∧ ∃ t : ℤ, tr x = t
  prod_eq_of_matrix_sum_lem : ∀ x y, tr (x * y) = tr (y * x)
  core_arithmetic_eq_lem_17954 : ∀ x, tr (star x) = tr x
  pos : ∀ x ∈ E, 0 ≤ tr (star x * x) ∧ (tr (star x * x) = 0 → x = 0)
  cen : ∀ x, (∀ y, Commute y x) → x ∈ E ∧ (x ∈ Λ → x ≠ 0 → IsUnit x)
theorem matrix_linear_eq_of_sum_lem_48 {E : AddSubgroup R} {tr : R →ₗ[ℚ] ℝ} (core_arithmetic_eq_lem_17954 : ∀ x, tr (star x) = tr x)
    (pos : ∀ x ∈ E, 0 ≤ tr (star x * x) ∧ (tr (star x * x) = 0 → x = 0)) {ι : Type} [Fintype ι] {w : ι → ℚ} {k k' : ι → R}
    (h : ∀ i, 0 < w i ∧ k i ∈ E ∧ k' i ∈ E ∧ tr (star (k' i) * k' i) = tr (star (k i) * k i)) {N : ℕ} {t : ℤ}
    (e : tr (∑ i, w i • star (k i) * k i) - tr (∑ i, w i • star (k i) * k' i) = N * t)
    (l : 2 * tr (∑ i, w i • star (k i) * k i) < N) (i : ι) : k i = k' i := by
  have s : ∀ i, tr (star (k' i) * k i) = tr (star (k i) * k' i) := fun i => by rw [← core_arithmetic_eq_lem_17954, star_mul, star_star]
  have p := fun i => pos _ (sub_mem (h i).2.1 (h i).2.2.1)
  have q := fun i => (pos _ (add_mem (h i).2.1 (h i).2.2.1)).1
  simp only [star_sub, star_add, mul_sub, sub_mul, mul_add, add_mul, map_sub, map_add, s, (h _).2.2.2] at p q
  simp only [map_sum, smul_mul_assoc, map_smul, Rat.smul_def, ← sum_sub_distrib, ← mul_sub] at e l
  refine sub_eq_zero.1 ((p i).2 ?_)
  rw [linear_recurrence_eq_of_abs_sum_lem _ _ _ _ t (fun i => Rat.cast_pos.2 (h i).1) (fun i => abs_le.2 ⟨by linarith [q i], by linarith [(p i).1]⟩) e l i]
  ring

end PureShimura.CoreArithmeticNs300
