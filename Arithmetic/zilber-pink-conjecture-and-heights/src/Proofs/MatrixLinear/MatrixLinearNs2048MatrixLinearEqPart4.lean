import Mathlib
import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open Matrix
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {R : Type} [CommRing R]

theorem matrix_linear_eq_lem_1332 (x y : Fin n → R) : ad L R (x + y) = ad L R x + ad L R y := by
  simp [ad, add_smul, Finset.sum_add_distrib]

theorem matrix_linear_eq_lem_7048 (x y : Fin n → R) : ad L R (x - y) = ad L R x - ad L R y := by
  simp [ad, sub_smul, Finset.sum_sub_distrib]

theorem sum_eq_lem_2236 (a : R) (x : Fin n → R) : ad L R (a • x) = a • ad L R x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem sum_eq_lem_1514 (i j a b : Fin n) :
    ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) =
      ∑ m, ((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R) - ∑ m, ((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R) := by
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  rw [← h']

theorem sum_eq_lem_2332 {M : Type} [AddCommMonoid M] (F : Fin n → Fin n → Fin n → M) :
    ∑ k, ∑ i, ∑ j, F k i j = ∑ i, ∑ j, ∑ k, F k i j := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem matrix_linear_eq_lem_424 (z x : Fin n → R) :
    ad L R (ad L R z *ᵥ x) = ad L R z * ad L R x - ad L R x * ad L R z := by
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    mulVec, dotProduct, smul_eq_mul]
  have e1 : ∀ m, (∑ i, z i * ((L.c i a m : ℤ) : R)) * (∑ j, x j * ((L.c j m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ m, (∑ j, x j * ((L.c j a m : ℤ) : R)) * (∑ i, z i * ((L.c i m b : ℤ) : R)) =
      ∑ i, ∑ j, z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R)) := by
    intro m; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have matrix_linear_eq_lem_9940 : ∀ k, (∑ j, (∑ i, z i * ((L.c i k j : ℤ) : R)) * x j) * ((L.c k a b : ℤ) : R) =
      ∑ i, ∑ j, z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R)) := by
    intro k; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2, matrix_linear_eq_lem_9940]
  rw [sum_eq_lem_2332 (fun k i j => z i * x j * (((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R))),
    sum_eq_lem_2332 (fun m i j => z i * x j * (((L.c i a m : ℤ) : R) * ((L.c j m b : ℤ) : R))),
    sum_eq_lem_2332 (fun m i j => z i * x j * (((L.c j a m : ℤ) : R) * ((L.c i m b : ℤ) : R))), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, sum_eq_lem_1514]
end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_linear_eq_zero_lem_1648 (R : Type) [CommRing R] : ad L R (0 : Fin n → R) = 0 := by simp [ad]

theorem matrix_linear_eq_lem_8512 (Z : Fin n → ℂ) (h3 : ad L ℂ Z ^ 3 = 0) : Lie.MatrixLinearNs34 L (Lie.matrixDef_140 L Z) := by
  unfold Lie.matrixDef_140
  set D := ad L ℂ Z with hD
  have d3 : D * (D * D) = 0 := by rw [← h3, pow_succ, pow_two, mul_assoc]
  have h_step_hyp_5826 : ∀ X : CoreArithmeticNs1920 n ℂ, D * (D * (D * X)) = 0 := fun X => by
    rw [← mul_assoc, ← mul_assoc, mul_assoc D D D, d3, zero_mul]
  have h_step_hyp_30910 : D * D * D = 0 := by rw [mul_assoc, d3]
  have core_arithmetic_eq_lem_15176 : ∀ y, ad L ℂ (D *ᵥ y) = D * ad L ℂ y - ad L ℂ y * D := fun y => matrix_linear_eq_lem_424 L Z y
  constructor
  · refine ⟨⟨1 + D + (2:ℂ)⁻¹ • D ^ 2, 1 - D + (2:ℂ)⁻¹ • D ^ 2, ?_, ?_⟩, rfl⟩ <;>
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, mul_assoc, d3, h_step_hyp_5826, smul_zero, mul_zero, zero_mul, add_zero] <;> module
  · intro x
    have h0 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ x))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, h_step_hyp_30910, zero_mulVec, matrix_linear_eq_zero_lem_1648]
    have h1 : ad L ℂ (D *ᵥ (D *ᵥ (D *ᵥ (D *ᵥ x)))) = 0 := by
      rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, h_step_hyp_30910, zero_mul, zero_mulVec, matrix_linear_eq_zero_lem_1648]
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176] at h0
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176] at h1
    have a3 : D * (D * (ad L ℂ x * D)) = D * (ad L ℂ x * (D * D)) := by
      have e : (3:ℂ) • (D * (ad L ℂ x * (D * D)) - D * (D * (ad L ℂ x * D))) = 0 := by
        rw [← h0]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_step_hyp_5826, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact (sub_eq_zero.mp e).symm
    have core_arithmetic_le_lem_3474 : D * (D * (ad L ℂ x * (D * D))) = 0 := by
      have e : (6:ℂ) • (D * (D * (ad L ℂ x * (D * D)))) = 0 := by
        rw [← h1]; simp only [mul_sub, sub_mul, mul_assoc, d3, h_step_hyp_5826, mul_zero, zero_mul]; module
      rw [smul_eq_zero] at e
      rcases e with e | e
      · norm_num at e
      · exact e
    have convexMeasureDef_464 : (1 + D + (2:ℂ)⁻¹ • D ^ 2) *ᵥ x = x + D *ᵥ x + (2:ℂ)⁻¹ • (D *ᵥ (D *ᵥ x)) := by
      rw [add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, mulVec_mulVec]
    rw [convexMeasureDef_464, matrix_linear_eq_lem_1332, matrix_linear_eq_lem_1332, sum_eq_lem_2236, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176]
    simp only [pow_two, add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
      smul_smul, smul_sub, smul_add, mul_assoc, d3, h_step_hyp_5826, core_arithmetic_le_lem_3474, a3, smul_zero, mul_zero, zero_mul]
    module
end

section
theorem matrix_linear_prop_lem_366 {N : ℕ} (L : MatrixMatrixSumStruct N) {R : Type} [CommRing R] (g : CoreArithmeticNs1920 N R) (hg : Lie.MatrixLinearNs34 L g) :
    Lie.MatrixLinearNs34 L g⁻¹ := by
  obtain ⟨hu, hc⟩ := hg
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hu
  have e : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨Matrix.isUnit_nonsing_inv_iff.mpr hu, fun x => ?_⟩
  have h1 := hc (g⁻¹ *ᵥ x)
  rw [mulVec_mulVec, e, one_mulVec] at h1
  calc g⁻¹ * ad L R x = g⁻¹ * (ad L R x * g) * g⁻¹ := by simp only [mul_assoc, e, mul_one]
    _ = g⁻¹ * (g * ad L R (g⁻¹ *ᵥ x)) * g⁻¹ := by rw [h1]
    _ = ad L R (g⁻¹ *ᵥ x) * g⁻¹ := by simp only [← mul_assoc, e', one_mul]

theorem matrix_linear_exists_lem_678 (m : ℕ) : MatrixLinearNs1452.ConvexMeasureSitesNs2 m (⊤ : Subring ℂ) :=
  ⟨((m.factorial : ℂ))⁻¹, trivial, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero m)⟩

theorem matrix_linear_exists_lem_1320 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hA : MatrixLinearNs1452.IsArtinGaloisExistsPred448) {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) :
    ∃ S : Finset (CoreArithmeticNs1920 N ℚ), ∀ g : CoreArithmeticNs1920 N ℂ, Lie.MatrixLinearNs34 H.L g → ∃ δ ∈ S, ∃ k ∈ MatrixLinearNs1452.G H ⊤ ⊤, g = k * coeff_deg_sum_mem_lem δ := by
  classical
  obtain ⟨c, -, hc⟩ := hR N l H hs
  obtain ⟨c', -, hc'⟩ := hA N l H hs
  obtain ⟨𝒟, -, h_step_hyp_27998⟩ := hc' ⊤
  refine ⟨𝒟.image fun δ => ((c'.factorial : ℚ)) • (δ.map (Int.cast : ℤ → ℚ))⁻¹, fun g hg => ?_⟩
  obtain ⟨δ, ⟨hδ, k, hk, e⟩, -⟩ := (h_step_hyp_27998 ℂ (matrix_linear_exists_lem_678 c') g⁻¹).mp (matrix_linear_prop_lem_366 H.L g hg)
  obtain ⟨hKG, hG, -⟩ := hc ⊤ ℂ ⊤ (matrix_linear_exists_lem_678 c)
  rw [hKG] at hk
  obtain ⟨-, -, k', hk', hkk'⟩ := hG k hk
  have h_le_hyp_2560 : k' * k = 1 := mul_eq_one_comm.mp hkk'
  have hd : IsUnit g.det := (Matrix.isUnit_iff_isUnit_det g).mp hg.1
  have e' : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  set h_lt_hyp_1122 : CoreArithmeticNs1920 N ℚ := δ.map (Int.cast : ℤ → ℚ) with h_le_hyp_10000
  have hC : h_lt_hyp_1122.map (Rat.cast : ℚ → ℂ) = δ.map (Int.cast : ℤ → ℂ) := by
    ext i j; simp [h_le_hyp_10000]
  set f : ℂ := (c'.factorial : ℂ) with hf
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by rw [hf]; exact_mod_cast Nat.factorial_ne_zero c'
  have hB : δ.map (Int.cast : ℤ → ℂ) * (k * g) = f • 1 := by
    rw [← mul_assoc, ← e, smul_mul_assoc, e']
  have h_det_eq_hyp_12 : (δ.map (Int.cast : ℤ → ℂ)).det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hB
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ core_arithmetic_eq_zero_lem_46 this.symm
  have h_det_ne_zero_hyp_14 : IsUnit h_lt_hyp_1122.det := by
    refine isUnit_iff_ne_zero.mpr fun h0 => h_det_eq_hyp_12 ?_
    have hm := RingHom.map_det (Rat.castHom ℂ) h_lt_hyp_1122
    rw [RingHom.mapMatrix_apply, Rat.coe_castHom, hC] at hm
    rw [← hm, h0, Rat.cast_zero]
  refine ⟨(c'.factorial : ℚ) • h_lt_hyp_1122⁻¹, Finset.mem_image.mpr ⟨δ, hδ, rfl⟩, k', hk', ?_⟩
  have hq : coeff_deg_sum_mem_lem ((c'.factorial : ℚ) • h_lt_hyp_1122⁻¹) = k * g := by
    have hu : IsUnit (δ.map (Int.cast : ℤ → ℂ)).det := isUnit_iff_ne_zero.mpr h_det_eq_hyp_12
    have h2 : δ.map (Int.cast : ℤ → ℂ) * coeff_deg_sum_mem_lem ((c'.factorial : ℚ) • h_lt_hyp_1122⁻¹) = f • 1 := by
      have : coeff_deg_sum_mem_lem ((c'.factorial : ℚ) • h_lt_hyp_1122⁻¹) = f • (h_lt_hyp_1122⁻¹).map (Rat.cast : ℚ → ℂ) := by
        ext i j; simp [coeff_deg_sum_mem_lem, hf]
      have hmul : (h_lt_hyp_1122 * h_lt_hyp_1122⁻¹).map (Rat.castHom ℂ) = h_lt_hyp_1122.map (Rat.castHom ℂ) * (h_lt_hyp_1122⁻¹).map (Rat.castHom ℂ) :=
        Matrix.map_mul
      rw [Matrix.mul_nonsing_inv _ h_det_ne_zero_hyp_14, Matrix.map_one _ (map_zero _) (map_one _)] at hmul
      simp only [Rat.coe_castHom] at hmul
      rw [this, mul_smul_comm, ← hC, ← hmul]
    calc coeff_deg_sum_mem_lem ((c'.factorial : ℚ) • h_lt_hyp_1122⁻¹) = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * coeff_deg_sum_mem_lem ((c'.factorial : ℚ) • h_lt_hyp_1122⁻¹)) := by
          rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
      _ = (δ.map (Int.cast : ℤ → ℂ))⁻¹ * (δ.map (Int.cast : ℤ → ℂ) * (k * g)) := by rw [h2, hB]
      _ = k * g := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ hu, one_mul]
  rw [hq, ← mul_assoc, h_le_hyp_2560, one_mul]
end

section
variable {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) {R : Type} [CommRing R] (μ : Fin l → ℤ)

def IsMatrixLinearNeZeroPred66 (g : CoreArithmeticNs1920 N R) : Prop := ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ

variable {H μ}

theorem matrix_eq_lem_858 {g h : CoreArithmeticNs1920 N R} (hg : IsMatrixLinearNeZeroPred66 H μ g) (hh : IsMatrixLinearNeZeroPred66 H μ h) : IsMatrixLinearNeZeroPred66 H μ (g * h) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk), hh k j (right_ne_zero_of_mul hk)]

theorem matrix_linear_eq_zero_lem_474 {g h : CoreArithmeticNs1920 N R} (hg : IsMatrixLinearNeZeroPred66 H μ g) (hh : IsMatrixLinearNeZeroPred66 H μ h) : IsMatrixLinearNeZeroPred66 H μ (g + h) := by
  intro i j hij
  by_cases hgij : g i j = 0
  · exact hh i j (by simpa [hgij] using hij)
  · exact hg i j hgij

theorem matrix_linear_eq_lem_4060 (a : R) {g : CoreArithmeticNs1920 N R} (hg : IsMatrixLinearNeZeroPred66 H μ g) : IsMatrixLinearNeZeroPred66 H μ (a • g) := by
  intro i j hij
  exact hg i j (right_ne_zero_of_mul (by simpa using hij))

theorem matrix_linear_eq_lem_10564 (d : Fin N → R) : IsMatrixLinearNeZeroPred66 H μ (diagonal d) := by
  intro i j hij
  by_cases e : i = j
  · rw [e]
  · exact absurd (diagonal_apply_ne d e) hij

theorem matrix_linear_eq_lem_10056 : IsMatrixLinearNeZeroPred66 H μ (1 : CoreArithmeticNs1920 N R) := by
  rw [← diagonal_one]; exact matrix_linear_eq_lem_10564 _

theorem matrix_linear_eq_lem_1324 (L : MatrixMatrixSumStruct N) (i : Fin N) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply, ite_smul, Finset.sum_ite_eq']

theorem matrix_ne_zero_lem_6 (i : Fin N) (hi : H.wt i ⬝ᵥ μ = 0) : IsMatrixLinearNeZeroPred66 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [matrix_linear_eq_lem_1324, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.matrixLinearDef_1292 i j k hc, add_dotProduct, hi, zero_add]

variable (H μ R) in
def matrixLinearDef_1366 : Submonoid (CoreArithmeticNs1920 N R) where
  carrier := {g | IsMatrixLinearNeZeroPred66 H μ g}
  one_mem' := matrix_linear_eq_lem_10056
  mul_mem' := matrix_eq_lem_858

theorem matrix_linear_le_lem_1926 (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (A : Subring R) (hΛ : ∀ v ∈ Λ, v ⬝ᵥ μ = 0) :
    MatrixLinearNs1452.G H Λ A ≤ matrixLinearDef_1366 H R μ := by
  unfold MatrixLinearNs1452.G MatrixLinearNs1452.T MatrixLinearNs1452.U
  refine sup_le (Submonoid.closure_le.mpr ?_) (Submonoid.closure_le.mpr ?_)
  · rintro g ⟨ν, u, -, -, rfl⟩
    unfold PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower
    exact matrix_linear_eq_lem_10564 _
  · rintro g ⟨i, -, h_step_hyp_35356, a, -, rfl⟩
    have h0 := matrix_ne_zero_lem_6 (R := R) i (hΛ _ h_step_hyp_35356)
    unfold MatrixLinearNs1452.x
    exact matrix_linear_eq_zero_lem_474 (matrix_linear_eq_zero_lem_474 matrix_linear_eq_lem_10056 (matrix_linear_eq_lem_4060 _ h0)) (matrix_linear_eq_lem_4060 _ (show IsMatrixLinearNeZeroPred66 H μ (ad H.L R (Pi.single i 1) ^ 2) by rw [pow_two]; exact matrix_eq_lem_858 h0 h0))

theorem matrix_linear_ne_zero_lem_684 {Λ Λ' : MatrixLinearNs1452.ArtinGaloisFramesNs l} (h : Λ ≤ Λ') (A : Subring R) : MatrixLinearNs1452.G H Λ A ≤ MatrixLinearNs1452.G H Λ' A := by
  unfold MatrixLinearNs1452.G MatrixLinearNs1452.U
  refine sup_le_sup_left (Submonoid.closure_mono ?_) _
  rintro g ⟨i, h1, h2, IsCombinatoricsGraphLtPred14⟩
  exact ⟨i, h1, h h2, IsCombinatoricsGraphLtPred14⟩

theorem matrix_linear_ne_zero_lem_438 (A : Subring R) (g : CoreArithmeticNs1920 N R) (hg : g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) A) :
    g ∈ MatrixLinearNs1452.G H ⊤ A ∧ ∀ i j, g i j ≠ 0 → H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ := by
  refine ⟨matrix_linear_ne_zero_lem_684 le_top A hg, matrix_linear_le_lem_1926 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) A ?_ hg⟩
  intro v core_arithmetic_eq_lem_15176
  have := (AddSubgroup.mem_inf.mp core_arithmetic_eq_lem_15176).2
  simpa using this
end

section
theorem mvpoly_poly_eq_lem_1122 {N : ℕ} {k : Type} [CommRing k] (g : CoreArithmeticNs1920 N k) (Q : MvPolynomial (Fin N) ℤ) (y : Fin N → k) :
    MvPolynomial.eval y (artin_galois_le_lem_2234 (Int.castRingHom k) g Q) = MvPolynomial.aeval (g *ᵥ y) Q := by
  unfold artin_galois_le_lem_2234
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
  congr 1
  · exact Subsingleton.elim _ _
  · funext i
    simp [mulVec, dotProduct, Matrix.map_apply, map_sum]

theorem mvpoly_poly_iff_lem_102 {N : ℕ} {k : Type} [Field k] [Infinite k] (g : CoreArithmeticNs1920 N k) (Q : MvPolynomial (Fin N) ℤ) :
    artin_galois_le_lem_2234 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q ↔
      ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q := by
  have hm : ∀ y, MvPolynomial.eval y (MvPolynomial.map (Int.castRingHom k) Q) = MvPolynomial.aeval y Q := by
    intro y; rw [MvPolynomial.eval_map, MvPolynomial.aeval_def]; congr 1
  constructor
  · intro h y
    rw [← mvpoly_poly_eq_lem_1122, h, hm]
  · intro h
    apply MvPolynomial.funext
    intro y
    rw [mvpoly_poly_eq_lem_1122, hm, h]

theorem matrix_linear_eq_lem_7236 {c c' : ℕ} (h : c ≤ c') {R : Type} [CommRing R] {A : Subring R} (hc : MatrixLinearNs1452.ConvexMeasureSitesNs2 c' A) : MatrixLinearNs1452.ConvexMeasureSitesNs2 c A := by
  obtain ⟨b, hb, e⟩ := hc
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  refine ⟨b * m, A.mul_mem hb (natCast_mem A m), ?_⟩
  rw [hm, Nat.cast_mul] at e
  rw [← e]; ring

theorem mvpoly_poly_exists_lem_28 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hI : MatrixLinearNs1452.IsMatrixLinearExistsPred482) {N l : ℕ} (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) :
    ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)), ∀ (k : Type) [Field k] [Infinite k], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) →
      ∀ g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k), Lie.MatrixLinearNs34 H.L g ∧
        ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_le_lem_26⟩ := hI N l H hs
  obtain ⟨𝒬, val_fld_2712⟩ := norm_le_lem_26 ⊤
  refine ⟨max c1 c2, 𝒬, fun k _ _ h_step_hyp_7150 g hg => ?_⟩
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ (matrix_linear_eq_lem_7236 (le_max_left _ _) h_step_hyp_7150)
  refine ⟨(hG g hg).1, fun Q hQ => (mvpoly_poly_iff_lem_102 g Q).mpr fun y => ?_⟩
  exact (val_fld_2712 k (matrix_linear_eq_lem_7236 (le_max_right _ _) h_step_hyp_7150)).1 Q hQ g (hKG ▸ hg) y
end

section
variable {N l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l} {R : Type} [CommRing R] {μ : Fin l → ℤ}

variable (H μ) in
def IsMatrixLinearNeZeroPred46 (X : CoreArithmeticNs1920 N R) : Prop := ∀ i j, X i j ≠ 0 → H.wt j ⬝ᵥ μ < H.wt i ⬝ᵥ μ

theorem matrix_linear_eq_lem_8536 : IsMatrixLinearNeZeroPred46 H μ (0 : CoreArithmeticNs1920 N R) := fun _ _ h => absurd rfl h

theorem matrix_linear_eq_zero_lem_458 {X Y : CoreArithmeticNs1920 N R} (hX : IsMatrixLinearNeZeroPred46 H μ X) (hY : IsMatrixLinearNeZeroPred46 H μ Y) : IsMatrixLinearNeZeroPred46 H μ (X + Y) := by
  intro i j hij
  by_cases h : X i j = 0
  · exact hY i j (by simpa [h] using hij)
  · exact hX i j h

theorem matrix_linear_eq_lem_3560 (a : R) {X : CoreArithmeticNs1920 N R} (hX : IsMatrixLinearNeZeroPred46 H μ X) : IsMatrixLinearNeZeroPred46 H μ (a • X) :=
  fun i j hij => hX i j (right_ne_zero_of_mul (by simpa using hij))

theorem matrix_eq_lem_90 {X Y : CoreArithmeticNs1920 N R} (hX : IsMatrixLinearNeZeroPred46 H μ X) (hY : IsMatrixLinearNeZeroPred46 H μ Y) : IsMatrixLinearNeZeroPred46 H μ (X * Y) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  exact (hY k j (right_ne_zero_of_mul hk)).trans (hX i k (left_ne_zero_of_mul hk))

theorem matrix_eq_lem_144 {g X : CoreArithmeticNs1920 N R} (hg : IsMatrixLinearNeZeroPred66 H μ g) (hX : IsMatrixLinearNeZeroPred46 H μ X) : IsMatrixLinearNeZeroPred46 H μ (g * X) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [hg i k (left_ne_zero_of_mul hk)]; exact hX k j (right_ne_zero_of_mul hk)

theorem matrix_eq_lem_1190 {g X : CoreArithmeticNs1920 N R} (hX : IsMatrixLinearNeZeroPred46 H μ X) (hg : IsMatrixLinearNeZeroPred66 H μ g) : IsMatrixLinearNeZeroPred46 H μ (X * g) := by
  intro i j hij
  rw [Matrix.mul_apply] at hij
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [← hg k j (right_ne_zero_of_mul hk)]; exact hX i k (left_ne_zero_of_mul hk)

theorem matrix_ne_zero_lem_42 (i : Fin N) (hi : 0 < H.wt i ⬝ᵥ μ) : IsMatrixLinearNeZeroPred46 H μ (ad H.L R (Pi.single i 1)) := by
  intro k j hkj
  rw [matrix_linear_eq_lem_1324, Matrix.map_apply] at hkj
  have hc : H.L.c i k j ≠ 0 := fun h0 => hkj (by rw [h0, Int.cast_zero])
  rw [H.matrixLinearDef_1292 i j k hc, add_dotProduct]; linarith

theorem matrix_linear_prop_lem_1308 (A : Subring R) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (ν : Fin l → ℤ) (u : CoreArithmeticNs1920 N R) (hu : u ∈ MatrixLinearNs1452.CoreArithmeticNs3786 H Λ A ν) :
    IsMatrixLinearNeZeroPred46 H ν (u - 1) := by
  unfold MatrixLinearNs1452.CoreArithmeticNs3786 MatrixLinearNs1452.U at hu
  induction hu using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨i, -, ⟨-, hpos⟩, a, -, rfl⟩ := hx
    have h0 := matrix_ne_zero_lem_42 (R := R) (μ := ν) (H := H) i hpos
    unfold MatrixLinearNs1452.x
    rw [show ∀ (X : CoreArithmeticNs1920 N R) (b : R), 1 + a • X + b • X ^ 2 - 1 = a • X + b • (X * X) from
      fun X b => by rw [pow_two]; abel]
    exact matrix_linear_eq_zero_lem_458 (matrix_linear_eq_lem_3560 _ h0) (matrix_linear_eq_lem_3560 _ (matrix_eq_lem_90 h0 h0))
  | one => simpa using (matrix_linear_eq_lem_8536 : IsMatrixLinearNeZeroPred46 H ν (0 : CoreArithmeticNs1920 N R))
  | mul x y _ _ hx hy =>
    rw [show x * y - 1 = (x - 1) + (y - 1) + (x - 1) * (y - 1) by noncomm_ring]
    exact matrix_linear_eq_zero_lem_458 (matrix_linear_eq_zero_lem_458 hx hy) (matrix_eq_lem_90 hx hy)

theorem matrix_linear_exists_lem_1512 (hx : ∀ i, H.wt i ≠ 0 → ∀ a b : R, MatrixLinearNs1452.x H i a * MatrixLinearNs1452.x H i b = MatrixLinearNs1452.x H i (a + b))
    (A : Subring R) (Λ : MatrixLinearNs1452.ArtinGaloisFramesNs l) (ν : Fin l → ℤ) (u : CoreArithmeticNs1920 N R) (hu : u ∈ MatrixLinearNs1452.CoreArithmeticNs3786 H Λ A ν) :
    ∃ v ∈ MatrixLinearNs1452.CoreArithmeticNs3786 H Λ A ν, v * u = 1 := by
  unfold MatrixLinearNs1452.CoreArithmeticNs3786 MatrixLinearNs1452.U at hu ⊢
  induction hu using Submonoid.closure_induction with
  | mem x hx' =>
    obtain ⟨i, hi, hΨ, a, ha, rfl⟩ := hx'
    refine ⟨MatrixLinearNs1452.x H i (-a), Submonoid.subset_closure ⟨i, hi, hΨ, -a, A.neg_mem ha, rfl⟩, ?_⟩
    rw [hx i hi, neg_add_cancel]
    simp [MatrixLinearNs1452.x]
  | one => exact ⟨1, one_mem _, one_mul 1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v1, hv1, e1⟩ := hx
    obtain ⟨v2, matrix_linear_eq_lem_4296, e2⟩ := hy
    exact ⟨v2 * v1, mul_mem matrix_linear_eq_lem_4296 hv1, by rw [mul_assoc, ← mul_assoc v1, e1, one_mul, e2]⟩

theorem matrix_linear_prop_of_det_lem_12 (ν : Fin l → ℤ) (g : CoreArithmeticNs1920 N R) (hg : IsMatrixLinearNeZeroPred66 H ν g) (hu : IsUnit g.det) :
    IsUnit (MatrixLinearNs1452.lead H ν g) := by
  classical
  have e := Matrix.twoBlockTriangular_det g (fun i => 0 ≤ H.wt i ⬝ᵥ ν) (fun i hi j hj => by
    by_contra h
    exact hi (hg i j h ▸ hj))
  rw [e] at hu
  exact isUnit_of_mul_isUnit_left hu

theorem MatrixLinearStruct188 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hB : MatrixLinearNs1452.IsFinrankExistsPred134) (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) :
    ∃ c : ℕ, ∀ (k : Type) [Field k], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ (μ : Fin l → ℤ) (g : CoreArithmeticNs1920 N k),
      g ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) → IsMatrixLinearNeZeroPred66 H μ g → g ∈ MatrixLinearNs1452.G H (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) (⊤ : Subring k) := by
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_le_lem_26⟩ := hB N l H hs
  refine ⟨max c1 c2, fun k _ h_step_hyp_7150 μ g hg hgr => ?_⟩
  have coreArithmeticDef_1986 := matrix_linear_eq_lem_7236 (le_max_left _ _) h_step_hyp_7150
  have h_step_hyp_58988 := matrix_linear_eq_lem_7236 (le_max_right _ _) h_step_hyp_7150
  obtain ⟨-, val_fld_2938, hx1⟩ := hc1 ⊤ k ⊤ coreArithmeticDef_1986
  obtain ⟨-, h_step_hyp_8710, -⟩ := hc1 (MatrixLinearNs1452.polynomial_rings_eq_lem_776 ⊤ μ) k ⊤ coreArithmeticDef_1986
  obtain ⟨h_eq_hyp_7476, -, g', -, hgg'⟩ := val_fld_2938 g hg
  have diff_det_eq_of_matrix_lem_6 : IsUnit g.det := by
    have := congrArg Matrix.det hgg'
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_exists_inv.mpr ⟨_, this⟩
  obtain ⟨u, hu, u', hu', m, hm, h_norm_hyp_92⟩ := (norm_le_lem_26 ⊤ k h_step_hyp_58988 μ g h_eq_hyp_7476).2 inferInstance hg (matrix_linear_prop_of_det_lem_12 μ g hgr diff_det_eq_of_matrix_lem_6)
  have hx : ∀ i, H.wt i ≠ 0 → ∀ a b : k, MatrixLinearNs1452.x H i a * MatrixLinearNs1452.x H i b = MatrixLinearNs1452.x H i (a + b) := fun i hi => (hx1 i hi).1
  obtain ⟨v, core_arithmetic_eq_lem_15176, h_val_hyp_144⟩ := matrix_linear_exists_lem_1512 hx ⊤ ⊤ μ u' hu'
  have hu'v : u' * v = 1 := mul_eq_one_comm.mp h_val_hyp_144
  obtain ⟨-, -, m', hm', hmm'⟩ := h_step_hyp_8710 m hm
  have h_step_hyp_44018 : m' * m = 1 := mul_eq_one_comm.mp hmm'
  have h_step_hyp_9376 : IsMatrixLinearNeZeroPred66 H μ m' := (matrix_linear_ne_zero_lem_438 ⊤ m' hm').2
  have h_val_hyp_196 : IsMatrixLinearNeZeroPred46 H (-μ) (u - 1) := matrix_linear_prop_lem_1308 ⊤ ⊤ (-μ) u hu
  have h_step_hyp_25710 : IsMatrixLinearNeZeroPred46 H μ (v - 1) := matrix_linear_prop_lem_1308 ⊤ ⊤ μ v core_arithmetic_eq_lem_15176
  have h_step_hyp_60740 : u = g * v * m' := by
    calc u = u * m * (u' * v) * m' := by rw [hu'v, mul_one, mul_assoc, hmm', mul_one]
      _ = g * v * m' := by rw [h_norm_hyp_92]; simp only [mul_assoc]
  have h_step_hyp_35936 : IsMatrixLinearNeZeroPred46 H μ (g * (v - 1) * m') := matrix_eq_lem_1190 (matrix_eq_lem_144 hgr h_step_hyp_25710) h_step_hyp_9376
  have e : u = g * m' + g * (v - 1) * m' := by rw [h_step_hyp_60740]; noncomm_ring
  have hg' : IsMatrixLinearNeZeroPred66 H μ (g * m') := matrix_eq_lem_858 hgr h_step_hyp_9376
  have key : g * m' = 1 := by
    ext i j
    by_cases hd : H.wt i ⬝ᵥ μ = H.wt j ⬝ᵥ μ
    · have h1 : (u - 1) i j = 0 := by
        by_contra h
        have := h_val_hyp_196 i j h
        simp only [dotProduct_neg] at this
        linarith
      have h2 : (g * (v - 1) * m') i j = 0 := by
        by_contra h
        have := h_step_hyp_35936 i j h
        linarith
      have h3 := congrFun (congrFun e i) j
      rw [Matrix.add_apply] at h3
      rw [Matrix.sub_apply, sub_eq_zero] at h1
      rw [h1, h2, add_zero] at h3
      exact h3.symm
    · have h3 : (g * m') i j = 0 := by
        by_contra h
        exact hd (hg' i j h)
      rw [h3, Matrix.one_apply_ne (fun e => hd (by rw [e]))]
  have : g = m := by rw [← one_mul m, ← key, mul_assoc, h_step_hyp_44018, mul_one]
  rw [this]; exact hm
end

def IsMatrixLinearExistsPred216 : Prop := ∀ N l (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l), MatrixLinearNs1452.Std H → ∃ c : ℕ, ∀ (k : Type) [Field k] [IsAlgClosed k],
  MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ ψ : CoreArithmeticNs1920 N k, Lie.MatrixLinearNs34 H.L ψ → (∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → ψ *ᵥ y = y) → ψ ∈ MatrixLinearNs1452.G H ⊤ ⊤

section
variable {N l : ℕ} {H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l}

theorem matrix_linear_prop_lem_290 {R : Type} [CommRing R] {g h : CoreArithmeticNs1920 N R} (hg : Lie.MatrixLinearNs34 H.L g) (hh : Lie.MatrixLinearNs34 H.L h) :
    Lie.MatrixLinearNs34 H.L (g * h) := by
  refine ⟨hg.1.mul hh.1, fun x => ?_⟩
  rw [mul_assoc, hh.2 x, ← mul_assoc, hg.2 (h *ᵥ x), mulVec_mulVec, mul_assoc]

theorem sum_eq_zero_lem_262 (hs : MatrixLinearNs1452.Std H) (i : Fin N) (h : H.wt i ⬝ᵥ 1 = 0) : H.wt i = 0 := by
  have hsum : ∑ k, H.wt i k = 0 := by simpa [dotProduct] using h
  rcases hs.base.2 i with hp | hn
  · funext k
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hp k)).mp hsum k (Finset.mem_univ k)
  · funext k
    have := (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => hn k)).mp hsum k (Finset.mem_univ k)
    simpa using this

theorem matrix_linear_prop_lem_986 (hs : MatrixLinearNs1452.Std H) {R : Type} [CommRing R] (φ : CoreArithmeticNs1920 N R)
    (hφ : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1) (y : IsPolynomialRingsEqPred490 N R) (hy : MatrixLinearNs1452.SchemesCurvesNs156 H y) : MatrixLinearNs1452.SchemesCurvesNs156 H (φ *ᵥ y) := by
  intro i hi
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases h_step_hyp_59288 : y j = 0
  · rw [h_step_hyp_59288, mul_zero]
  · have h_eq_hyp_1886 : H.wt j = 0 := by by_contra h; exact h_step_hyp_59288 (hy j h)
    by_cases h_step_hyp_45108 : φ i j = 0
    · rw [h_step_hyp_45108, zero_mul]
    · exact absurd (sum_eq_zero_lem_262 hs i     (by rw [hφ i j h_step_hyp_45108, h_eq_hyp_1886, zero_dotProduct])) hi

theorem matrix_linear_eq_lem_5818 {R : Type} [CommRing R] (A : Subring R) (t : CoreArithmeticNs1920 N R) (ht : t ∈ MatrixLinearNs1452.T H A) (y : IsPolynomialRingsEqPred490 N R)
    (hy : MatrixLinearNs1452.SchemesCurvesNs156 H y) : t *ᵥ y = y := by
  unfold MatrixLinearNs1452.T at ht
  induction ht using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨ν, u, -, -, rfl⟩ := hx
    funext i
    unfold PolynomialRingsNs1684.ArtinGaloisNs1828.tensorPower
    rw [mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [hi, zero_dotProduct, zpow_zero, Units.val_one, one_mul]
    · rw [hy i hi, mul_zero]
  | one => exact one_mulVec y
  | mul x x' _ _ hx hx' => rw [← mulVec_mulVec, hx', hx]

theorem mvpoly_poly_iff_lem_92 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hA : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (hI : MatrixLinearNs1452.IsMatrixLinearExistsPred482) (h_subset_hyp_210 : MatrixLinearNs1452.IsCardExistsPred128) (hF : IsMatrixLinearExistsPred216)
    (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) : ∃ (c : ℕ) (𝒬 : Finset (MvPolynomial (Fin N) ℤ)),
      ∀ (k : Type) [Field k] [IsAlgClosed k], MatrixLinearNs1452.ConvexMeasureSitesNs2 c (⊤ : Subring k) → ∀ g : CoreArithmeticNs1920 N k,
        (g ∈ MatrixLinearNs1452.G H ⊤ ⊤ ↔ Lie.MatrixLinearNs34 H.L g ∧ ∀ Q ∈ 𝒬, artin_galois_le_lem_2234 (Int.castRingHom k) g Q = MvPolynomial.map (Int.castRingHom k) Q) := by
  classical
  obtain ⟨c1, -, hc1⟩ := hR N l H hs
  obtain ⟨c2, -, norm_le_lem_26⟩ := hA N l H hs
  obtain ⟨matrix_linear_eq_lem_12938, -, hc3⟩ := hI N l H hs
  obtain ⟨combinatoricsGraphDef_634, -, h_eq_hyp_1426⟩ := h_subset_hyp_210 N l H hs
  obtain ⟨combinatoricsGraphDef_290, h_eq_hyp_3754⟩ := hF N l H hs
  obtain ⟨𝒟, h_step_hyp_12484, h_step_hyp_27998⟩ := norm_le_lem_26 ⊤
  obtain ⟨𝒬, val_fld_2712⟩ := hc3 ⊤
  refine ⟨max (max (max c1 c2) (max matrix_linear_eq_lem_12938 combinatoricsGraphDef_634)) combinatoricsGraphDef_290, 𝒬, fun k _ _ h_step_hyp_7150 g => ?_⟩
  have coreArithmeticDef_1986 : MatrixLinearNs1452.ConvexMeasureSitesNs2 c1 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_58988 : MatrixLinearNs1452.ConvexMeasureSitesNs2 c2 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_54840 : MatrixLinearNs1452.ConvexMeasureSitesNs2 matrix_linear_eq_lem_12938 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have h_step_hyp_31680 : MatrixLinearNs1452.ConvexMeasureSitesNs2 combinatoricsGraphDef_634 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  have tensor_liouville_eq_zero_of_submodule_lem : MatrixLinearNs1452.ConvexMeasureSitesNs2 combinatoricsGraphDef_290 (⊤ : Subring k) := matrix_linear_eq_lem_7236 (by omega) h_step_hyp_7150
  obtain ⟨hKG, hG, -⟩ := hc1 ⊤ k ⊤ coreArithmeticDef_1986
  obtain ⟨h_ne_zero_hyp_738, h_le_hyp_4876⟩ := val_fld_2712 k h_step_hyp_54840
  have h_le_hyp_2732 : ∀ h ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k), ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh Q hQ y => h_ne_zero_hyp_738 Q hQ h (hKG ▸ hh) y
  constructor
  · intro hg
    exact ⟨(hG g hg).1, fun Q hQ => (mvpoly_poly_iff_lem_102 g Q).mpr (h_le_hyp_2732 g hg Q hQ)⟩
  rintro ⟨h_eq_hyp_7476, hQ⟩
  have hQ' : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (g *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun Q h => (mvpoly_poly_iff_lem_102 g Q).mp (hQ Q h)
  obtain ⟨δ, ⟨hδ, IsCoreArithmeticLePred110, h_le_hyp_916, e⟩, -⟩ := (h_step_hyp_27998 k h_step_hyp_58988 g).mp h_eq_hyp_7476
  rw [hKG] at h_le_hyp_916
  obtain ⟨-, -, h_le_hyp_7074, hkk', h_step_hyp_38962⟩ := hG IsCoreArithmeticLePred110 h_le_hyp_916
  have h_le_hyp_2560 : h_le_hyp_7074 * IsCoreArithmeticLePred110 = 1 := mul_eq_one_comm.mp h_step_hyp_38962
  set φ := g * h_le_hyp_7074 with hφ
  have hφg : φ * IsCoreArithmeticLePred110 = g := by rw [hφ, mul_assoc, h_le_hyp_2560, mul_one]
  have h_step_hyp_54646 : Lie.MatrixLinearNs34 H.L φ := matrix_linear_prop_lem_290 h_eq_hyp_7476 (hG h_le_hyp_7074 hkk').1
  have h_step_hyp_62598 : ∀ Q ∈ 𝒬, ∀ y, MvPolynomial.aeval (φ *ᵥ y) Q = MvPolynomial.aeval y Q := by
    intro Q h_eq_hyp_5318 y
    rw [hφ, ← mulVec_mulVec, hQ' Q h_eq_hyp_5318, h_le_hyp_2732 h_le_hyp_7074 hkk' Q h_eq_hyp_5318]
  obtain ⟨b, -, hb⟩ := h_step_hyp_58988
  have h_step_hyp_50470 : φ = b • δ.map (Int.cast : ℤ → k) := by
    have : (c2.factorial : k) • φ = δ.map (Int.cast : ℤ → k) := by
      rw [hφ, ← smul_mul_assoc, e, mul_assoc, h_step_hyp_38962, mul_one]
    rw [← this, smul_smul, hb, one_smul]
  have h_ne_zero_hyp_1408 : ∀ i j, φ i j ≠ 0 → H.wt i ⬝ᵥ 1 = H.wt j ⬝ᵥ 1 := by
    intro i j hij
    rw [h_step_hyp_50470] at hij
    refine h_step_hyp_12484 δ hδ i j fun h0 => hij ?_
    simp [h0]
  obtain ⟨𝒩, -, h_step_hyp_4688, h_mem_hyp_2676⟩ := (h_eq_hyp_1426 ⊤ k h_step_hyp_31680).2.2
  have matrix_linear_exists_lem_288 : ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → ∃ w ∈ 𝒩, φ *ᵥ y = w *ᵥ y := by
    intro y hy
    obtain ⟨w, h_le_hyp_9900, hw⟩ := h_le_hyp_4876 y (φ *ᵥ y) hy (matrix_linear_prop_lem_986 hs φ h_ne_zero_hyp_1408 y hy) fun P hP => (h_step_hyp_62598 P hP y).symm
    obtain ⟨w₀, hw₀, t, ht, rfl⟩ := h_mem_hyp_2676 w h_le_hyp_9900
    exact ⟨w₀, hw₀, by rw [hw, ← mulVec_mulVec, matrix_linear_eq_lem_5818 ⊤ t ht y hy]⟩
  set P : CoreArithmeticNs1920 N k := diagonal fun i => if H.wt i = 0 then 1 else 0 with hP
  have hPc : ∀ x, MatrixLinearNs1452.SchemesCurvesNs156 H (P *ᵥ x) := by
    intro x i hi; rw [hP, mulVec_diagonal, if_neg hi, zero_mul]
  have h_step_hyp_38010 : ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → P *ᵥ y = y := by
    intro y hy; funext i; rw [hP, mulVec_diagonal]
    by_cases hi : H.wt i = 0
    · rw [if_pos hi, one_mul]
    · rw [if_neg hi, zero_mul, hy i hi]
  obtain ⟨w₀, hw₀, h_step_hyp_55420⟩ : ∃ w ∈ 𝒩, ∀ y, MatrixLinearNs1452.SchemesCurvesNs156 H y → φ *ᵥ y = w *ᵥ y := by
    by_contra coeff_ne_zero_of_val_lem
    push_neg at coeff_ne_zero_of_val_lem
    have hne' : ∀ w : 𝒩, LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)) ≠ ⊤ := by
      intro w htop
      obtain ⟨y, hy, h_ne_zero_hyp_1830⟩ := coeff_ne_zero_of_val_lem w.1 w.2
      apply h_ne_zero_hyp_1830
      have : ((φ - w.1) * P) *ᵥ y = 0 := by
        have := LinearMap.mem_ker.mp (htop ▸ Submodule.mem_top : y ∈ LinearMap.ker (Matrix.toLin' ((φ - w.1) * P)))
        simpa [sub_mul, sub_mulVec] using this
      rw [← mulVec_mulVec, h_step_hyp_38010 y hy, sub_mulVec, sub_eq_zero] at this
      exact this
    obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ hne'
    obtain ⟨w, hw, hwe⟩ := matrix_linear_exists_lem_288 (P *ᵥ x) (hPc x)
    apply hx ⟨w, hw⟩
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← mulVec_mulVec, sub_mulVec, hwe, sub_self]
  have h_mem_hyp_2178 : w₀ ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) := (h_step_hyp_4688 hw₀).1
  obtain ⟨h_step_hyp_7832, -, w₀', h_step_hyp_36344, h_step_hyp_12076⟩ := hG w₀ h_mem_hyp_2178
  have h_step_hyp_23354 : w₀' * w₀ = 1 := mul_eq_one_comm.mp h_step_hyp_12076
  have hψ : w₀' * φ ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring k) := by
    refine h_eq_hyp_3754 k tensor_liouville_eq_zero_of_submodule_lem (w₀' * φ) (matrix_linear_prop_lem_290 (hG w₀' h_step_hyp_36344).1 h_step_hyp_54646) fun y hy => ?_
    rw [← mulVec_mulVec, h_step_hyp_55420 y hy, mulVec_mulVec, h_step_hyp_23354, one_mulVec]
  have : g = w₀ * (w₀' * φ) * IsCoreArithmeticLePred110 := by rw [← mul_assoc, h_step_hyp_12076, one_mul, hφg]
  rw [this]
  exact mul_mem (mul_mem h_mem_hyp_2178 hψ) h_le_hyp_916
end

section
variable {N l : ℕ}

theorem mvpoly_poly_eq_lem_1086 (Q : MvPolynomial (Fin N) ℤ) (v : Fin N → Polynomial ℂ) (t : ℂ) :
    (MvPolynomial.aeval v Q).eval t = MvPolynomial.aeval (fun i => (v i).eval t) Q := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, ← Polynomial.coe_evalRingHom, MvPolynomial.eval₂_comp_left]
  congr 1
  exact Subsingleton.elim _ _

theorem matrix_linear_eq_zero_lem_588 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hA : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (hI : MatrixLinearNs1452.IsMatrixLinearExistsPred482) (h_subset_hyp_210 : MatrixLinearNs1452.IsCardExistsPred128) (hF : IsMatrixLinearExistsPred216)
    (H : PolynomialRingsNs1684.ArtinGaloisNs1828 N l) (hs : MatrixLinearNs1452.Std H) : ∀ Z : IsPolynomialRingsEqPred490 N ℂ, ad H.L ℂ Z ^ 3 = 0 → Lie.matrixDef_140 H.L Z ∈ MatrixLinearNs1452.G H ⊤ ⊤ := by
  classical
  obtain ⟨c, 𝒬, hsep⟩ := mvpoly_poly_iff_lem_92 hR hA hI h_subset_hyp_210 hF H hs
  obtain ⟨S, hS⟩ := matrix_linear_exists_lem_1320 hR hA H hs
  intro Z IsConvexMeasureExistsPred82
  have hiff := hsep ℂ (matrix_linear_exists_lem_678 c)
  refine (hiff _).mpr ⟨matrix_linear_eq_lem_8512 H.L Z IsConvexMeasureExistsPred82, fun Q hQ => (mvpoly_poly_iff_lem_102 _ Q).mpr fun y => ?_⟩
  have h_le_hyp_2732 : ∀ h ∈ MatrixLinearNs1452.G H ⊤ (⊤ : Subring ℂ), ∀ y, MvPolynomial.aeval (h *ᵥ y) Q = MvPolynomial.aeval y Q :=
    fun h hh y => (mvpoly_poly_iff_lem_102 h Q).mp (((hiff h).mp hh).2 Q hQ) y
  set D := ad H.L ℂ Z with hD
  set v : Fin N → Polynomial ℂ := fun i => Polynomial.C (y i) + Polynomial.X * Polynomial.C ((D *ᵥ y) i) +
    Polynomial.X ^ 2 * Polynomial.C ((2:ℂ)⁻¹ * ((D * D) *ᵥ y) i) with core_arithmetic_eq_lem_15176
  set F := MvPolynomial.aeval v Q with h_step_hyp_33128
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t : ℂ, F.eval t = MvPolynomial.aeval (Lie.matrixDef_140 H.L (t • Z) *ᵥ y) Q := by
    intro t
    rw [h_step_hyp_33128, mvpoly_poly_eq_lem_1086]
    refine congrArg (fun w => MvPolynomial.aeval w Q) (funext fun i => ?_)
    simp only [core_arithmetic_eq_lem_15176, Lie.matrixDef_140, sum_eq_lem_2236, smul_pow, add_mulVec, one_mulVec, smul_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_pow, pow_two, smul_smul, smul_mul_assoc, mul_smul_comm, ← hD]
    ring
  have zmodDef_48 : ∀ t : ℂ, F.eval t ∈ S.image fun δ => MvPolynomial.aeval (coeff_deg_sum_mem_lem δ *ᵥ y) Q := by
    intro t
    have h_eq_hyp_7476 : Lie.MatrixLinearNs34 H.L (Lie.matrixDef_140 H.L (t • Z)) :=
      matrix_linear_eq_lem_8512 H.L (t • Z) (by rw [sum_eq_lem_2236, smul_pow, IsConvexMeasureExistsPred82, smul_zero])
    obtain ⟨δ, hδ, IsCoreArithmeticLePred110, h_le_hyp_916, e⟩ := hS _ h_eq_hyp_7476
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12, e, ← mulVec_mulVec, h_le_hyp_2732 IsCoreArithmeticLePred110 h_le_hyp_916]
    exact Finset.mem_image_of_mem _ hδ
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ s ∈ S.image (fun δ => MvPolynomial.aeval (coeff_deg_sum_mem_lem δ *ᵥ y) Q), (F - Polynomial.C s) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    convert Set.infinite_univ (α := ℂ)
    ext t
    simp only [Set.mem_setOf_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_C]
    exact Finset.prod_eq_zero (zmodDef_48 t) (sub_self _)
  obtain ⟨s, -, hs0⟩ := Finset.prod_eq_zero_iff.mp mvpoly_poly_tot_deg_le_lem_206
  have hFc : F = Polynomial.C s := sub_eq_zero.mp hs0
  have h1 := matrix_linear_eq_of_mvpoly_poly_lem_12 1
  have h0 := matrix_linear_eq_of_mvpoly_poly_lem_12 0
  rw [one_smul] at h1
  have e0 : Lie.matrixDef_140 H.L ((0 : ℂ) • Z) = 1 := by
    simp [Lie.matrixDef_140, matrix_linear_eq_zero_lem_1648]
  rw [e0, one_mulVec] at h0
  rw [← h1, ← h0, hFc, Polynomial.eval_C, Polynomial.eval_C]

theorem matrix_linear_prop_lem_2478 (hR : MatrixLinearNs1452.MvpolyPolyStruct108) (hB : MatrixLinearNs1452.IsFinrankExistsPred134) (h_subset_hyp_210 : MatrixLinearNs1452.IsCardExistsPred128) (hA : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (hI : MatrixLinearNs1452.IsMatrixLinearExistsPred482) (hF : IsMatrixLinearExistsPred216) :
    IsMvpolyPolyExistsPred322 := by
  intro N l H hs
  obtain ⟨c, 𝒬, hsep⟩ := mvpoly_poly_iff_lem_92 hR hA hI h_subset_hyp_210 hF H hs
  obtain ⟨c', h_le_hyp_790⟩ := MatrixLinearStruct188 hR hB H hs
  obtain ⟨S, hS⟩ := matrix_linear_exists_lem_1320 hR hA H hs
  refine ⟨𝒬, ⟨max c c', fun k _ _ h_step_hyp_7150 g => ⟨hsep k (matrix_linear_eq_lem_7236 (le_max_left _ _) h_step_hyp_7150) g, fun μ =>
    ⟨fun h => matrix_linear_ne_zero_lem_438 ⊤ g h, fun h => h_le_hyp_790 k (matrix_linear_eq_lem_7236 (le_max_right _ _) h_step_hyp_7150) μ g h.1 h.2⟩⟩⟩,
    ⟨S, hS⟩, matrix_linear_eq_zero_lem_588 hR hA hI h_subset_hyp_210 hF H hs⟩
end

end PureShimura.MatrixLinearNs2048
