import Proofs.MatrixLinear.BMatrixLinearEqPart4
import Proofs.MatrixLinear.MatrixLinearNs1632MvpolyPolyCard

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.B
open Matrix PureShimura PureShimura.L
open MatrixLinearNs642 (CombinatoricsGraphNs30)
open MatrixLinearNs642.B (contDef_18 submoduleZmodSubmoduleDef matrix_linear_eq_lem_8188 lin_indep_inj_eq_lem_4 matrix_linear_eq_lem_8294 matrix_eq_lem_1214 matrix_eq_lem_2148 matrix_eq_lem_174 matrix_eq_lem_2822)
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 artinGaloisDef_1040 artinGaloisDef_132 toR matrixMatrixDef_80 PolynomialRingsNs660 matrix_linear_eq_lem_7998 abs_mem_lem_390)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
open CoreArithmeticNs1418.U.MatrixLinearNs1632 (φ matrix_linear_iff_lem_674 matrix_linear_prop_lem_1544 matrix_linear_eq_lem_12218 matrix_det_inj_eq_lem_6 matrix_linear_prop_of_matrix_abs_lem_6 matrix_linear_mem_lem_1750 e2)
variable {D : PolynomialRingsNs280} {g m R : ℕ} (c : CombinatoricsGraphNs30 D.L D.y₀ g m) {x y v : IsPolynomialRingsEqPred490 D.n ℝ} {σ : ArtinGaloisNs1088 g}

theorem coreArithmeticDef_1216 {e : CoreArithmeticNs1920 D.n ℝ} (i : e * e = e) (h : ∀ x, e * ad D.L ℝ x = ad D.L ℝ x * e) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    e *ᵥ x + (1 - e) *ᵥ y ∈ D.X := by
  have h' : ∀ x, (1 - e) * ad D.L ℝ x = ad D.L ℝ x * (1 - e) := fun x => by rw [sub_mul, mul_sub, h, one_mul, mul_one]
  have k : ∀ x ∈ D.X, e *ᵥ x + (1 - e) *ᵥ y ∈ matrix_linear_nonempty_lem_12 D.L := fun x hx => by
    obtain ⟨a1, a2⟩ := matrix_linear_mem_lem_2604 hx
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := matrix_linear_mem_lem_2604 hy
    have ha := h x
    have hb := h y
    have t := matrix_linear_eq_lem_3698 h
    rw [matrix_linear_nonempty_lem_12, Set.mem_setOf, matrix_linear_eq_lem_7480, matrix_linear_eq_lem_4350 h, matrix_linear_eq_lem_4350 h']
    generalize ad D.L ℝ x = a, ad D.L ℝ y = b, matrix_linear_mem_lem_2370 D.L ℝ = κ at *
    have m : ∀ a b a' b' : CoreArithmeticNs1920 D.n ℝ, e * a = a * e → e * b = b * e →
        (e * a + (1 - e) * b) * (e * a' + (1 - e) * b') = e * (a * a') + (1 - e) * (b * b') := fun a b a' b' p q => by
      linear_combination (norm := noncomm_ring) (i * (a - b) - e * p - (1 - e) * q) * (a' - b')
    refine ⟨by rw [pow_three, m a b a b ha hb, m a b _ _ ha hb, ← pow_three, ← pow_three, a1, mvpoly_poly_eq_lem_1986, mul_neg, mul_neg, neg_add], ?_⟩
    have f : -(κ * (1 + (2 : ℝ) • (e * a + (1 - e) * b) ^ 2)) = eᴴ * -(κ * (1 + (2 : ℝ) • a ^ 2)) * e +
        (1 - e)ᴴ * -(κ * (1 + (2 : ℝ) • b ^ 2)) * (1 - e) := by
      rw [sq, m a b a b ha hb, conjTranspose_sub, conjTranspose_one, conjTranspose_eq_transpose_of_trivial]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) t * ((1 + (2 : ℝ) • a ^ 2) * e - (1 + (2 : ℝ) • b ^ 2) * (1 - e)) + (2 : ℝ) • (κ * (i + i * a ^ 2 +
        i * b ^ 2 - e * (ha * a + a * ha) + (1 - e) * (hb * b + b * hb)))
    have p1 := a2.posSemidef.conjTranspose_mul_mul_same e
    have p2 := polynomial_rings_eq_lem_4406.posSemidef.conjTranspose_mul_mul_same (1 - e)
    rw [f]
    refine .of_dotProduct_mulVec_pos (p1.add p2).1 fun v v0 => ?_
    have q : ∀ Q A : CoreArithmeticNs1920 D.n ℝ, star v ⬝ᵥ (Aᴴ * Q * A) *ᵥ v = star (A *ᵥ v) ⬝ᵥ Q *ᵥ A *ᵥ v := fun Q A => by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
    rw [add_mulVec, dotProduct_add]
    by_cases z : e *ᵥ v = 0
    · exact add_pos_of_nonneg_of_pos (p1.dotProduct_mulVec_nonneg v) (q _ _ ▸ polynomial_rings_eq_lem_4406.dotProduct_mulVec_pos (by
        rwa [sub_mulVec, one_mulVec, z, sub_zero]))
    · exact add_pos_of_pos_of_nonneg (q _ _ ▸ a2.dotProduct_mulVec_pos z) (p2.dotProduct_mulVec_nonneg v)
  exact (matrix_linear_iff_lem_1008 hy).le ((isPreconnected_connectedComponentIn.image (fun x => e *ᵥ x + (1 - e) *ᵥ y) (Continuous.continuousOn
    ((continuous_const.matrix_mulVec continuous_id).add continuous_const))).subset_connectedComponentIn
    ⟨y, hy, by simp [sub_mulVec]⟩ (by rintro _ ⟨x, hx, rfl⟩; exact k x hx) ⟨x, hx, rfl⟩)

theorem linear_recurrence_le_lem (hy : y ∈ D.X) (o : c.ArtinGaloisNs2824 σ y) (p : v ∈ D.pp y) (v0 : v ≠ 0) {a : ℝ} (e : artinGaloisDef_26 c ℝ *ᵥ v = a • v) :
    ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k := by
  obtain ⟨s, t, u, f, -, linear_recurrence_eq_zero_of_submodule_matrix_lem_4⟩ := core_arithmetic_eq_lem_10876 _ D.L y (matrix_linear_mem_lem_2604 hy) v ((submodule_eq_lem_448 D y hy).2.1.ge p)
  have st : ∀ z, ∀ x ∈ LinearMap.eqLocus (artinGaloisDef_26 c ℝ).mulVecLin (a • LinearMap.id),
      Lie.matrix_linear_le_of_matrix_lem_2 D.L ℝ z x ∈ LinearMap.eqLocus (artinGaloisDef_26 c ℝ).mulVecLin (a • LinearMap.id) := fun z x (h : artinGaloisDef_26 c ℝ *ᵥ x = a • x) =>
    show artinGaloisDef_26 c ℝ *ᵥ ad D.L ℝ z *ᵥ x = a • ad D.L ℝ z *ᵥ x by rw [mulVec_mulVec, matrix_linear_eq_lem_9346, ← mulVec_mulVec, h, mulVec_smul]
  obtain ⟨i⟩ : Nonempty (Fin s) := not_isEmpty_iff.1 fun _ => v0 (f.sum.trans (Finset.sum_of_isEmpty _))
  replace linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : artinGaloisDef_26 c ℝ *ᵥ u i = a • u i := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _ (fun x _ => st x) (st y) e i
  obtain ⟨-, u0, u1, core_arithmetic_eq_lem_20322⟩ := f.pos i
  generalize u i = w at linear_recurrence_eq_zero_of_submodule_matrix_lem_4 u0 u1 core_arithmetic_eq_lem_20322
  have j := ((matrix_linear_eq_lem_7998 g).1 _ o.1.1).1
  have h1 := MatrixLinearNs642.U.mvpolyPolyDef_720 matrix_linear_eq_lem_7998 o w
  have h2 := matrix_linear_eq_lem_8294 c y w
  have k := congrArg (contDef_18 ℝ c) core_arithmetic_eq_lem_20322
  rw [show (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ w = -w from matrix_linear_iff_lem_396.1 u1, map_neg, neg_neg] at h1
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, matrix_linear_eq_lem_8188, matrix_linear_eq_lem_8188 c w (_ *ᵥ y), matrix_eq_lem_1910, map_neg] at k
  rw [← o.2] at h2
  have matrix_linear_eq_lem_6810 : contDef_18 ℝ c w * artinGaloisDef_132 σ = -(artinGaloisDef_132 σ * contDef_18 ℝ c w) := by
    linear_combination (norm := noncomm_ring) j * contDef_18 ℝ c w * artinGaloisDef_132 σ - artinGaloisDef_132 σ * h1
  rw [show contDef_18 ℝ c (ad D.L ℝ y *ᵥ w) = -(contDef_18 ℝ c w * artinGaloisDef_132 σ) by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2⁻¹ : ℝ) • (matrix_linear_eq_lem_6810 - h2), neg_neg] at k
  have polynomial_rings_le_lem_1078 : (4 : ℝ) • contDef_18 ℝ c w ^ 3 = contDef_18 ℝ c w := by
    generalize artinGaloisDef_132 σ = J, contDef_18 ℝ c w = A at k j matrix_linear_eq_lem_6810
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 : ℝ) • A ^ 3 - A) * j - (k + (3 : ℝ) • (A * A * matrix_linear_eq_lem_6810) - A * matrix_linear_eq_lem_6810 * A) * J
  have β : (4 : ℝ) • ad D.L ℝ w ^ 5 + ad D.L ℝ w = (5 : ℝ) • ad D.L ℝ w ^ 3 := mulVec_injective (funext fun x => lin_indep_inj_eq_lem_4 c (by
    simp only [add_mulVec, smul_mulVec, pow_succ, pow_zero, one_mul, ← mulVec_mulVec, map_add, map_smul, matrix_linear_eq_lem_8188]
    generalize contDef_18 ℝ c w = A, contDef_18 ℝ c x = X at polynomial_rings_le_lem_1078
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) A * A * polynomial_rings_le_lem_1078 * X - polynomial_rings_le_lem_1078 * X - (5 : ℝ) • (A * polynomial_rings_le_lem_1078 * X * A) - (10 : ℝ) • (A * A * X * polynomial_rings_le_lem_1078) +
      (10 : ℝ) • (polynomial_rings_le_lem_1078 * X * A * A) + (5 : ℝ) • (A * X * polynomial_rings_le_lem_1078 * A) - X * polynomial_rings_le_lem_1078 * A * A + X * polynomial_rings_le_lem_1078))
  have t0 := coeff_tot_deg_eq_of_mvpoly_poly_lem_8 c w w
  rw [← matrix_linear_eq_lem_9886, ← mulVec_mulVec, linear_recurrence_eq_zero_of_submodule_matrix_lem_4, mulVec_smul, dotProduct_smul, matrix_linear_eq_lem_12614, smul_eq_mul] at t0
  have PolynomialRingsNs498 : contDef_18 ℝ c w ≠ 0 := fun z => u0 (lin_indep_inj_eq_lem_4 c (z.trans (map_zero _).symm))
  generalize contDef_18 ℝ c w = A, ad D.L ℝ w = B at polynomial_rings_le_lem_1078 β t0 PolynomialRingsNs498
  have t1 := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 (e := (4 : ℝ) • (A * A)) (by linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (4 : ℝ) • (polynomial_rings_le_lem_1078 * A))
  have t2 := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 (e := (4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B)) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((4 / 9 : ℝ) • B ^ 3 + (1 / 3 : ℝ) • B) * β)
  have matrix_linear_le_lem_2088 := MatrixLinearNs642.MatrixLinearNs2792.matrix_linear_eq_of_matrix_lem_750 (e := (16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4) (by
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) ((64 / 9 : ℝ) • B ^ 3 - (16 / 3 : ℝ) • B) * β)
  have abelianHeightsDef_526 : ((4 : ℝ) • (A * A)).rank ≠ 0 := fun z => PolynomialRingsNs498 (by
    have : ((4 : ℝ) • (A * A)).mulVecLin = 0 := LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 z)
    rw [← polynomial_rings_le_lem_1078, pow_three', ← smul_mul_assoc, toLin'.map_eq_zero_iff.1 this, zero_mul])
  have r1 := rank_le_card_width ((4 : ℝ) • (A * A))
  have r2 := rank_le_width ((4 / 3 : ℝ) • B ^ 4 - (1 / 3 : ℝ) • (B * B))
  have matrix_linear_le_lem_238 := rank_le_width ((16 / 3 : ℝ) • (B * B) - (16 / 3 : ℝ) • B ^ 4)
  simp only [trace_sub, trace_smul, smul_eq_mul, Fintype.card_sum, Fintype.card_fin] at t1 t2 matrix_linear_le_lem_2088 r1
  generalize Matrix.rank ((4 : ℝ) • (A * A)) = i, Matrix.rank (_ - (1 / 3 : ℝ) • (B * B)) = k₁ at *
  generalize Matrix.rank (_ - (16 / 3 : ℝ) • B ^ 4) = k₂ at *
  have q : a * (4 * k₁ + k₂ : ℕ) = i := by push_cast; linear_combination t1 + 4 * t0 - a * (4 * t2 + matrix_linear_le_lem_2088)
  have linear_recurrence_eq_lem_476 : ((4 * k₁ + k₂ : ℕ) : ℝ) ≠ 0 := right_ne_zero_of_mul (q.trans_ne (Nat.cast_ne_zero.2 abelianHeightsDef_526))
  exact ⟨i, _, by omega, r1, Nat.pos_of_ne_zero (Nat.cast_ne_zero.1 linear_recurrence_eq_lem_476), by omega, eq_div_of_mul_eq linear_recurrence_eq_lem_476 q⟩

theorem matrix_linear_iff_of_submodule_lem_24 {n : ℕ} {Q T G : CoreArithmeticNs1920 n ℝ} (C : MatrixLinearNs1762 Q T) {l : ℝ} (h : (T - l • 1) * (T - l • 1) * G * ((T - l • 1) * (T - l • 1)) =
    (T - l • 1) * (T - l • 1)) : 1 - (T - l • 1) * G * (T - l • 1) = C.E l := by
  have e : T - l • 1 = C.F (id - l • 1) := by rw [map_sub, C.id, map_smul, map_one]
  have k : C.F (id - l • 1)⁻¹ * ((T - l • 1) * (T - l • 1)) = T - l • 1 := by
    rw [e, ← map_mul, ← map_mul]
    exact congrArg _ (funext fun x => (mul_assoc _ _ _).symm.trans (inv_mul_mul_self _))
  refine C.ext' fun a _ v ev => ?_
  have n : (T - l • 1) *ᵥ v = (a - l) • v := by rw [sub_mulVec, ev, smul_mulVec, one_mulVec, sub_smul]
  generalize T - l • 1 = ν at h k n
  by_cases z : a = l
  · rw [sub_mulVec, ← mulVec_mulVec, n, ← z, C.matrix_linear_eq_zero_lem_1474 ev, sub_self, zero_smul, mulVec_zero, sub_zero, one_mulVec]
  · rw [C.matrix_linear_eq_zero_lem_204 ev z, ← smul_eq_zero_iff_right (sub_ne_zero.2 z), ← mulVec_smul, ← n, mulVec_mulVec, show (1 - ν * G * ν) * ν = 0 by
      linear_combination (norm := noncomm_ring) k * G * ν * ν - C.F (id - l • 1)⁻¹ * h - k, zero_mulVec]
theorem matrix_eq_lem_520 {n : ℕ} {A B : CoreArithmeticNs1920 n ℚ} (h : submoduleMatrixMatrixDef_2 A = submoduleMatrixMatrixDef_2 B) : A = B := Matrix.map_injective Rat.cast_injective h
variable {c}
theorem lin_indep_exists_lem (lin : SumStruct4) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (n : MatrixLinearExpansionNs D R) (s : IsCoreArithmeticLePred402 c R) : ∃ j ≤ E 1 R, ∃ (ε : Fin j → CoreArithmeticNs1920 D.n ℚ) (q : ℕ), 0 < q ∧ q ≤ E 1 R ∧
    (∀ i, submoduleMatrixMatrixDef_2 (ε i) * submoduleMatrixMatrixDef_2 (ε i) = submoduleMatrixMatrixDef_2 (ε i) ∧ (∀ x, submoduleMatrixMatrixDef_2 (ε i) * ad D.L ℝ x = ad D.L ℝ x * submoduleMatrixMatrixDef_2 (ε i)) ∧ ∀ a b, AbelianHeightsNs252 (E 5 R) (ε i a b)) ∧
    (∀ x, (∀ i, ε i *ᵥ x = 0) → x = 0) ∧ ∀ y ∈ D.X, ∀ v ∈ D.pp y, ∑ i, artinGaloisDef_26 c ℝ *ᵥ submoduleMatrixMatrixDef_2 (ε i) *ᵥ v = (q : ℝ) • v := by
  classical
  have b := n.1
  have n1 := n.2.1.1
  have l : Fintype.card (Fin D.n) ≤ R := by simpa using n1
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ Q : Finset ℚ, Q.card ≤ (g + g) * (5 * D.n) ∧ ∀ a, a ∈ Q ↔
      ∃ i k : ℕ, 0 < i ∧ i ≤ g + g ∧ 0 < k ∧ k ≤ 5 * D.n ∧ a = i / k :=
    ⟨(Finset.Ioc 0 (g + g) ×ˢ Finset.Ioc 0 (5 * D.n)).image fun p => p.1 / p.2, Finset.card_image_le.trans (by simp), fun a => by
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Ioc, Prod.exists, and_assoc, eq_comm]⟩
  have x1 : Le 1 R (g + g) := .add (.coreArithmeticDef_56 s.1) (.coreArithmeticDef_56 s.1)
  have core_arithmetic_le_lem_5742 : Le 1 R (5 * D.n) := .mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 n1)
  have : ∀ a : Q, ∃ (μ : ℕ) (e : CoreArithmeticNs1920 D.n ℚ), 0 < μ ∧ μ ≤ (g + g).factorial * (5 * D.n) ∧ μ * a.1 = (g + g).factorial ∧ MatrixLinearNs206 10 (E 4 R) e ∧
      ∀ y (C : MatrixLinearNs1762 (matrixMatrixDef_250 D.L y) (artinGaloisDef_26 c ℝ)), submoduleMatrixMatrixDef_2 e = C.E a.1 := fun ⟨a, ha⟩ => by
    obtain ⟨i, k, i0, core_arithmetic_le_lem_4728, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, e⟩ := (core_arithmetic_exists_lem_182 a).1 ha
    obtain ⟨μ, hμ⟩ := Nat.dvd_factorial i0 core_arithmetic_le_lem_4728
    have ν : MatrixLinearNs206 13 (E 2 R) (artinGaloisDef_26 c ℚ - a • 1) := (matrix_linear_eq_lem_2156 lin n s).core_arithmetic_prop_lem_12 (MatrixLinearNs206.smul (.coreArithmeticDef_56 (abs_iff_lem_140.2 ⟨i, k, Nat.le_add_right_of_le core_arithmetic_le_lem_4728, linear_recurrence_eq_lem_476,
      Nat.le_add_left_of_le linear_recurrence_eq_lem_486, by simpa using e⟩) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (x1.add core_arithmetic_le_lem_5742).mono))) .mvpoly_poly_eq_lem)
    obtain ⟨G, g1, g2⟩ := lin _ _ (E 3 R) _ (b.E 3) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 l) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 3 l) fun x y => (ν.mul (b.E 2) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 2 l) ν x y).matrix_linear_eq_lem_192 b
    have ν' : MatrixLinearNs206 0 (E 4 R) (artinGaloisDef_26 c ℚ - a • 1) := fun x y => .coreArithmeticDef_56 ((ν x y).matrix_linear_eq_lem_192 b) (CoreArithmeticNs1418.up le_rfl)
    have core_arithmetic_ne_zero_lem_264 : 0 < μ := Nat.pos_of_mul_pos_left (hμ ▸ Nat.factorial_pos _)
    rw [CoreArithmeticNs1418.abs_le_lem_1444] at g2
    refine ⟨μ * k, 1 - (artinGaloisDef_26 c ℚ - a • 1) * G * (artinGaloisDef_26 c ℚ - a • 1), by positivity, Nat.mul_le_mul (hμ ▸ Nat.le_mul_of_pos_left _ i0) linear_recurrence_eq_lem_486,
      by simp only [hμ, e]; push_cast; field_simp, MatrixLinearNs206.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 ((ν'.mul (b.E 4) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 l) fun x y => .coreArithmeticDef_56 (g2 x y) le_rfl).mul (b.E 4)
        (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 4 l) ν'.mono), fun y C => ?_⟩
    have r : submoduleMatrixMatrixDef_2 (artinGaloisDef_26 c ℚ - a • 1) = artinGaloisDef_26 c ℝ - (a : ℝ) • 1 := by
      rw [← matrix_eq_lem_152]
      ext i j
      simp only [submoduleMatrixMatrixDef_2, map_apply, Matrix.sub_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
      split_ifs <;> simp
    replace g1 := congrArg submoduleMatrixMatrixDef_2 g1
    simp only [matrix_eq_lem_2850, r] at g1
    rw [← matrix_linear_iff_of_submodule_lem_24 C g1, ← r, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, ← matrix_eq_lem_870]
    exact Matrix.map_sub _ Rat.cast_sub _ _
  choose μ e core_arithmetic_ne_zero_lem_264 μ1 μ2 e1 e2 using this
  have e0 : submoduleMatrixMatrixDef_2 (1 - ∑ a, e a) = 1 - ∑ a, submoduleMatrixMatrixDef_2 (e a) := by
    rw [← matrix_eq_lem_870]; ext; simp only [submoduleMatrixMatrixDef_2, map_apply, Matrix.sub_apply, Matrix.sum_apply, Rat.cast_sub, Rat.cast_sum]
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 := fun y (hy : y ∈ D.X) => matrix_linear_eq_lem_3580 (matrix_linear_eq_lem_5762 (matrix_linear_mem_lem_2604 hy)) (matrix_linear_eq_lem_1064 c y)
  obtain ⟨C⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  have complexAnalyticDef_42 : ∀ a a', submoduleMatrixMatrixDef_2 (e a) * submoduleMatrixMatrixDef_2 (e a') = if a = a' then submoduleMatrixMatrixDef_2 (e a) else 0 := fun a a' => mulVec_injective (funext fun v => by
    change _ *ᵥ v = _ *ᵥ v
    rw [← mulVec_mulVec, e2 a _ C, e2 a' _ C]
    split_ifs with h
    · rw [h, C.matrix_linear_eq_zero_lem_1474 (C.matrix_linear_lt_lem_158 _ v)]
    · rw [C.matrix_linear_eq_zero_lem_204 (C.matrix_linear_lt_lem_158 _ v) fun o => h (Subtype.ext (Rat.cast_injective o.symm)), zero_mulVec])
  have matrix_linear_eq_lem_13958 : ∀ a x, submoduleMatrixMatrixDef_2 (e a) * ad D.L ℝ x = ad D.L ℝ x * submoduleMatrixMatrixDef_2 (e a) := fun a x => by
    rw [e2 a _ C]
    exact C.absDef_436 C (φ := id) (fun a _ v h => by rw [mulVec_mulVec, matrix_linear_eq_lem_9346, ← mulVec_mulVec, h, mulVec_smul, id]) _
  have matrix_linear_prop_of_prime_lem_26 : Le 2 R (Fintype.card Q) := (x1.mul core_arithmetic_le_lem_5742).core_arithmetic_le_lem_78 (by simpa using witt_subspace_eq_lem_336)
  let π := (Fintype.equivFin (Option (Σ a : Q, Fin (μ a)))).symm
  refine ⟨_, CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b ?_, fun i => (π i).elim (1 - ∑ a, e a) fun p => e p.1, (g + g).factorial, Nat.factorial_pos _,
    CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b x1.core_arithmetic_eq_lem_178.mono, fun i => ?_, fun x h => ?_, fun y hy v p => ?_⟩
  · simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_fin]
    exact Le.add (Le.core_arithmetic_prop_lem_8 matrix_linear_prop_of_prime_lem_26.mono fun a _ => ((x1.core_arithmetic_eq_lem_178.mul core_arithmetic_le_lem_5742.mono).core_arithmetic_le_lem_78 (μ1 a)).mono) .abelian_heights_le_lem_14
  · beta_reduce
    obtain _ | p := π i
    · refine ⟨?_, fun x => ?_, fun x y => (MatrixLinearNs206.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (MatrixLinearNs206.core_arithmetic_prop_lem_8 (b.E 4) (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b matrix_linear_prop_of_prime_lem_26.mono)) e1) x y).matrix_linear_eq_lem_192 b⟩ <;>
        rw [Option.elim, e0]
      · simp [sub_mul, mul_sub, Finset.sum_mul_sum, complexAnalyticDef_42]
      · simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, matrix_linear_eq_lem_13958, one_mul, mul_one]
    · exact ⟨(complexAnalyticDef_42 _ _).trans (if_pos rfl), matrix_linear_eq_lem_13958 _, fun x y => (e1 _ x y).matrix_linear_eq_lem_192 b⟩
  · have h0 := h (π.symm none)
    have h1 := fun a => h (π.symm (some ⟨a, 0, core_arithmetic_ne_zero_lem_264 a⟩))
    simp only [π.apply_symm_apply, Option.elim] at h0 h1
    simpa [sub_mulVec, sum_mulVec, h1] using h0
  obtain ⟨C⟩ := linear_recurrence_eq_zero_of_submodule_matrix_lem_4 y hy
  obtain ⟨σ, o⟩ := on g _ m _ _ c D.mem y hy
  have core_arithmetic_eq_lem_15176 : ∑ a, submoduleMatrixMatrixDef_2 (e a) *ᵥ v = v := by
    rw [← C.sum_mem_lem_230 v]
    simp only [mulVec_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases z : C.E a *ᵥ v = 0
    · simp [z]
    obtain ⟨i, k, i0, core_arithmetic_le_lem_4728, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, r⟩ := linear_recurrence_le_lem c hy o (C.artin_galois_exists_of_submodule_lem (by
      rintro _ ⟨x, rfl⟩
      exact ⟨artinGaloisDef_26 c ℝ *ᵥ x, by simp only [mulVecLin_apply, mulVec_mulVec, matrix_linear_eq_lem_9346]⟩) _ v p) z (C.matrix_linear_lt_lem_158 a v)
    have r' : a = ((i / k : ℚ) : ℝ) := by rw [r]; push_cast; rfl
    rw [Finset.sum_eq_single ⟨_, (core_arithmetic_exists_lem_182 _).2 ⟨i, k, i0, core_arithmetic_le_lem_4728, linear_recurrence_eq_lem_476, linear_recurrence_eq_lem_486, rfl⟩⟩ (fun a' _ d => by
      rw [e2 a' _ C, C.matrix_linear_eq_zero_lem_204 (C.matrix_linear_lt_lem_158 _ v) fun o => d (Subtype.ext (Rat.cast_injective (o.symm.trans r')))]) (by simp), e2 _ _ C, ← r',
      C.matrix_linear_eq_zero_lem_1474 (C.matrix_linear_lt_lem_158 _ v)]
  rw [π.sum_comp fun o => artinGaloisDef_26 c ℝ *ᵥ submoduleMatrixMatrixDef_2 (o.elim (1 - ∑ a, e a) fun p => e p.1) *ᵥ v, Fintype.sum_option, Fintype.sum_sigma]
  simp only [Option.elim, e0, sub_mulVec, one_mulVec, sum_mulVec, core_arithmetic_eq_lem_15176, sub_self, mulVec_zero, zero_add, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  conv_rhs => rw [← core_arithmetic_eq_lem_15176, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e2 a _ C, C.matrix_linear_lt_lem_158, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  exact congrArg (· • _) (by exact_mod_cast μ2 a)
theorem sum_eq_lem_612 {j : ℕ} (A : Fin j → AbelianHeightsNs14 g ℝ) : (φ ℝ A).trace = ∑ i, (A i).trace := by
  rw [← trace_blockDiagonal]
  exact (e2 g j).symm.sum_comp fun p => blockDiagonal A p p
theorem MatrixLinearNs206.φ {j k : ℕ} {A : Fin j → AbelianHeightsNs14 g ℚ} (h : ∀ i, MatrixLinearNs206 k R (A i)) : MatrixLinearNs206 k R (φ ℚ A) := fun x y => by
  obtain ⟨⟨p, i⟩, rfl⟩ := (e2 g j).surjective x
  obtain ⟨⟨q, i'⟩, rfl⟩ := (e2 g j).surjective y
  rw [matrix_linear_eq_lem_12218]
  exact CombinatoricsGraphNs332.computable_eq_lem_50 _ (h i p q)

theorem core_arithmetic_eq_lem_42 (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) : IsMatrixLinearEqPred1098 := fun lin artin_galois_eq_lem_5126 D g m c R n s => by
  obtain ⟨j, mvpolyPolyDef_950, ε, q, q0, witt_subspace_eq_lem_336, h1, h2, h3⟩ := lin_indep_exists_lem lin on n s
  obtain ⟨y, u, ⟨hy, u1, core_arithmetic_eq_lem_20322⟩, wittMvpolyPolyDef_84⟩ := artin_galois_eq_lem_5126 D R n
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 core_arithmetic_eq_lem_20322
  choose τ hτ using fun i => on g _ m _ _ c D.mem _ (coreArithmeticDef_1216 (h1 i).1 (h1 i).2.1 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 hy)
  have b := n.1
  have l := CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 (show Fintype.card (Fin D.n) ≤ R by simpa using n.2.1.1)
  have core_arithmetic_le_lem_4728 : ∀ i, ε i * ε i = ε i := fun i => matrix_eq_lem_520 (by rw [matrix_eq_lem_2850, (h1 i).1])
  have core_arithmetic_le_lem_2850 : ∀ i x, ε i * ad D.L ℚ x = ad D.L ℚ x * ε i := fun i x => matrix_eq_lem_520 (by rw [matrix_eq_lem_2850, matrix_eq_lem_2850, ← matrix_eq_lem_2154, (h1 i).2.1])
  have matrix_linear_le_of_matrix_lem_2 : ∀ (e e' : CoreArithmeticNs1920 D.n ℚ) x x', (∀ x, e * ad D.L ℚ x = ad D.L ℚ x * e) → (∀ x, e' * ad D.L ℚ x = ad D.L ℚ x * e') →
      ad D.L ℚ (e *ᵥ x) *ᵥ e' *ᵥ x' = (e * e') *ᵥ ad D.L ℚ x *ᵥ x' := fun e e' x x' p p' => by
    rw [matrix_linear_eq_lem_4350 p, mulVec_mulVec, mul_assoc, ← p', ← mul_assoc, mulVec_mulVec]
  have core_arithmetic_le_lem_3670 : ∀ i x, (1 - ε i) * ad D.L ℚ x = ad D.L ℚ x * (1 - ε i) := fun i x => by rw [sub_mul, mul_sub, core_arithmetic_le_lem_2850, one_mul, mul_one]
  obtain ⟨P, W, p1, p2, core_arithmetic_ne_zero_lem_70⟩ : ∃ (P : Fin (m + D.n) → IsPolynomialRingsEqPred490 D.n ℚ) (W : Fin (m + D.n) → IsPolynomialRingsEqPred490 m ℚ), (∀ k l, ad D.L ℚ (P k) *ᵥ P l = 0) ∧
      (∀ k, (∀ i, CombinatoricsGraphNs332 0 (E 5 R) (P k i)) ∧ ∀ i, CombinatoricsGraphNs332 0 (E 5 R) (W k i)) ∧
      ∃ t : IsPolynomialRingsEqPred490 (m + D.n) ℝ, ∑ k, t k • matrix_linear_prop_of_prime_lem_26 (P k) = (2 : ℝ) • y ∧ ∑ k, t k • matrix_linear_prop_of_prime_lem_26 (W k) = c.t :=
    ⟨Fin.append 0 u, Fin.append (fun k i => if i = k then 1 else 0) 0, fun k l => by
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> refine Fin.addCases (fun l => ?_) (fun l => ?_) l <;> simp [sum_eq_zero_lem_176, u1],
      fun k => by
        refine Fin.addCases (fun k => ?_) (fun k => ?_) k <;> simp only [Fin.append_left, Fin.append_right]
        exacts [⟨fun _ => .computable_eq_lem_50 False .mvpoly_poly_eq_lem, fun _ => .computable_eq_lem_50 _ .mvpoly_poly_eq_lem⟩, ⟨fun i => .coreArithmeticDef_56 (wittMvpolyPolyDef_84 k i) le_rfl, fun _ => .computable_eq_lem_50 False .mvpoly_poly_eq_lem⟩],
      Fin.append c.t ((2 : ℝ) • a), by rw [← ha]; ext i; simp [Fin.sum_univ_add, matrix_linear_prop_of_prime_lem_26, Finset.mul_sum, mul_assoc], by
        ext i; simp [Fin.sum_univ_add, matrix_linear_prop_of_prime_lem_26, apply_ite]⟩
  obtain ⟨t, t1, t2⟩ := core_arithmetic_ne_zero_lem_70
  have sp : ∀ x w, PolynomialRingsNs660 (contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w) := fun x w => MatrixLinearNs642.B.submodule_iff_lem_164 c abs_mem_lem_390 _ ((MatrixLinearNs642.B.matrix_linear_iff_lem_690 c _).2 ⟨x, w, rfl⟩)
  have matrix_linear_le_lem_2338 : ∀ x : IsPolynomialRingsEqPred490 D.n ℚ, ∑ k, x k • φ ℚ (fun i => contDef_18 ℚ c (ε i *ᵥ Pi.single k 1)) = φ ℚ fun i => contDef_18 ℚ c (ε i *ᵥ x) := fun x => by
    simp only [← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, ← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ' x]
  have sr : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, ∑ k, x k • (φ ℚ fun i => contDef_18 ℚ c (ε i *ᵥ Pi.single k 1)).map (Rat.cast : ℚ → ℝ) =
      φ ℝ fun i => contDef_18 ℝ c (submoduleMatrixMatrixDef_2 (ε i) *ᵥ x) := fun x => by
    simp only [matrix_linear_prop_lem_1544 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum]
    refine congrArg _ (funext fun i => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, show ∀ z, (contDef_18 ℚ c z).map Rat.cast = contDef_18 ℝ c (matrix_linear_prop_of_prime_lem_26 z) from matrix_eq_lem_174 c, ← map_smul, ← map_sum]
    exact congrArg _ (funext fun k => by simp [matrix_linear_prop_of_prime_lem_26, submoduleMatrixMatrixDef_2, mulVec, dotProduct, Pi.single_apply, mul_comm])
  have cm : ∀ (A B : Fin j → IsPolynomialRingsEqPred490 D.n ℚ) w w', (∀ i, ad D.L ℚ (A i) *ᵥ B i = 0) → φ ℚ (fun i => contDef_18 ℚ c (A i) + submoduleZmodSubmoduleDef ℚ c w) *
      φ ℚ (fun i => contDef_18 ℚ c (B i) + submoduleZmodSubmoduleDef ℚ c w') = φ ℚ (fun i => contDef_18 ℚ c (B i) + submoduleZmodSubmoduleDef ℚ c w') * φ ℚ fun i => contDef_18 ℚ c (A i) + submoduleZmodSubmoduleDef ℚ c w :=
    fun A B w w' h => by
      rw [← map_mul, ← map_mul]
      exact congrArg _ (funext fun i => sub_eq_zero.1 ((MatrixLinearNs642.B.matrix_linear_eq_lem_2164 c _ _ _ _).trans (by rw [h, map_zero])))
  have hs : ∀ {κ : Type} [Fintype κ] {k} {x : κ → ℚ} {A : κ → AbelianHeightsNs14 g ℚ}, Fintype.card κ ≤ E 5 R → (∀ i, CombinatoricsGraphNs332 k (E 5 R) (x i)) →
      (∀ i a b, AbelianHeightsNs252 R (A i a b)) → MatrixLinearNs206 (k + 4) (E 5 R) (∑ i, x i • (A i).map (Rat.cast : ℚ → ℚ)) := fun l p p' =>
    MatrixLinearNs206.core_arithmetic_prop_lem_8 (b.E 5) l fun i => MatrixLinearNs206.smul (p i) fun _ _ => .coreArithmeticDef_56 (p' i _ _) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 _ _)
  have he : ∀ i, MatrixLinearNs206 0 (E 5 R) (ε i) := fun i x y => .coreArithmeticDef_56 ((h1 i).2.2 x y) le_rfl
  refine ⟨j * g, m + D.n, ⟨fun k => φ ℚ fun i => contDef_18 ℚ c (ε i *ᵥ Pi.single k 1),
    fun k => φ ℚ fun i => contDef_18 ℚ c ((1 - ε i) *ᵥ P k) + submoduleZmodSubmoduleDef ℚ c (W k), t, CoreArithmeticNs1418.U.matrixLinearDef_486 τ, Fintype.linearIndependent_iff.2 fun x h =>
      congrFun (h2 x fun i => lin_indep_inj_eq_lem_4 c ((congrFun (matrix_det_inj_eq_lem_6 _ ((matrix_linear_le_lem_2338 x).symm.trans (h.trans (map_zero _).symm))) i).trans (map_zero _).symm)),
    fun k l => ?_, fun k => (matrix_linear_iff_lem_674 _).2 fun i => by simpa using sp _ 0, fun k => (matrix_linear_iff_lem_674 _).2 fun i => sp _ _,
    fun k => ⟨fun l => by
      simpa only [map_zero, add_zero] using cm _ (fun i => ε i *ᵥ Pi.single l 1) (W k) 0 fun i => by
        rw [matrix_linear_le_of_matrix_lem_2 _ _ _ _ (core_arithmetic_le_lem_3670 i) (core_arithmetic_le_lem_2850 i), sub_mul, one_mul, core_arithmetic_le_lem_4728, sub_self, zero_mulVec],
      fun l => cm _ _ _ _ fun i => by rw [matrix_linear_le_of_matrix_lem_2 _ _ _ _ (core_arithmetic_le_lem_3670 i) (core_arithmetic_le_lem_3670 i), p1, mulVec_zero]⟩,
    matrix_linear_prop_of_matrix_abs_lem_6 fun i => (hτ i).1.1, (((matrix_linear_eq_lem_7998 _).1 _ (matrix_linear_prop_of_matrix_abs_lem_6 fun i => (hτ i).1.1)).2.2.2.2 _).2 ?_⟩, q, q0, CoreArithmeticNs1418.up witt_subspace_eq_lem_336,
    ⟨CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_eq_lem_192 b (.mul (.coreArithmeticDef_56 mvpolyPolyDef_950) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 1 s.1)))), CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (.add (.coreArithmeticDef_56 s.2.1) (.coreArithmeticDef_56 n.2.1.1))),
      fun k x y => artin_galois_le_lem_3564 ((MatrixLinearNs206.φ (fun i => hs l (fun x => CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 (b.E 5) (.coreArithmeticDef_56 l) fun z => (he i x z).mul (by
        rw [Pi.single_apply]; exact .computable_eq_lem_50 _ .mvpoly_poly_eq_lem)) s.2.2.1) x y).matrix_linear_eq_lem_192 b) (CoreArithmeticNs1418.up le_rfl),
      fun k x y => artin_galois_le_lem_3564 ((MatrixLinearNs206.φ (fun i => (hs l (fun x => CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 (b.E 5) (.coreArithmeticDef_56 l) fun z => (MatrixLinearNs206.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 (he i) x z).mul
        ((p2 k).1 z).mono) s.2.2.1).add (hs (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 5 (by simpa using s.2.1)) (p2 k).2 s.2.2.2).mono) x y).matrix_linear_eq_lem_192 b) (CoreArithmeticNs1418.up le_rfl)⟩,
    fun y hy v p => ?_⟩
  · rw [matrix_linear_le_lem_2338 fun s => D.L.c k s l, ← map_mul, ← map_mul, ← map_sub]
    refine congrArg _ (funext fun i => (matrix_linear_eq_lem_8188 c _ _).symm.trans (congrArg _ ?_))
    rw [matrix_linear_le_of_matrix_lem_2 _ _ _ _ (core_arithmetic_le_lem_2850 i) (core_arithmetic_le_lem_2850 i), core_arithmetic_le_lem_4728, matrix_linear_eq_lem_13338, matrixDef_478, Fintype.linearCombination_apply_single, one_smul, mulVec_single_one]
    rfl
  · rw [matrix_linear_mem_lem_1750 fun i => (hτ i).1.1, sr]
    simp only [matrix_linear_prop_lem_1544 _ (Rat.cast : ℚ → ℝ) Rat.cast_zero, ← map_smul, ← map_sum, ← map_add]
    refine congrArg _ (funext fun i => ?_)
    have r : submoduleMatrixMatrixDef_2 (1 - ε i) = 1 - submoduleMatrixMatrixDef_2 (ε i) := matrix_eq_lem_870 ▸ Matrix.map_sub _ Rat.cast_sub _ _
    simp only [(hτ i).2, MatrixLinearNs642.B.abs_exists_lem_170, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, show ∀ z w, (contDef_18 ℚ c z + submoduleZmodSubmoduleDef ℚ c w).map Rat.cast =
      contDef_18 ℝ c (matrix_linear_prop_of_prime_lem_26 z) + submoduleZmodSubmoduleDef ℝ c (matrix_linear_prop_of_prime_lem_26 w) from fun z w => (MatrixLinearNs642.B.matrix_linear_eq_lem_1430 _ _).trans (congrArg₂ (· + ·) (matrix_eq_lem_174 c z) (matrix_eq_lem_2822 c w)), smul_add,
      Finset.sum_add_distrib, ← matrix_eq_lem_1592, r, map_add]
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, t1, t2, add_assoc]
  · rw [MatrixLinearNs642.CombinatoricsGraphNs30.rho, sr, sq, ← map_mul, sum_eq_lem_612, ← smul_eq_mul (q : ℝ), ← dotProduct_smul, ← mulVec_smul, ← h3 y hy v p, mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have e : submoduleMatrixMatrixDef_2 (ε i) *ᵥ artinGaloisDef_26 c ℝ *ᵥ submoduleMatrixMatrixDef_2 (ε i) *ᵥ v = artinGaloisDef_26 c ℝ *ᵥ submoduleMatrixMatrixDef_2 (ε i) *ᵥ v := matrix_inj_exists_lem D.mem (by
      rw [matrix_linear_eq_lem_4350 (h1 i).2.1, (h1 i).2.1, matrix_linear_eq_lem_4350 (matrix_linear_eq_lem_9346 c), matrix_linear_eq_lem_4350 (h1 i).2.1, (h1 i).2.1, mul_assoc, mul_assoc, (h1 i).1])
    rw [Pi.mul_apply, ← coeff_tot_deg_eq_of_mvpoly_poly_lem_8, ← matrix_linear_eq_lem_9886, ← mulVec_mulVec, ← vecMul_transpose (submoduleMatrixMatrixDef_2 (ε i)) v, ← dotProduct_mulVec, vecMul_transpose,
      mulVec_mulVec _ _ (matrix_linear_mem_lem_2370 D.L ℝ), matrix_linear_eq_lem_3698 (h1 i).2.1, ← mulVec_mulVec, e]

end PureShimuraBounds.B
