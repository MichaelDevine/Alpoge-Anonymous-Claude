import Proofs.CoreArithmetic.MatrixLinearNs1772MatrixLinearNs1980
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208
import Proofs.CoreArithmetic.MatrixLinearNs806MatrixEq2002
set_option autoImplicit false
noncomputable section

namespace PureShimura.MatrixLinearNs1772.Q
open Matrix PureShimura.Z.ConvexMeasureSitesNs
open PolynomialRingsNs1684 (CoreArithmeticNs3878 Eqv ConvexMeasureSitesNs)
open W (coreArithmeticDef_224)
open PureShimura.MatrixLinearNs806 (core_arithmetic_dvd_lem_168 matrix_eq_lem_450 core_arithmetic_eq_lem_21510 matrix_eq_lem_2002 matrix_norm_iff_of_prime_lem)
variable {D : PolynomialRingsNs280} {n p E N q : ℕ} {g : CoreArithmeticNs1920 D.n ℚ} {A S : CoreArithmeticNs1920 n ℚ}

theorem ideal_prop_lem_46 (h : D.Hom D g) (d : g.det ≠ 0) : D.MatrixLinearNs62 D g := det_card_eq_lem_12 d.isUnit h.1 h.2
theorem matrix_eq_lem_202 : CoreArithmeticNs3878 q A ↔ 0 < q ∧ A.det ≠ 0 ∧ q • A ∈ MatrixLinearNs2774 n ∧ q • A⁻¹ ∈ MatrixLinearNs2774 n := by
  simp only [CoreArithmeticNs3878, Nat.cast_smul_eq_nsmul]
  exact and_congr_right' (and_congr_right' ⟨fun ⟨a, b, x, y⟩ => ⟨⟨a, x⟩, b, y⟩, fun ⟨⟨a, x⟩, b, y⟩ => ⟨a, b, x, y⟩⟩)
theorem matrix_linear_iff_lem_632 : Eqv p N A 1 ↔ ∃ j : ℕ, ∃ S ∈ MatrixLinearNs2774 n, p ^ j • (A - 1) = N • S := by
  simp only [Eqv, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
  exact exists_congr fun _ => ⟨fun ⟨a, x⟩ => ⟨_, ⟨a, rfl⟩, x⟩, fun ⟨_, ⟨a, e⟩, x⟩ => ⟨a, x.trans (congrArg _ e.symm)⟩⟩
theorem combinatorics_graph_mem_lem_178 (h : g ∈ ConvexMeasureGenNs D p E N) : D.MatrixLinearNs62 D g := ideal_prop_lem_46 h.1 h.2.1.choose_spec.2.2.1
theorem submoduleZmodDef_2 (γ : matrixLinearDef_768 n) : submoduleDef_162 γ ∈ MatrixLinearNs2774 n := ⟨γ.1, rfl⟩
theorem coprime_exists_lem_22 (γ : matrixLinearDef_768 n) : submoduleDef_162 γ * submoduleDef_162 γ⁻¹ = 1 := (map_mul (matrixMatrixDef_208 n) _ _).symm.trans ((congrArg _ γ.mul_inv).trans (map_one _))
theorem core_arithmetic_eq_of_prime_lem_4 (a : A ∈ MatrixLinearNs2774 n) (s : S ∈ MatrixLinearNs2774 n) (c : N.Coprime q) (e : q • A = N • S) : ∃ T ∈ MatrixLinearNs2774 n, A = N • T := by
  obtain ⟨x, y, h⟩ := Nat.isCoprime_iff_coprime.2 c
  refine ⟨_, add_mem (zsmul_mem a x) (zsmul_mem s y), ?_⟩
  rw [smul_add, smul_comm N y, ← e, ← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, mul_comm _ x, h, one_smul]
theorem matrix_eq_lem_864 {γ δ : matrixLinearDef_768 D.n} {M : ℕ} (a : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (b : δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M) (c : γ * δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N) (h : g ∈ ConvexMeasureGenNs D p E N) :
    submoduleDef_162 γ * g * submoduleDef_162 δ ∈ ConvexMeasureGenNs D p E N := by
  have i := det_eq_lem_328 (det_eq_lem_328 (core_arithmetic_mem_lem_410 a) (combinatorics_graph_mem_lem_178 h)) (core_arithmetic_mem_lem_410 b)
  obtain ⟨-, ⟨j, l, d⟩, e⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := matrix_eq_lem_202.1 d
  obtain ⟨m, S, s, e⟩ := matrix_linear_iff_lem_632.1 e
  obtain ⟨T, t, c⟩ := core_arithmetic_exists_lem_1254 (core_arithmetic_mem_lem_1012 c)
  replace c : submoduleDef_162 γ * submoduleDef_162 δ = 1 + N • T := (map_mul (matrixMatrixDef_208 _) _ _).symm.trans c
  refine ⟨i.2.2, ⟨j, l, matrix_eq_lem_202.2 ⟨q0, (det_mem_lem_28 i).ne_zero, ?_, ?_⟩⟩, matrix_linear_iff_lem_632.2 ⟨m, _, add_mem
    (mul_mem (mul_mem (submoduleZmodDef_2 γ) s) (submoduleZmodDef_2 δ)) (nsmul_mem t (p ^ m)), ?_⟩⟩
  · rw [← smul_mul_assoc, ← mul_smul_comm]
    exact mul_mem (mul_mem (submoduleZmodDef_2 γ) d1) (submoduleZmodDef_2 δ)
  · rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (coprime_exists_lem_22 γ), inv_eq_right_inv (coprime_exists_lem_22 δ), ← mul_smul_comm,
      ← smul_mul_assoc]
    exact mul_mem (submoduleZmodDef_2 _) (mul_mem d2 (submoduleZmodDef_2 _))
  · rw [smul_add, ← smul_mul_assoc, ← mul_smul_comm, ← e, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, mul_sub,
      sub_mul, mul_one, c]
    congr 1
    abel

theorem IsSubmoduleIffPred : IsFinrankPrimeValExistsPred := by
  intro D p E N pp c
  classical
  refine ⟨fun g h γ a => ⟨matrix_eq_lem_864 a (inv_mem a) (by rw [mul_inv_cancel]; exact one_mem _) h, fun b => ?_⟩, ?_⟩
  · have := matrix_eq_lem_864 b (one_mem _) (by rwa [mul_one]) h
    rwa [show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from map_one (matrixMatrixDef_208 _), mul_one] at this
  rcases eq_or_ne E 0 with rfl | PolynomialRingsNs1206
  · exact ⟨∅, Nat.zero_le _, by simp, fun g ⟨_, ⟨j, l, _⟩, _⟩ => ((pow_pos pp.pos j).not_ge l).elim⟩
  obtain ⟨j, l, d⟩ : ∃ j, p ^ j ≤ E ∧ ∀ g ∈ ConvexMeasureGenNs D p E N, p ^ j • g ∈ MatrixLinearNs2774 _ ∧ ∃ B, matrixMatrixDef_208 _ B = p ^ j • g⁻¹ :=
    ⟨Nat.log p E, Nat.pow_log_le_self p PolynomialRingsNs1206, fun g ⟨_, ⟨j, l, d⟩, _⟩ => by
      obtain ⟨i, e⟩ := Nat.exists_eq_add_of_le' (Nat.le_log_of_pow_le pp.one_lt l)
      rw [e, pow_add, mul_smul, mul_smul]
      exact ⟨nsmul_mem (matrix_eq_lem_202.1 d).2.2.1 _, nsmul_mem (matrix_eq_lem_202.1 d).2.2.2 _⟩⟩
  choose! d B hB using d
  have q0 := pow_pos pp.pos j
  haveI : NeZero (p ^ j * p ^ j) := ⟨by positivity⟩
  let κ := fun g => (B g).map (Int.castRingHom (ZMod (p ^ j * p ^ j)))
  refine ⟨(Finset.univ.filter fun b => ∃ g ∈ ConvexMeasureGenNs D p E N, κ g = b).image (Function.invFunOn κ (ConvexMeasureGenNs D p E N)),
    Finset.card_image_le.trans ((Finset.card_le_univ _).trans ?_), fun g h => ?_, fun g h => ?_⟩
  · rw [show Fintype.card (CoreArithmeticNs1920 D.n (ZMod (p ^ j * p ^ j))) = ((p ^ j * p ^ j) ^ D.n) ^ D.n by
      simp [Matrix, ZMod.card], ← pow_mul, ← sq, ← sq, ← pow_mul (p ^ j)]
    exact Nat.pow_le_pow_left l _
  · obtain ⟨b, m, rfl⟩ := Finset.mem_image.1 h
    exact Function.invFunOn_mem (Finset.mem_filter.1 m).2
  obtain ⟨h₀, e⟩ := Function.invFunOn_pos (f := κ) ⟨g, h, rfl⟩
  refine Exists.imp (fun γ a => ⟨a.1, _, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, g, h, rfl⟩), a.2⟩)
    (?_ : ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 N, g = submoduleDef_162 γ * Function.invFunOn κ (ConvexMeasureGenNs D p E N) (κ g))
  generalize Function.invFunOn κ (ConvexMeasureGenNs D p E N) (κ g) = g₀ at h₀ e
  obtain ⟨W, w, e⟩ := core_arithmetic_iff_lem_728.1 (matrix_norm_iff_of_prime_lem.2 e)
  rw [hB g h, hB g₀ h₀, mul_smul, ← smul_add] at e
  have u := det_mem_lem_28 (combinatorics_graph_mem_lem_178 h₀)
  obtain ⟨m, S, s, e1⟩ := matrix_linear_iff_lem_632.1 h.2.2
  obtain ⟨m₀, S₀, s₀, e2⟩ := matrix_linear_iff_lem_632.1 h₀.2.2
  obtain ⟨T, t, matrix_linear_eq_lem_9940⟩ := core_arithmetic_eq_of_prime_lem_4 (A := g * g₀⁻¹ - 1) (q := p ^ m * p ^ m₀ * p ^ j) (by
      rw [matrix_linear_eq_lem_11028 q0 e, mul_add, mul_nonsing_inv _ (det_mem_lem_28 (combinatorics_graph_mem_lem_178 h)), add_sub_cancel_left, mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem (d g h) w) (mul_mem (sub_mem (nsmul_mem s (p ^ m₀)) (nsmul_mem s₀ (p ^ m))) ⟨_, hB g₀ h₀⟩)
    (by rw [← pow_add, ← pow_add]; exact c.pow_right _) (by
      rw [← smul_mul_assoc, smul_sub N, smul_comm N, smul_comm N, ← e1, ← e2, smul_comm (p ^ m₀), ← smul_sub, ← smul_sub,
        smul_smul, smul_mul_smul_comm, sub_sub_sub_cancel_right, sub_mul, mul_nonsing_inv _ u])
  obtain ⟨γ, a, b⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (combinatorics_graph_mem_lem_178 h) (det_eq_lem_346 (combinatorics_graph_mem_lem_178 h₀))) t (eq_add_of_sub_eq' matrix_linear_eq_lem_9940)
  exact ⟨γ, a, by rw [b, nonsing_inv_mul_cancel_right _ _ u]⟩

theorem core_arithmetic_eq_lem_12858 {R : Type} [Ring R] {a b u u' s t : R} (h : a = b * u + s) (h' : u * u' = 1 + t) : b = a * u' - s * u' - b * t := by
  rw [h, add_mul, mul_assoc, h']; noncomm_ring

theorem polynomial_rings_eq_lem_5700 (pc : MatrixLinearNs806.TensorLiouvilleNs122) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) : IsArtinGaloisExistsPred218 := by
  intro D C σ y u p E N _ ⟨MatrixLinearNs996, MatrixLinearNs1366, _⟩ mk α h
  obtain ⟨u', wf, mk', fl⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ y y u mk).1
  obtain ⟨x, v, m, c⟩ := ((C.lin N _ _ _ _ MatrixLinearNs996 MatrixLinearNs1366 mk').choose_spec.2 _ (h.1.2 y (C.wf _ _ _ _ mk).1)).1
  obtain ⟨β, i, ⟨d, A, B, d0, hA, hB, abs_exists_lem_148⟩, rfl, -⟩ := hk D D _ _ _ α y y x u' v (pc D D C C) (combinatorics_graph_mem_lem_178 h) mk' m
  refine ⟨β, ?_, (fl N MatrixLinearNs996 _ _).2 ⟨v, m, c⟩⟩
  obtain ⟨v', -, core_arithmetic_iff_lem_206⟩ := C.inv _ _ _ _ m
  obtain ⟨e, B', -, e0, hB', -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_184 β⁻¹ 0
  have M0 : 0 < d * (N * e) := by positivity
  have val_iff_lem_160 : N ∣ d * (N * e) := (dvd_mul_right N e).mul_left d
  obtain ⟨S, s, linear_recurrence_eq_lem_486⟩ := core_arithmetic_iff_lem_728.1 (abs_exists_lem_148 _ M0)
  obtain ⟨T, t, linear_recurrence_eq_lem_500⟩ := core_arithmetic_exists_lem_1254 (wf.inv _ M0).1
  obtain ⟨T', t', linear_recurrence_eq_lem_320⟩ := core_arithmetic_exists_lem_1254 (matrix_eq_lem_2002 (core_arithmetic_iff_lem_206 _ M0))
  obtain ⟨W, w, linear_recurrence_eq_lem_844⟩ := core_arithmetic_iff_lem_728.1 (core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 ((C.wf _ _ _ _ m).2.2.2.1 N _ M0 val_iff_lem_160)) (core_arithmetic_dvd_lem_168 c (wf.core_arithmetic_ne_zero_lem_468 N _ M0 val_iff_lem_160).2))
  rw [Nat.cast_smul_eq_nsmul] at hA hB hB'
  rw [map_mul, map_mul, show matrixMatrixDef_208 _ A = _ from hA, show matrixMatrixDef_208 _ B = _ from hB, mul_smul_comm, smul_mul_assoc, mul_smul,
    ← smul_add] at linear_recurrence_eq_lem_486
  replace linear_recurrence_eq_lem_486 := matrix_linear_eq_lem_11028 d0 linear_recurrence_eq_lem_486
  rw [map_mul] at linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  have z := fun A : CoreArithmeticNs1920 D.n ℤ => (matrixMatrixDef_208 D.n).mem_range_self A
  have mvpoly_poly_eq_lem_1986 : d • β ∈ MatrixLinearNs2774 _ := ⟨B, hB⟩
  have polynomial_rings_eq_lem_4406 : e • β⁻¹ ∈ MatrixLinearNs2774 _ := ⟨B', hB'⟩
  have matrix_linear_mem_lem_1776 := z (u (d * (N * e)))
  have matrix_linear_ne_zero_lem_38 := z (u' (d * (N * e)))
  have matrix_linear_mem_lem_616 := z (v (d * (N * e)))
  have polynomialRingsDef_754 := z (v' (d * (N * e)))
  generalize matrixMatrixDef_208 _ (u _) = U at linear_recurrence_eq_lem_500 matrix_linear_mem_lem_1776
  generalize matrixMatrixDef_208 _ (u' _) = U' at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_844 matrix_linear_ne_zero_lem_38
  generalize matrixMatrixDef_208 _ (v _) = V at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 matrix_linear_mem_lem_616
  generalize matrixMatrixDef_208 _ (v' _) = V' at linear_recurrence_eq_lem_320 polynomialRingsDef_754
  obtain ⟨R, r, f1⟩ : ∃ R ∈ MatrixLinearNs2774 D.n, β = V * α * U - N • R := ⟨_, nsmul_mem (add_mem (mul_mem s matrix_linear_mem_lem_1776) (mul_mem mvpoly_poly_eq_lem_1986 t)) e,
    (core_arithmetic_eq_lem_12858 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500).trans (by simp only [smul_add, smul_mul_assoc, mul_smul_comm, smul_smul, sub_sub, mul_comm d, mul_assoc N])⟩
  have matrixLinearDef_96 := det_mem_lem_28 (combinatorics_graph_mem_lem_178 h)
  obtain ⟨-, ⟨j, l, deriv_norm_integral_le_lem_2⟩, ev⟩ := h
  obtain ⟨q0, -, d1, d2⟩ := matrix_eq_lem_202.1 deriv_norm_integral_le_lem_2
  obtain ⟨m, Y, hY, ev⟩ := matrix_linear_iff_lem_632.1 ev
  refine ⟨i.2.2, ⟨j, l, matrix_eq_lem_202.2 ⟨q0, (det_mem_lem_28 i).ne_zero, ?_, ?_⟩⟩, matrix_linear_iff_lem_632.2 ⟨m, _, add_mem (mul_mem (mul_mem matrix_linear_mem_lem_616 hY) matrix_linear_mem_lem_1776)
    (nsmul_mem (sub_mem (add_mem (nsmul_mem t (d * e)) (mul_mem w matrix_linear_mem_lem_1776)) r) (p ^ m)), ?_⟩⟩
  · rw [f1, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem matrix_linear_mem_lem_616 d1) matrix_linear_mem_lem_1776) (nsmul_mem (nsmul_mem r _) _)
  · have f2 : (U' + N • (e • β⁻¹ * S)) * α⁻¹ = β⁻¹ * V + 0 := by
      rw [add_zero, ← mul_nonsing_inv_cancel_right _ (β⁻¹ * V) matrixLinearDef_96, mul_assoc β⁻¹, linear_recurrence_eq_lem_486, mul_add,
        nonsing_inv_mul_cancel_left _ _ (det_mem_lem_28 i), mul_smul_comm, mul_smul, smul_mul_assoc]
    have linear_recurrence_eq_lem_228 : β⁻¹ * (d * (N * e)) • T' = (d * N) • (e • β⁻¹ * T') := by
      rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    have linear_recurrence_eq_lem_836 := core_arithmetic_eq_lem_12858 f2 linear_recurrence_eq_lem_320
    rw [linear_recurrence_eq_lem_228, zero_mul, sub_zero] at linear_recurrence_eq_lem_836
    generalize e • β⁻¹ = Z at linear_recurrence_eq_lem_836 polynomial_rings_eq_lem_4406
    rw [linear_recurrence_eq_lem_836, smul_sub, ← smul_mul_assoc, ← mul_smul_comm]
    exact sub_mem (mul_mem (mul_mem (add_mem matrix_linear_ne_zero_lem_38 (nsmul_mem (mul_mem polynomial_rings_eq_lem_4406 s) _)) d2) polynomialRingsDef_754) (nsmul_mem (nsmul_mem (mul_mem polynomial_rings_eq_lem_4406 t') _) _)
  · rw [smul_add N, ← smul_mul_assoc, ← mul_smul_comm, ← ev, mul_smul_comm, smul_mul_assoc, smul_comm N, ← smul_add, f1, mul_sub,
      sub_mul, mul_one, smul_sub N, smul_add N, smul_smul, mul_left_comm N, ← smul_mul_assoc, ← sub_eq_of_eq_add' linear_recurrence_eq_lem_844,
      ← sub_eq_of_eq_add' linear_recurrence_eq_lem_500, sub_mul]
    congr 1
    abel

end PureShimura.MatrixLinearNs1772.Q
