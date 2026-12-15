import Proofs.ArtinGalois.MatrixLinearNs1854MatrixLinearEq
import Proofs.MatrixLinear.MatrixLinearNs790MatrixLinearLt

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.MatrixLinearNs1854
open Matrix Complex MatrixLinearNs790
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev matrix_linear_exists_lem_470 (N : ℕ) : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem matrix_zmod_iff_lem_8 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} : MatrixLinearNs2372.TensorLiouvilleNs68 N A B ↔ matrix_linear_exists_lem_470 N A = matrix_linear_exists_lem_470 N B := by
  rw [← Matrix.ext_iff]
  exact forall₂_congr fun i j => dvd_sub_comm.trans (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ N).symm

theorem matrix_linear_eq_lem_9064 {N N' : ℕ} {A B : AbelianHeightsNs14 g ℤ} (d : N ∣ N') (h : MatrixLinearNs2372.TensorLiouvilleNs68 N' A B) : MatrixLinearNs2372.TensorLiouvilleNs68 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)

theorem matrix_linear_eq_lem_6084 (k : ℤ) (z : ℂ) : ex (k / z) = ex (1 / z) ^ k := by
  rw [ex, ex, ← exp_int_mul]
  congr 1
  ring

theorem matrix_linear_eq_lem_3244 (E : AbelianHeightsNs14 g ℤ) (N : ℕ) (a b : artinGaloisDef_1040 g → ℤ) :
    complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) / 2) = ex (1 / (2 * N ^ 2 : ℕ)) ^ (a ⬝ᵥ E *ᵥ b) := by
  have : artinGaloisDef_26 E (matrix_linear_exists_lem N a) (matrix_linear_exists_lem N b) = (a ⬝ᵥ E *ᵥ b : ℤ) / N ^ 2 := by
    simp only [artinGaloisDef_26, matrix_linear_exists_lem, dotProduct, mulVec, map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [← matrix_linear_eq_lem_6084, this, complexAnalyticDef_42, ex]
  congr 2
  push_cast
  ring

theorem matrix_linear_eq_zero_lem_934 (E : AbelianHeightsNs14 g ℤ) (N : ℕ) (θ : (artinGaloisDef_1040 g → ℝ) → ℂ) : SchemesCurvesNs116 E (matrix_linear_exists_lem N 0) θ = θ := by
  ext p
  simp [SchemesCurvesNs116, show matrix_linear_exists_lem N (0 : artinGaloisDef_1040 g → ℤ) = 0 from funext fun i => by simp [matrix_linear_exists_lem], artinGaloisDef_26, complexAnalyticDef_42]

theorem matrix_linear_eq_lem_10000 (d : IsArtinGaloisMemPred32) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (N : ℕ) (a : artinGaloisDef_1040 g → ℤ) :
    (mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N) = IsArtinGaloisLePred46 τ (matrix_linear_exists_lem N a) := by
  rw [← ((d g).2 τ h).2]
  congr 1
  ext i
  simp [matrix_linear_exists_lem]

theorem matrix_linear_eq_lem_14048 (d : IsArtinGaloisMemPred32) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) (M : ℕ) (c : MatrixLinearNs1568 g M) :
    matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = IsArtinGaloisLePred46 τ (matrix_linear_exists_lem M fun i => (c i : ℕ)) := by
  rw [← matrix_linear_eq_lem_10000 d h, matrix_linear_eq_zero_of_mvpoly_poly_lem_124]
  simp

theorem coreArithmeticDef_2204 (val_fld_3346 : PolynomialRingsNs1912) (val_lt_lem_128 : IsFinrankExistsPred106) (d : IsArtinGaloisMemPred32) : ArtinGaloisNs2546 := by
  intro g σ τ u N mk MatrixLinearNs996
  refine ⟨⟨?_, fun a b => ?_⟩, fun 𝔩 hl => ?_⟩
  · obtain ⟨κ, -, h⟩ := mk.val
    exact ⟨κ, 0, fun a => by rw [matrix_linear_eq_zero_lem_934, ← matrix_linear_eq_lem_10000 d mk.src, ← matrix_linear_eq_lem_10000 d mk.src, h N _ (by positivity) dvd_rfl]⟩
  · obtain ⟨k, h1, h2⟩ := mk.mul (2 * N ^ 2) (by positivity)
    obtain ⟨m, hm⟩ := matrix_eq_lem_1104.1 h2
    have z := artin_galois_eq_lem_9808 (n := 2 * N ^ 2) (by positivity)
    rw [matrix_linear_eq_lem_3244, matrix_linear_eq_lem_3244, map_zpow₀, h1, matrix_linear_eq_lem_6084, ← _root_.zpow_mul, ← vecMul_transpose (u _) a, ← dotProduct_mulVec,
      mulVec_mulVec, mulVec_mulVec, mul_neg, neg_mul, hm, neg_add, ← smul_neg, ← smul_neg, add_mulVec, smul_mulVec,
      smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, zpow_add₀ (z.ne_zero (by positivity)),
      smul_eq_mul, smul_eq_mul, _root_.zpow_mul _ (_ : ℕ), zpow_natCast, z.pow_eq_one, _root_.one_zpow, mul_one]
  · obtain ⟨h_step_hyp_27536, t, matrix_deriv_coeff_eq_lem, fr, -, le, -⟩ := (val_lt_lem_128 g σ τ τ u mk).2 𝔩 hl.1
    obtain rfl : h_step_hyp_27536 = 𝔩 := LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_eq
      (((val_fld_3346 g h_step_hyp_27536 τ).2 t).2.2 𝔩 τ hl.1.1 (hl.2.2 ▸ fun x hx =>
        ⟨hx.1, Submodule.span_mono (Set.image_mono (le hl.2.1)) hx.2⟩)) fr)
    exact matrix_deriv_coeff_eq_lem N MatrixLinearNs996

theorem sum_eq_lem_26 (base : IsConvexMeasureEqPred2) (a1 : IsArtinGaloisExistsPred268) (polynomial_rings_le_lem_1128 : IsArtinGaloisMemPred24) (d : IsArtinGaloisMemPred32) (c2 : MatrixStruct112) : CoreArithmeticNs3954 := by
  intro g
  refine matrix_linear_le_lem_522 (matrix_linear_eq_lem_3854 (base g 1 one_pos) (a1 g)) ?_
  rintro M hM ⟨⟨val_fld_1812, 𝒯, B⟩, a1⟩ τ k σ hk hσ
  obtain ⟨τ', u, mk, l, hu, hl⟩ := a1 σ τ hk.1
  have z : IsPrimitiveRoot (ex (1 / (2 * M ^ 2))) (2 * M ^ 2) := by
    exact_mod_cast artin_galois_eq_lem_9808 (n := 2 * M ^ 2) (by positivity)
  rw [hσ _ (linear_recurrence_mem_of_coeff_val_lem hM hk.2.2.1 ((z.pow_eq_one_iff_dvd _).2 ⟨4, by ring⟩)), matrix_linear_eq_lem_6084] at hl
  have dl := (z.zpow_eq_one_iff_dvd (l - 1)).1 (by
    rw [zpow_sub_one₀ (z.ne_zero (by positivity)), ← hl, mul_inv_cancel₀ (z.ne_zero (by positivity))])
  have u1 : MatrixLinearNs2372.TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 := by
    rw [hu, ← fromBlocks_one]
    rintro (i | i) (j | j)
    · exact (dl.mul_right ((1 : Matrix _ _ ℤ) i j)).trans (dvd_of_eq (sub_one_mul _ _))
    all_goals simp [-fromBlocks_one]
  obtain ⟨κ, h_ne_zero_hyp_520, h⟩ := mk.val
  replace h : ∀ c, σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c) = κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c := fun c => by
    have p := (c2 _ _ _ _ ((d g).2 τ' mk.tgt).1).1 M hM 0
    rw [matrix_linear_eq_zero_lem_934] at p
    rw [matrix_linear_eq_lem_14048 d hk.1, matrix_linear_eq_lem_14048 d mk.tgt, ← matrix_linear_eq_lem_10000 d hk.1, h M _ (by positivity) dvd_rfl, matrix_linear_eq_lem_10000 d mk.tgt, ← p, ← p]
    obtain ⟨m, hm⟩ := matrix_eq_lem_1104.1 u1
    congr 2
    ext i
    rw [hm, add_mulVec, smul_mulVec, one_mulVec, zmodZmodDef, zmodZmodDef, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
      Int.cast_mul, Int.cast_natCast (2 * M ^ 2), ZMod.natCast_self, zero_mul, add_zero]
  obtain ⟨T, hT, MatrixLinearNs2180⟩ := B.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ hk.1
  obtain ⟨c₀, hc⟩ := Finset.card_pos.1 (B.card T hT ▸ (by positivity) : 0 < T.card)
  have n0 := Finset.prod_ne_zero_iff.1 MatrixLinearNs2180 c₀ hc
  have n1 := (map_ne_zero σ).2 n0
  obtain ⟨γ, hγ, rfl⟩ := B.sep τ' mk.tgt τ hk.1 ⟨κ * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ / σ (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀), div_ne_zero (mul_ne_zero h_ne_zero_hyp_520 n0) n1, funext fun c => by
    have := hσ _ (hk.2.2.2 c₀ c)
    rw [artin_galois_eq_lem_56, map_div₀, h c, div_eq_div_iff n1 n0] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination -this⟩
  have h_eq_hyp_5336 := (B.polynomial_rings_prop_of_mvpoly_poly_lem_702 γ hγ).imp (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2)) (matrix_linear_eq_lem_9064 (val_fld_1812.mul_left 2))
  have core_arithmetic_le_lem_3474 : 4 ∣ 2 * M ^ 2 := (val_fld_1812.pow two_ne_zero).mul_left 2
  have u4 := (matrix_zmod_iff_lem_8.1 (mk.core_arithmetic_ne_zero_lem_468 4 _ (by positivity) core_arithmetic_le_lem_3474)).trans (matrix_zmod_iff_lem_8.1 (matrix_linear_eq_lem_9064 core_arithmetic_le_lem_3474 u1))
  refine ⟨_, (polynomial_rings_le_lem_1128 g).1 σ _ _ _ _ _ _ mk ((polynomial_rings_le_lem_1128 g).2 γ τ' mk.tgt h_eq_hyp_5336), ?_⟩
  simpa only [matrix_zmod_iff_lem_8, map_mul, u4, map_one, mul_one] using h_eq_hyp_5336

theorem prime_spectrum_ideal_norm_ideal_le_lem_2 {R n : Type} [CommRing R] [Fintype n] [DecidableEq n] {U V x x' y y' ω : Matrix n n R} {k : ℤ}
    (hω : ω * ω = -1) (hk : Uᵀ * ω * U = k • ω) (hV : V * U = 1) (hx : U * x = x' * U) (hy : U * y = y' * U) :
    (x'ᵀ * ω * y' * ω).trace = (xᵀ * ω * y * ω).trace := by
  have hU := mul_eq_one_comm.1 hV
  obtain rfl : U * x * V = x' := by rw [hx, mul_assoc, hU, mul_one]
  obtain rfl : U * y * V = y' := by rw [hy, mul_assoc, hU, mul_one]
  have e1 : k • V = -(ω * (Uᵀ * ω)) := by
    rw [← mul_one (Uᵀ * ω), ← hU, ← mul_assoc _ U, hk, smul_mul_assoc, mul_smul_comm, ← mul_assoc, hω, neg_one_mul,
      smul_neg, neg_neg]
  have e2 : k • V * (ω * Vᵀ) = ω := by
    rw [e1, neg_mul, mul_assoc, mul_assoc, ← mul_assoc ω ω, hω, neg_one_mul, mul_neg, ← transpose_mul, hV,
      transpose_one, mul_neg, mul_one, neg_neg]
  calc _ = (Vᵀ * (xᵀ * (Uᵀ * ω * U) * y * (V * ω))).trace := by simp only [transpose_mul, mul_assoc]
    _ = (xᵀ * ω * y * (k • V * (ω * Vᵀ))).trace := by
      rw [trace_mul_comm, hk]
      simp only [mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = _ := by rw [e2]

theorem matrix_linear_exists_lem_1246 {u u' : ℕ → AbelianHeightsNs14 g ℤ} (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs2372.TensorLiouvilleNs68 N (u N) (u N'))
    (core_arithmetic_iff_lem_206 : ∀ N, 0 < N → MatrixLinearNs2372.TensorLiouvilleNs68 N (u' N * u N) 1) {ψ : AbelianHeightsNs14 g ℤ} {φ : AbelianHeightsNs14 g ℚ} (h : CoreArithmeticNs2200 u u (combinatoricsGraphDef_32 ψ) φ) :
    ∃ ψ', combinatoricsGraphDef_32 ψ' = φ ∧ ∀ N, 0 < N → MatrixLinearNs2372.TensorLiouvilleNs68 N (u N * ψ) (ψ' * u N) := by
  obtain ⟨D, A, B, CoreArithmeticNs646, hA, hB, h⟩ := h
  obtain rfl : A = (D : ℤ) • ψ := matrix_eq_lem_362 (hA.trans (matrix_eq_lem_2158 D ψ).symm)
  obtain ⟨m, rfl⟩ : ∃ m, B = (D : ℤ) • m := by
    have a := matrix_zmod_iff_lem_8.1 (h D CoreArithmeticNs646)
    have b := mul_eq_one_comm.1 ((map_mul _ _ _).symm.trans ((matrix_zmod_iff_lem_8.1 (core_arithmetic_iff_lem_206 D CoreArithmeticNs646)).trans (map_one _)))
    have c : matrix_linear_exists_lem_470 D ((D : ℤ) • ψ) = matrix_linear_exists_lem_470 D 0 := matrix_zmod_iff_lem_8.1 (matrix_eq_lem_1104.2 ⟨ψ, (zero_add _).symm⟩)
    rw [map_mul, map_mul, c, map_zero, mul_zero] at a
    simpa using matrix_eq_lem_1104.1 (matrix_zmod_iff_lem_8.2 (show matrix_linear_exists_lem_470 D B = matrix_linear_exists_lem_470 D 0 by
      rw [← mul_one (matrix_linear_exists_lem_470 D B), ← b, ← mul_assoc, ← a, zero_mul, map_zero]))
  refine ⟨m, smul_right_injective _ (show (D : ℚ) ≠ 0 by positivity) ((matrix_eq_lem_2158 D m).symm.trans hB), fun N MatrixLinearNs996 => ?_⟩
  rw [matrix_zmod_iff_lem_8, map_mul, map_mul, matrix_zmod_iff_lem_8.1 (core_arithmetic_ne_zero_lem_468 N (D * N) (by positivity) (dvd_mul_left _ _)), ← map_mul, ← map_mul,
    ← matrix_zmod_iff_lem_8]
  intro i j
  have := h (D * N) (by positivity) i j
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul] at this
  exact (mul_dvd_mul_iff_left (by positivity)).1 this

theorem matrix_linear_lt_lem_14 (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {x : AbelianHeightsNs14 g ℤ} (c : artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x) * artinGaloisDef_132 τ)
    (hx : x ≠ 0) : 0 < -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  obtain ⟨sq, -, p, -⟩ := (l1 g).1 τ h
  have := matrix_linear_lt_of_matrix_lem_10 p p.inv fun h : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x) = 0 => hx (matrix_eq_lem_362 (matrix_eq_lem_520 (h.trans (map_zero (matrixDef_730.comp matrixDef_170)).symm)))
  have iq : (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J _ ℝ) := inv_eq_right_inv (by
    rw [matrixMatrixDef_250, neg_mul_neg, mul_assoc, ← mul_assoc (artinGaloisDef_132 τ), sq, neg_one_mul, mul_neg, J_squared, neg_neg])
  have combinatoricsGraphDef_306 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (J (Fin g) ℤ)) = J _ ℝ := by
    ext (i | i) (j | j) <;> simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_106, J, one_apply] <;> split_ifs <;> simp
  rw [iq, matrixMatrixDef_250, mul_neg, mul_neg, neg_mul, neg_mul, neg_neg, mul_assoc _ _ (submoduleMatrixMatrixDef_2 _), mul_assoc (J _ ℝ), c,
    mul_assoc, mul_assoc, mul_assoc, ← mul_assoc (artinGaloisDef_132 τ), sq, neg_one_mul, mul_neg, mul_neg, mul_neg, trace_neg, ← combinatoricsGraphDef_306,
    show (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x))ᵀ = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 xᵀ) from rfl, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, ← matrix_eq_lem_1324, ← matrix_eq_lem_1324, ← matrix_eq_lem_1324, matrix_eq_lem_1640,
    matrix_eq_lem_2728, ← mul_assoc, ← mul_assoc] at this
  exact_mod_cast this

theorem zmod_eq_lem_1162 {a b : ℤ} (h : ∀ n : ℕ, 0 < n → (a : ZMod n) = b) : a = b :=
  (sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    (h ((b - a).natAbs + 1) (by omega))) (by omega))).symm

theorem zmod_eq_lem_180 {n : ℕ} {k : ℤ} {u v x x' y y' : AbelianHeightsNs14 g ℤ} (hk : MatrixLinearNs2372.TensorLiouvilleNs68 n (uᵀ * J _ ℤ * u) (k • J _ ℤ))
    (core_arithmetic_eq_lem_15176 : MatrixLinearNs2372.TensorLiouvilleNs68 n (v * u) 1) (hx : MatrixLinearNs2372.TensorLiouvilleNs68 n (u * x) (x' * u)) (hy : MatrixLinearNs2372.TensorLiouvilleNs68 n (u * y) (y' * u)) :
    (((x'ᵀ * J (Fin g) ℤ * y' * J (Fin g) ℤ).trace : ℤ) : ZMod n) = ((xᵀ * J (Fin g) ℤ * y * J (Fin g) ℤ).trace : ℤ) := by
  have t : ∀ x : AbelianHeightsNs14 g ℤ, ((x.trace : ℤ) : ZMod n) = (matrix_linear_exists_lem_470 n x).trace := fun x =>
    AddMonoidHom.map_trace (Int.castRingHom (ZMod n)) x
  have r : ∀ x : AbelianHeightsNs14 g ℤ, matrix_linear_exists_lem_470 n xᵀ = (matrix_linear_exists_lem_470 n x)ᵀ := fun _ => rfl
  simp only [matrix_zmod_iff_lem_8, t, r, map_mul, map_zsmul, map_one] at hk core_arithmetic_eq_lem_15176 hx hy ⊢
  exact prime_spectrum_ideal_norm_ideal_le_lem_2 (by rw [← map_mul, J_squared, map_neg, map_one]) hk core_arithmetic_eq_lem_15176 hx hy

theorem coreArithmeticDef_14 (l1 : coefficientNorm) (a3 : IsArtinGaloisExistsPred34) (linear_recurrence_eq_lem_96 : artinGaloisDef_144) : MatrixLinearNs68 := by
  intro g σ τ u mk h4 N MatrixLinearNs996 ψ hψ
  obtain ⟨⟨u', -, core_arithmetic_iff_lem_206⟩, a3⟩ := a3 g σ τ τ u mk
  let A : AddSubgroup (AbelianHeightsNs14 g ℤ) := ((Subring.centralizer {artinGaloisDef_132 τ}).comap (matrixDef_730.comp matrixDef_170)).toAddSubgroup
  have hA : ∀ x, x ∈ A ↔ artinGaloisDef_132 τ * submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x) = submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 x) * artinGaloisDef_132 τ := fun x => forall_eq
  clear_value A
  have : ∀ x : A, ∃ y : A, ∀ N, 0 < N → MatrixLinearNs2372.TensorLiouvilleNs68 N (u N * x.1) (y.1 * u N) := fun x => by
    obtain ⟨φ, l, c⟩ := a3 _ ((hA x).1 x.2)
    obtain ⟨y, rfl, h⟩ := matrix_linear_exists_lem_1246 mk.core_arithmetic_ne_zero_lem_468 core_arithmetic_iff_lem_206 l
    exact ⟨⟨y, (hA y).2 c⟩, h⟩
  choose ρ hρ using this
  let B : A →+ A →+ ℤ := .mk' (fun x => .mk' (fun y => -(x.1ᵀ * J _ ℤ * y.1 * J _ ℤ).trace) fun y z => by
    rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add]) fun x z => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, AddSubgroup.coe_add, transpose_add, add_mul,
        trace_add, neg_add]
  have := linear_recurrence_eq_lem_96 A B ρ (fun x y => congrArg Neg.neg ?_) (fun x hx => ?_) (fun x y => congrArg Neg.neg ?_) (fun x => ?_)
    ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩
  · have e := hρ ⟨ψ, (hA ψ).2 (by simpa using hψ)⟩ N MatrixLinearNs996
    rwa [this] at e
  · rw [← trace_transpose, transpose_mul, trace_mul_comm]
    simp [mul_assoc]
  · exact matrix_linear_lt_lem_14 l1 mk.src ((hA _).1 x.2) fun h => hx (Subtype.ext h)
  · refine zmod_eq_lem_1162 fun n n0 => ?_
    obtain ⟨k, -, hk⟩ := mk.mul n n0
    exact zmod_eq_lem_180 hk (core_arithmetic_iff_lem_206 n n0) (hρ x n n0) (hρ y n n0)
  · obtain ⟨m, hm⟩ := matrix_eq_lem_1104.1 (matrix_zmod_iff_lem_8.2 (show matrix_linear_exists_lem_470 4 (ρ x).1 = matrix_linear_exists_lem_470 4 x.1 by
      have := matrix_zmod_iff_lem_8.1 (hρ x 4 (by omega))
      obtain h | h := h4 <;> simpa only [map_mul, matrix_zmod_iff_lem_8.1 h, map_neg, map_one, one_mul, mul_one, neg_mul, mul_neg,
        neg_inj] using this.symm))
    have e : (ρ x - x).1 = 4 • m := (sub_eq_iff_eq_add'.2 hm).trans (natCast_zsmul m 4)
    refine ⟨⟨m, (hA m).2 ?_⟩, Subtype.ext e⟩
    have := (hA _).1 (ρ x - x).2
    rw [e, show submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 (4 • m)) = 4 • submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 m) from map_nsmul (matrixDef_730.comp matrixDef_170) 4 m, ← Nat.cast_smul_eq_nsmul ℝ,
      mul_smul_comm, smul_mul_assoc] at this
    exact smul_right_injective _ (by simp) this

end MatrixLinearNs2372.MatrixLinearNs1854
