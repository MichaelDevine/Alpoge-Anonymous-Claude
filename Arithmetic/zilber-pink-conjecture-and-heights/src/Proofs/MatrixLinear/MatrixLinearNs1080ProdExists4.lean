import Proofs.CoreArithmetic.CoreArithmeticNs192MatrixMatrix34
import Proofs.CoreArithmetic.CoreArithmeticInjNsInjAbsDvd10

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.MatrixLinearNs1080
open Matrix MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

lemma prod_exists_lem_4 (f : AbelianHeightsNs14 g ℚ) : ∃ d : ℚ, d ≠ 0 ∧ ∃ z : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 z = d • f := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => f p.1 p.2
  choose z hz using hb
  refine ⟨(b : ℤ), Int.cast_ne_zero.2 (nonZeroDivisors.coe_ne_zero b), of fun i j => z (i, j), ?_⟩
  ext i j
  simpa [combinatoricsGraphDef_32] using hz (i, j)
lemma artin_galois_mem_lem_490 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A * B) = combinatoricsGraphDef_32 A * combinatoricsGraphDef_32 B := Matrix.map_mul (f := Int.castRingHom ℚ)
lemma matrix_linear_exists_lem_1132 (A : AbelianHeightsNs14 g ℤ) : (combinatoricsGraphDef_32 A).trace = (A.trace : ℤ) := by simp [combinatoricsGraphDef_32, trace]
lemma sum_exists_lem_6 (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (𝔥 𝔨 : Lie g) : ∃ M : ℕ, 0 < M ∧ ∀ ε ε' : AbelianHeightsNs14 g ℤ, TensorLiouvilleNs68 M ε 1 → TensorLiouvilleNs68 M ε' 1 →
    (∀ A ∈ 𝔥, combinatoricsGraphDef_32 ε * A * combinatoricsGraphDef_32 ε' ∈ 𝔨) → 𝔥 ≤ 𝔨 := by
  by_cases c : 𝔥 ≤ 𝔨
  · exact ⟨1, one_pos, fun _ _ _ _ _ => c⟩
  obtain ⟨A, hA, norm_le_lem⟩ := SetLike.not_le_iff_exists.1 c
  obtain ⟨T, hT⟩ := ((core_arithmetic_le_lem_1308 g).1 𝔨.toSubmodule).2
  obtain ⟨B, hB, t0⟩ : ∃ B ∈ T, (B * A).trace ≠ 0 := by
    by_contra! h; exact norm_le_lem ((hT A).2 h)
  obtain ⟨a, a0, A', eA⟩ := prod_exists_lem_4 A
  obtain ⟨b, matrix_linear_eq_lem_4104, B', eB⟩ := prod_exists_lem_4 B
  refine ⟨(B' * A').trace.natAbs + 1, Nat.succ_pos _, fun ε ε' h1 h2 h => (t0 ?_).elim⟩
  have z := (hT _).1 (h _ (eA ▸ 𝔥.smul_mem a hA)) B hB
  have z' : (B' * (ε * A' * ε')).trace = 0 := Int.cast_injective (α := ℚ) (by
    rw [← matrix_linear_exists_lem_1132, artin_galois_mem_lem_490, artin_galois_mem_lem_490, artin_galois_mem_lem_490, eB, smul_mul_assoc, trace_smul, z, smul_zero, Int.cast_zero])
  obtain ⟨C, hC⟩ := CoreArithmeticInjNs.matrix_eq_lem_1104.1 h1
  obtain ⟨C', hC'⟩ := CoreArithmeticInjNs.matrix_eq_lem_1104.1 h2
  generalize hM : (((B' * A').trace.natAbs + 1 : ℕ) : ℤ) = M at hC hC'
  simp only [hC, hC', add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, trace_add, trace_smul,
    smul_eq_mul] at z'
  have t : (B' * A').trace = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := M)
    ⟨-((B' * (C * A')).trace + (B' * (A' * C')).trace + M * (B' * (C * A' * C')).trace), by linear_combination z'⟩
    (by rw [← hM, Int.natAbs_natCast]; omega)
  have := matrix_linear_exists_lem_1132 (B' * A')
  rw [t, artin_galois_mem_lem_490, eA, eB, smul_mul_assoc, mul_smul_comm, trace_smul, trace_smul, Int.cast_zero] at this
  simpa [a0, matrix_linear_eq_lem_4104] using this
lemma abs_eq_lem_1548 (γ : IsMultiplicativeSpectrumPoint g) : combinatoricsGraphDef_32 γ⁻¹.1 * combinatoricsGraphDef_32 γ.1 = 1 := by
  rw [← artin_galois_mem_lem_490, ← Submonoid.coe_mul, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
lemma matrix_linear_eq_lem_3148 {M : ℕ} (γ : IsMultiplicativeSpectrumPoint g) {δ : IsMultiplicativeSpectrumPoint g} (h : TensorLiouvilleNs68 M δ.1 1) : TensorLiouvilleNs68 M (γ * δ * γ⁻¹).1 1 := by
  obtain ⟨C, hC⟩ := CoreArithmeticInjNs.matrix_eq_lem_1104.1 h
  refine CoreArithmeticInjNs.matrix_eq_lem_1104.2 ⟨γ.1 * C * γ⁻¹.1, ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, hC, mul_add, add_mul, mul_one, ← Submonoid.coe_mul, mul_inv_cancel,
    mul_smul_comm, smul_mul_assoc]; rfl
lemma core_arithmetic_eq_lem_13444 {M : ℕ} {δ : IsMultiplicativeSpectrumPoint g} (h : TensorLiouvilleNs68 M δ.1 1) : TensorLiouvilleNs68 M δ⁻¹.1 1 := by
  obtain ⟨C, hC⟩ := CoreArithmeticInjNs.matrix_eq_lem_1104.1 h
  refine CoreArithmeticInjNs.matrix_eq_lem_1104.2 ⟨-(δ⁻¹.1 * C), ?_⟩
  have : δ⁻¹.1 * δ.1 = 1 := by rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
  rw [hC, mul_add, mul_one, mul_smul_comm] at this
  rw [smul_neg, ← sub_eq_add_neg]; exact eq_sub_of_add_eq this

theorem derivDef_8 (red : IsArtinGaloisExistsPred504) (fin : IsAbsExistsPred124) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) : CoreArithmeticNs192.MatrixLinearNs1080 := by
  intro g 𝔥 τ₀ adm
  obtain ⟨matrix_linear_prop_lem_2132, -, -, dom, -⟩ := (val_fld_5530 g τ₀).2.1 𝔥 adm
  obtain ⟨N, hN⟩ := (core_arithmetic_le_lem_6338 g 𝔥 τ₀ matrix_linear_prop_lem_2132).2.2.1
  obtain ⟨c, c0, red⟩ := red g
  have F := fin g c N c0
  choose M M0 hM using fun p : Lie g × Lie g => sum_exists_lem_6 core_arithmetic_le_lem_1308 p.1 p.2
  refine ⟨∏ p ∈ F.toFinset ×ˢ F.toFinset, M p, Finset.prod_pos fun p _ => M0 p, fun δ hδ τ hτ hτ' A hA => ?_⟩
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : IsMultiplicativeSpectrumPoint g), ∀ σ ∈ IsAbsExistsPred6 𝔥, CombinatoricsGraphNs10 c (arithmeticAction α.1 σ) → ∃ 𝔨 ∈ F.toFinset, ∀ X,
      X ∈ 𝔥 ↔ combinatoricsGraphDef_32 α.1 * X * combinatoricsGraphDef_32 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := complex_analytic_eq_lem_634 g _ (a2 α).1
    obtain ⟨𝔨, val_lt_lem_128⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ val_lt_lem_128
    refine ⟨𝔨, F.mem_toFinset.2 ⟨f1 α rfl N hN, _, r, a1 _ _ ▸ (f2 σ hσ.1).1 ((val_fld_5530 g σ).2.1 𝔥 ((dom σ).1 hσ)).1⟩, ?_⟩
    rw [← Matrix.inv_eq_left_inv (abs_eq_lem_1548 α)]; exact val_lt_lem_128
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k γ _ hτ' hγ
  obtain ⟨h_step_hyp_25170, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, artin_galois_mem_lem_490, ((polynomial_rings_le_lem_1128 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have h_le_hyp_6906 : TensorLiouvilleNs68 (M (h_step_hyp_25170, 𝔨)) δ.1 1 := fun i j => dvd_trans (Int.natCast_dvd_natCast.2
    (Finset.dvd_prod_of_mem M (Finset.mem_product.2 ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_486⟩))) (hδ i j)
  have injDef_100 : ∀ α β : IsMultiplicativeSpectrumPoint g, combinatoricsGraphDef_32 (α * β).1 = combinatoricsGraphDef_32 α.1 * combinatoricsGraphDef_32 β.1 := fun α β => artin_galois_mem_lem_490 _ _
  have le := hM (h_step_hyp_25170, 𝔨) _ _ (matrix_linear_eq_lem_3148 γ (core_arithmetic_eq_lem_13444 h_le_hyp_6906)) (matrix_linear_eq_lem_3148 γ h_le_hyp_6906) fun X hX => by
    have i := abs_eq_lem_1548 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (linear_recurrence_eq_lem_500 _).1 ((linear_recurrence_eq_lem_844 (combinatoricsGraphDef_32 (γ * δ)⁻¹.1 * X * combinatoricsGraphDef_32 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, injDef_100, mul_assoc] using this
  refine ⟨combinatoricsGraphDef_32 δ.1 * A * combinatoricsGraphDef_32 δ⁻¹.1, (linear_recurrence_eq_lem_500 _).2 (by
    simpa only [_root_.mul_inv_rev, injDef_100, mul_assoc] using le ((linear_recurrence_eq_lem_844 A).1 hA)), ?_⟩
  have : matrixMatrixDef_34 δ = (combinatoricsGraphDef_32 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [matrixMatrixDef_34, combinatoricsGraphDef_32]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, abs_eq_lem_1548, mul_one]

end CoreArithmeticNs192.MatrixLinearNs1080
