import Mathlib
import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false

namespace TorsionPoints.P.MatrixLinearPowNs
open TorsionPoints Matrix
open scoped Kronecker

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem sum_prod_eq_of_mvpoly_poly_lem_12 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {Δ : Subgroup Γ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' Δ ↔ (IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a ∧ ∀ s ∈ Δ, IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a) := Iff.rfl

theorem matrix_linear_iff_of_matrix_lem_20 {L : WittSubspaceNs1120 Γ ι} {L' : WittSubspaceNs1120 Γ κ} {a : Matrix κ ι ℤ} :
    a ∈ Hom L L' ⊥ ↔ IsAbsPropPred2 ℝ a * L.j = L'.j * IsAbsPropPred2 ℝ a := by
  rw [sum_prod_eq_of_mvpoly_poly_lem_12]
  refine ⟨And.left, fun h => ⟨h, fun s hs => ?_⟩⟩
  rw [Subgroup.mem_bot.1 hs, map_one, map_one, Matrix.mul_one, Matrix.one_mul]

theorem matrix_lt_lem_26 {R : Type} [Ring R] (n : ℕ) (a : Matrix κ ι ℤ) : IsAbsPropPred2 R (n • a) = n • IsAbsPropPred2 R a := by
  ext; simp

theorem matrix_eq_zero_lem_264 {R : Type} [Ring R] : IsAbsPropPred2 R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

theorem matrix_linear_mem_lem_1038 (L : WittSubspaceNs1120 Γ ι) (s : Γ) : L.ρ s * L.ρ s⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem matrix_linear_eq_of_matrix_lem_952 {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n ℝ) (h : d • X = d • Y) : X = Y := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply, nsmul_eq_mul] at this
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

theorem matrix_linear_eq_of_matrix_lem_128 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) {m n : Type} (d : ℕ) (hd : 0 < d) (X Y : Matrix m n CoreArithmeticNs2548) (h : d • X = d • Y) :
    X = Y := by
  refine Matrix.ext fun i j => ?_
  have := congr_fun (congr_fun h i) j
  simp only [Matrix.smul_apply] at this
  refine sub_eq_zero.1 (core_arithmetic_eq_lem_5790.2.1 (d : ℤ) (X i j - Y i j) (by exact_mod_cast hd.ne') ?_)
  rw [smul_sub, Nat.cast_smul_eq_nsmul ℤ, Nat.cast_smul_eq_nsmul ℤ, this, sub_self]

theorem matrix_eq_lem_1012 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) {m n : Type} (d : ℕ) (a : Matrix m n ℤ) (M : Matrix m n CoreArithmeticNs2548) (h : IsAbsPropPred2 CoreArithmeticNs2548 a = d • M) :
    ∃ c : Matrix m n ℤ, a = d • c := by
  have hd : ∀ i j, (d : ℤ) ∣ a i j := fun i j => core_arithmetic_eq_lem_5790.2.2.2.1 d (a i j) (M i j) (by
    have := congr_fun (congr_fun h i) j
    simp only [IsAbsPropPred2, Matrix.map_apply, Matrix.smul_apply] at this
    rw [Nat.cast_smul_eq_nsmul ℤ, ← this])
  choose c hc using hd
  exact ⟨of c, by ext i j; simp [hc i j]⟩

theorem matrix_linear_eq_lem_450 (core_arithmetic_eq_lem_5790 : IsPolynomialRingsExistsPred32) (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ) (hI : CoreArithmeticNs2436 L L') (hN : ArtinGaloisNs1668 L' L') : ArtinGaloisNs1668 L L := by
  obtain ⟨hcard, T, hT, δ, hδ, T', hT'⟩ := hI
  have hTT' : T * T' = δ • 1 := by
    have prop_fld_1244 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
    have h1 : ((δ : ℚ)⁻¹ • IsAbsPropPred2 ℚ T') * IsAbsPropPred2 ℚ T = 1 := by
      rw [Matrix.smul_mul, ← matrix_eq_lem_372, hT', matrix_lt_lem_26, matrix_eq_zero_lem_264, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
        inv_mul_cancel₀ prop_fld_1244, one_smul]
    have h2 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hcard)).1 h1
    rw [Matrix.mul_smul, ← matrix_eq_lem_372] at h2
    have h3 : IsAbsPropPred2 ℚ (T * T') = IsAbsPropPred2 ℚ (δ • (1 : Matrix κ κ ℤ)) := by
      rw [matrix_lt_lem_26, matrix_eq_zero_lem_264, ← Nat.cast_smul_eq_nsmul ℚ, ← h2, smul_smul, mul_inv_cancel₀ prop_fld_1244, one_smul]
    ext i j
    have := congr_fun (congr_fun h3 i) j
    exact Int.cast_injective (α := ℚ) (by simpa only [IsAbsPropPred2, Matrix.map_apply] using this)
  have e1 : ∀ (R : Type) [Ring R], IsAbsPropPred2 R T' * IsAbsPropPred2 R T = δ • (1 : Matrix ι ι R) := fun R _ => by
    rw [← matrix_eq_lem_372, hT', matrix_lt_lem_26, matrix_eq_zero_lem_264]
  have e2 : ∀ (R : Type) [Ring R], IsAbsPropPred2 R T * IsAbsPropPred2 R T' = δ • (1 : Matrix κ κ R) := fun R _ => by
    rw [← matrix_eq_lem_372, hTT', matrix_lt_lem_26, matrix_eq_zero_lem_264]
  have val_fld_5822 : IsAbsPropPred2 ℝ T * L.j = L'.j * IsAbsPropPred2 ℝ T := (sum_prod_eq_of_mvpoly_poly_lem_12.1 hT).1
  have val_fld_6406 : ∀ s, IsAbsPropPred2 CoreArithmeticNs2548 T * L.ρ s = L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 T := fun s => (sum_prod_eq_of_mvpoly_poly_lem_12.1 hT).2 s (Subgroup.mem_top s)
  have h_le_hyp_14072 : IsAbsPropPred2 ℝ T' * L'.j = L.j * IsAbsPropPred2 ℝ T' := by
    apply matrix_linear_eq_of_matrix_lem_952 δ hδ
    calc δ • (IsAbsPropPred2 ℝ T' * L'.j) = IsAbsPropPred2 ℝ T' * L'.j * (IsAbsPropPred2 ℝ T * IsAbsPropPred2 ℝ T') := by
          rw [e2, Matrix.mul_smul, Matrix.mul_one]
      _ = IsAbsPropPred2 ℝ T' * (IsAbsPropPred2 ℝ T * L.j) * IsAbsPropPred2 ℝ T' := by rw [val_fld_5822]; simp only [Matrix.mul_assoc]
      _ = (IsAbsPropPred2 ℝ T' * IsAbsPropPred2 ℝ T) * L.j * IsAbsPropPred2 ℝ T' := by simp only [Matrix.mul_assoc]
      _ = δ • (L.j * IsAbsPropPred2 ℝ T') := by rw [e1, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
  intro s a ha
  rw [matrix_linear_iff_of_matrix_lem_20] at ha
  have hb : T * a * T' ∈ Hom L' L' ⊥ := by
    rw [matrix_linear_iff_of_matrix_lem_20, matrix_eq_lem_372, matrix_eq_lem_372]
    simp only [Matrix.mul_assoc]
    rw [h_le_hyp_14072, ← Matrix.mul_assoc (IsAbsPropPred2 ℝ a), ha]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (IsAbsPropPred2 ℝ T) L.j, val_fld_5822]
    simp only [Matrix.mul_assoc]
  obtain ⟨b', hb', hbs⟩ := hN s _ hb
  have h_eq_hyp_9256 := matrix_linear_iff_of_matrix_lem_20.1 hb'
  have key : IsAbsPropPred2 CoreArithmeticNs2548 (T' * b' * T) * L.ρ s = (δ * δ) • (L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a) := by
    rw [matrix_eq_lem_372, matrix_eq_lem_372]
    calc IsAbsPropPred2 CoreArithmeticNs2548 T' * IsAbsPropPred2 CoreArithmeticNs2548 b' * IsAbsPropPred2 CoreArithmeticNs2548 T * L.ρ s = IsAbsPropPred2 CoreArithmeticNs2548 T' * (IsAbsPropPred2 CoreArithmeticNs2548 b' * L'.ρ s) * IsAbsPropPred2 CoreArithmeticNs2548 T := by
          simp only [Matrix.mul_assoc, val_fld_6406]
      _ = IsAbsPropPred2 CoreArithmeticNs2548 T' * (L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 (T * a * T')) * IsAbsPropPred2 CoreArithmeticNs2548 T := by rw [hbs]
      _ = (IsAbsPropPred2 CoreArithmeticNs2548 T' * (L'.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 T)) * IsAbsPropPred2 CoreArithmeticNs2548 a * (IsAbsPropPred2 CoreArithmeticNs2548 T' * IsAbsPropPred2 CoreArithmeticNs2548 T) := by
          rw [matrix_eq_lem_372, matrix_eq_lem_372]; simp only [Matrix.mul_assoc]
      _ = (δ * δ) • (L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a) := by
          rw [← val_fld_6406, ← Matrix.mul_assoc (IsAbsPropPred2 CoreArithmeticNs2548 T'), e1 CoreArithmeticNs2548]
          simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
  have core_arithmetic_eq_of_matrix_lem_356 : IsAbsPropPred2 CoreArithmeticNs2548 (T' * b' * T) = (δ * δ) • (L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 a * L.ρ s⁻¹) := by
    calc IsAbsPropPred2 CoreArithmeticNs2548 (T' * b' * T) = IsAbsPropPred2 CoreArithmeticNs2548 (T' * b' * T) * (L.ρ s * L.ρ s⁻¹) := by rw [matrix_linear_mem_lem_1038, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, key, Matrix.smul_mul]
  obtain ⟨c, hc⟩ := matrix_eq_lem_1012 core_arithmetic_eq_lem_5790 (δ * δ) _ _ core_arithmetic_eq_of_matrix_lem_356
  have hc0 : IsAbsPropPred2 ℝ (T' * b' * T) * L.j = L.j * IsAbsPropPred2 ℝ (T' * b' * T) := by
    rw [matrix_eq_lem_372, matrix_eq_lem_372]
    simp only [Matrix.mul_assoc]
    rw [val_fld_5822, ← Matrix.mul_assoc (IsAbsPropPred2 ℝ b'), h_eq_hyp_9256, Matrix.mul_assoc, ← Matrix.mul_assoc (IsAbsPropPred2 ℝ T'), h_le_hyp_14072]
    simp only [Matrix.mul_assoc]
  refine ⟨c, matrix_linear_iff_of_matrix_lem_20.2 ?_, ?_⟩
  · apply matrix_linear_eq_of_matrix_lem_952 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← matrix_lt_lem_26, ← hc]
    exact hc0
  · apply matrix_linear_eq_of_matrix_lem_128 core_arithmetic_eq_lem_5790 (δ * δ) (Nat.mul_pos hδ hδ)
    rw [← key, hc, matrix_lt_lem_26, Matrix.smul_mul]

theorem matrix_linear_prop_lem_2038 (L : WittSubspaceNs1120 Γ ι) (L' : WittSubspaceNs1120 Γ κ) (h1 : ArtinGaloisNs1668 L L) (h2 : ArtinGaloisNs1668 L L') (h3 : ArtinGaloisNs1668 L' L) (h4 : ArtinGaloisNs1668 L' L') :
    ArtinGaloisNs1668 (L.core_arithmetic_prop_lem_8 L') (L.core_arithmetic_prop_lem_8 L') := by
  intro s a ha
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, a = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks a).symm⟩
  have hj : (L.core_arithmetic_prop_lem_8 L').j = fromBlocks L.j 0 0 L'.j := rfl
  have hr : (L.core_arithmetic_prop_lem_8 L').ρ s = fromBlocks (L.ρ s) 0 0 (L'.ρ s) := rfl
  rw [matrix_linear_iff_of_matrix_lem_20, hj] at ha
  simp only [IsAbsPropPred2, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add] at ha
  rw [fromBlocks_inj] at ha
  obtain ⟨hA, hB, hC, hD⟩ := ha
  obtain ⟨A', hA', eA⟩ := h1 s A (matrix_linear_iff_of_matrix_lem_20.2 hA)
  obtain ⟨B', hB', eB⟩ := h3 s B (matrix_linear_iff_of_matrix_lem_20.2 hB)
  obtain ⟨C', hC', polynomialRingsDef_244⟩ := h2 s C (matrix_linear_iff_of_matrix_lem_20.2 hC)
  obtain ⟨D', hD', coreArithmeticDef_430⟩ := h4 s D (matrix_linear_iff_of_matrix_lem_20.2 hD)
  refine ⟨fromBlocks A' B' C' D', matrix_linear_iff_of_matrix_lem_20.2 ?_, ?_⟩
  · rw [hj]
    simp only [IsAbsPropPred2, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨matrix_linear_iff_of_matrix_lem_20.1 hA', matrix_linear_iff_of_matrix_lem_20.1 hB', matrix_linear_iff_of_matrix_lem_20.1 hC', matrix_linear_iff_of_matrix_lem_20.1 hD'⟩
  · rw [hr]
    simp only [IsAbsPropPred2, fromBlocks_map, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    exact fromBlocks_inj.2 ⟨eA, eB, polynomialRingsDef_244, coreArithmeticDef_430⟩

section pow
variable {μ : Type} [Fintype μ] [DecidableEq μ]

def core_arithmetic_eq_lem_17920 {R : Type} (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) : Matrix ι ι R := of fun k k' => X (k, p) (k', q)

theorem matrix_eq_lem_2638 {R : Type} {X Y : Matrix (ι × μ) (ι × μ) R} (h : ∀ p q, core_arithmetic_eq_lem_17920 X p q = core_arithmetic_eq_lem_17920 Y p q) : X = Y := by
  ext ⟨i, p⟩ ⟨i', q⟩
  exact congr_fun (congr_fun (h p q) i) i'

theorem matrix_linear_eq_of_matrix_lem_1002 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    core_arithmetic_eq_lem_17920 (blockDiagonal B * X) p q = B p * core_arithmetic_eq_lem_17920 X p q := by
  ext i i'
  simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul]

theorem matrix_linear_eq_of_matrix_lem_114 {R : Type} [Semiring R] (B : μ → Matrix ι ι R) (X : Matrix (ι × μ) (ι × μ) R) (p q : μ) :
    core_arithmetic_eq_lem_17920 (X * blockDiagonal B) p q = core_arithmetic_eq_lem_17920 X p q * B q := by
  ext i i'
  simp only [core_arithmetic_eq_lem_17920, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_ite]

theorem matrix_linear_eq_of_matrix_lem_982 {R : Type} [Ring R] (X : Matrix (ι × μ) (ι × μ) ℤ) (p q : μ) :
    core_arithmetic_eq_lem_17920 (IsAbsPropPred2 R X) p q = IsAbsPropPred2 R (core_arithmetic_eq_lem_17920 X p q) := by
  ext; rfl

theorem matrix_linear_eq_lem_11682 (L : WittSubspaceNs1120 Γ ι) : (L.pow μ).j = blockDiagonal fun _ => L.j := rfl
theorem matrix_linear_eq_lem_3152 (L : WittSubspaceNs1120 Γ ι) (s : Γ) : (L.pow μ).ρ s = blockDiagonal fun _ => L.ρ s := rfl

theorem matrix_linear_exists_lem_1182 (L : WittSubspaceNs1120 Γ ι) (h : ArtinGaloisNs1668 L L) : ArtinGaloisNs1668 (L.pow μ) (L.pow μ) := by
  intro s a ha
  rw [matrix_linear_iff_of_matrix_lem_20, matrix_linear_eq_lem_11682] at ha
  have hb : ∀ p q, ∃ b ∈ Hom L L ⊥, L.ρ s * IsAbsPropPred2 CoreArithmeticNs2548 (core_arithmetic_eq_lem_17920 a p q) = IsAbsPropPred2 CoreArithmeticNs2548 b * L.ρ s := by
    intro p q
    refine h s _ (matrix_linear_iff_of_matrix_lem_20.2 ?_)
    have := congrArg (fun X => core_arithmetic_eq_lem_17920 X p q) ha
    simpa only [matrix_linear_eq_of_matrix_lem_114, matrix_linear_eq_of_matrix_lem_1002, matrix_linear_eq_of_matrix_lem_982] using this
  choose b hb hbs using hb
  let a' : Matrix (ι × μ) (ι × μ) ℤ := fun x y => b x.2 y.2 x.1 y.1
  have h_eq_hyp_4536 : ∀ p q, core_arithmetic_eq_lem_17920 a' p q = b p q := fun p q => by ext; rfl
  refine ⟨a', matrix_linear_iff_of_matrix_lem_20.2 ?_, ?_⟩
  · rw [matrix_linear_eq_lem_11682]
    refine matrix_eq_lem_2638 fun p q => ?_
    rw [matrix_linear_eq_of_matrix_lem_114, matrix_linear_eq_of_matrix_lem_1002, matrix_linear_eq_of_matrix_lem_982, h_eq_hyp_4536]
    exact matrix_linear_iff_of_matrix_lem_20.1 (hb p q)
  · rw [matrix_linear_eq_lem_3152]
    refine matrix_eq_lem_2638 fun p q => ?_
    rw [matrix_linear_eq_of_matrix_lem_114, matrix_linear_eq_of_matrix_lem_1002, matrix_linear_eq_of_matrix_lem_982, matrix_linear_eq_of_matrix_lem_982, h_eq_hyp_4536]
    exact hbs p q

theorem matrix_linear_eq_lem_13766 (χ : Γ → CoreArithmeticNs2548) (L : WittSubspaceNs1120 Γ ι) (h : MatrixLinearNs2040 χ L) : MatrixLinearNs2040 χ (L.pow μ) := by
  obtain ⟨E, hj, ⟨hE, hpos⟩, hs⟩ := h
  refine ⟨blockDiagonal fun _ => E, ?_, ⟨?_, ?_⟩, fun s => ?_⟩
  · rw [matrix_linear_eq_lem_11682, ← blockDiagonal_mul, hj]
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q <;> by_cases hi : i = i' <;> simp [blockDiagonal_apply, Matrix.one_apply, hp, hi]
  · have h_exp_le_hyp_114 : ∀ i i', E i' i = -E i i' := fun i i' => by
      simpa using congr_fun (congr_fun hE i) i'
    ext ⟨i, p⟩ ⟨i', q⟩
    by_cases hp : p = q
    · subst hp; simpa [blockDiagonal_apply] using h_exp_le_hyp_114 i i'
    · simp [blockDiagonal_apply, hp, Ne.symm hp]
  · have e : (L.pow μ).jᵀ * (blockDiagonal fun _ : μ => E).map (Int.cast : ℤ → ℝ) =
        (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) ⊗ₖ (1 : Matrix μ μ ℝ) := by
      rw [matrix_linear_eq_lem_11682, blockDiagonal_transpose, blockDiagonal_map _ _ Int.cast_zero, ← blockDiagonal_mul]
      ext ⟨i, p⟩ ⟨i', q⟩
      by_cases hp : p = q <;> simp [blockDiagonal_apply, kroneckerMap_apply, Matrix.one_apply, hp]
    rw [e]
    exact hpos.kronecker PosDef.one
  · have hm : IsAbsPropPred2 CoreArithmeticNs2548 (blockDiagonal fun _ : μ => E) = blockDiagonal fun _ => IsAbsPropPred2 CoreArithmeticNs2548 E :=
      blockDiagonal_map _ _ Int.cast_zero
    rw [hm, matrix_linear_eq_lem_3152, blockDiagonal_transpose, ← blockDiagonal_mul, ← blockDiagonal_mul, ← blockDiagonal_smul]
    congr 1
    funext p
    exact hs s

end pow
end
end TorsionPoints.P.MatrixLinearPowNs

theorem TorsionPoints.P.matrix_linear_eq_lem_622 (core_arithmetic_eq_lem_5790 : TorsionPoints.IsPolynomialRingsExistsPred32) (h_step_hyp_51104 : TorsionPoints.AbelianHeightsNs446) : TorsionPoints.MatrixLinearPowNs := by
  intro Γ ι κ _ _ _ _ _ L L'
  exact ⟨TorsionPoints.P.MatrixLinearPowNs.matrix_linear_eq_lem_450 core_arithmetic_eq_lem_5790 L L', TorsionPoints.P.MatrixLinearPowNs.matrix_linear_prop_lem_2038 L L',
    fun μ _ _ => ⟨TorsionPoints.P.MatrixLinearPowNs.matrix_linear_exists_lem_1182 L, fun χ => TorsionPoints.P.MatrixLinearPowNs.matrix_linear_eq_lem_13766 χ L⟩⟩
