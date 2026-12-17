import Proofs.Matrix.MatrixDetFinrankEqZero5
import Proofs.Polynomial.PolyMatrixDetEq43
import Proofs.Matrix.MatrixDetTrace3
import Proofs.Matrix.MatrixTraceSubmoduleEq9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.T
open Matrix Complex aux_sym_9078
open aux_sym_9078.AuxNs6879 hiding aux_sym_9701 aux_sym_1372 aux_sym_7755
open W (aux_sym_1830 AuxNs173)
open W.aux_sym_3091 aux_sym_4958
open Polynomial (aeval)
variable {g G r : ℕ} {τ τ' : aux_sym_3628 g} (ε : Fin G ≃ Fin g × Fin r)

theorem complex_prod_eq_lem_6 (hτ : τ ∈ aux_sym_5808 g) (y : aux_sym_6975 G → ℂ) : auxDef_12410 (aux_decl_102 ε ℂ τ) y = ∏ k, auxDef_12410 τ (aux_decl_224 (aux_sym_2758 ε) y k) := by
  let e : (Fin G → ℤ) ≃ (Fin r → Fin g → ℤ) := ⟨aux_decl_224 ε, fun n i => n (ε i).2 (ε i).1, fun n => by ext; simp [aux_decl_224],
    fun n => by ext; simp [aux_decl_224]⟩
  simp only [auxDef_12410]
  rw [← (norm_sum_eq_of_complex_lem_11 _ fun k => norm_of_complex_lem_19 hτ (aux_decl_224 (aux_sym_2758 ε) y k)).2, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [term, ← aux_lem_12981, sum_eq_lem_517 ε, eq_of_matrix_lem_915, Finset.sum_add_distrib, Finset.sum_div]
  rfl
theorem complex_prod_eq_lem_5 (hτ : τ ∈ aux_sym_5808 g) (M : ℕ) (c : aux_sym_6119 G M) : aux_sym_9136 M (aux_decl_102 ε ℂ τ) c = ∏ k, aux_sym_9136 M τ (aux_decl_224 (aux_sym_2758 ε) c k) := by
  simp only [aux_sym_9136, aux_eq_lem_7111, complex_prod_eq_lem_6 ε hτ]
  rfl
theorem eq_of_matrix_lem_58 {ι κ μ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] [CommRing R]
    (e : μ ≃ ι × κ) (A : Matrix ι ι R) : aux_decl_102 e R A = aux_sym_3452 e R (diagonal fun _ => A) := by
  ext i j
  rw [eq_of_matrix_lem_547, eq_of_matrix_lem_443, diagonal_apply]
  split_ifs <;> rfl
theorem det_complex_eq_lem_3 (A : aux_sym_3628 g) : (aux_decl_102 ε ℂ A).det = A.det ^ r := by
  rw [aux_lem_13434, det_submatrix_equiv_self, det_kronecker]
  simp

def aux_decl_188 (τ : aux_sym_3628 g) : AuxNs196 g ℂ := fromBlocks 0 τ 0 1
theorem eq_of_complex_lem_503 {X : AuxNs196 g ℂ} {W : aux_sym_3628 g} (h : X * aux_sym_1179 τ = aux_sym_1179 τ' * W) : X * aux_decl_188 τ = aux_decl_188 τ' * fromBlocks 0 0 0 W := by
  rw [aux_decl_188, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← aux_sym_1179, h, aux_sym_1179, fromRows_mul, fromRows_zero, Matrix.mul_zero,
    ← fromRows_zero, fromCols_fromRows_eq_fromBlocks, aux_decl_188, fromBlocks_multiply]
  simp
theorem eq_of_complex_lem_676 {X Y : AuxNs196 g ℂ} (h : X * aux_decl_188 τ = aux_decl_188 τ' * Y) : X * aux_sym_1179 τ = aux_sym_1179 τ' * Y.toBlocks₂₂ := by
  rw [aux_decl_188, ← fromCols_fromRows_eq_fromBlocks, mul_fromCols, ← aux_sym_1179, ← fromBlocks_toBlocks Y, aux_decl_188, fromBlocks_multiply,
    ← fromCols_fromRows_eq_fromBlocks, fromCols_ext_iff] at h
  rw [h.2, aux_sym_1179, fromRows_mul]
  simp
theorem complex_eq_lem_606 (τ : aux_sym_3628 g) : aux_decl_102 (aux_sym_2758 ε) ℂ (aux_decl_188 τ) = aux_decl_188 (aux_decl_102 ε ℂ τ) := by rw [aux_decl_188, eq_of_matrix_lem_936, map_zero, map_one, aux_decl_188]
theorem complex_eq_lem_134 {X : AuxNs196 g ℂ} {W : aux_sym_3628 g} (h : X * aux_sym_1179 τ = aux_sym_1179 τ' * W) :
    aux_decl_102 (aux_sym_2758 ε) ℂ X * aux_sym_1179 (aux_decl_102 ε ℂ τ) = aux_sym_1179 (aux_decl_102 ε ℂ τ') * aux_decl_102 ε ℂ W := by
  have := congrArg (aux_decl_102 (aux_sym_2758 ε) ℂ) (eq_of_complex_lem_503 h)
  rw [map_mul, map_mul, complex_eq_lem_606, complex_eq_lem_606, eq_of_matrix_lem_936] at this
  exact eq_of_complex_lem_676 this
theorem aux_eq_lem_8755 {W W' : aux_sym_3628 g} (h : aux_sym_1179 τ * W = aux_sym_1179 τ * W') : W = W' := by
  simpa [aux_sym_1179, fromRows_mul] using congrArg toRows₂ h
theorem aux_sym_10528 {α : AuxNs196 g ℚ} {Δ : aux_sym_3628 g} (h : aux_sym_9701 α * aux_sym_1179 τ = aux_sym_1179 τ' * Δ) (h0 : Δ.det ≠ 0) :
    complexDef_601 α τ = τ' ∧ (aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂ = Δ := by
  rw [← fromBlocks_toBlocks (aux_sym_9701 α), aux_sym_1179, aux_sym_1179, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff, Matrix.mul_one,
    Matrix.mul_one, Matrix.one_mul] at h
  refine ⟨?_, h.2⟩
  change ((aux_sym_9701 α).toBlocks₁₁ * τ + (aux_sym_9701 α).toBlocks₁₂) * ((aux_sym_9701 α).toBlocks₂₁ * τ + (aux_sym_9701 α).toBlocks₂₂)⁻¹ = _
  rw [h.1, h.2, mul_nonsing_inv_cancel_right _ _ h0.isUnit]
theorem complex_eq_lem_489 (h : τ.IsSymm) (h' : τ'.IsSymm) {X : AuxNs196 g ℂ} {Λ : aux_sym_3628 g} (e : aux_sym_9036 τ' * X = Λ * aux_sym_9036 τ) :
    -(J (Fin g) ℂ * Xᵀ * J (Fin g) ℂ) * aux_sym_1179 τ' = aux_sym_1179 τ * Λᵀ ∧ ∃ W : aux_sym_3628 g, X * aux_sym_1179 τ = aux_sym_1179 τ' * W := by
  have k : ∀ σ : aux_sym_3628 g, σ.IsSymm → J (Fin g) ℂ * (aux_sym_9036 σ)ᵀ = aux_sym_1179 σ := fun σ h => by
    rw [aux_sym_9036, transpose_fromCols, J, fromBlocks_mul_fromRows, aux_sym_1179, transpose_neg, h.eq]
    simp
  refine ⟨?_, (X * aux_sym_1179 τ).toRows₂, ?_⟩
  · rw [← k _ h', ← Matrix.mul_assoc, neg_mul, mul_assoc, J_squared, mul_neg, neg_neg, mul_one, Matrix.mul_assoc,
      ← transpose_mul, e, transpose_mul, ← Matrix.mul_assoc, k _ h]
  · have : aux_sym_9036 τ' * (X * aux_sym_1179 τ) = 0 := by
      rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, aux_sym_9036, aux_sym_1179, fromCols_mul_fromRows]
      simp
    generalize X * aux_sym_1179 τ = Y at this ⊢
    rw [← fromRows_toRows Y, aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, neg_mul, add_neg_eq_zero] at this
    refine Eq.trans ?_ (fromRows_mul _ _ _).symm
    rw [Matrix.one_mul, ← this, fromRows_toRows]

theorem aux_sym_216 (F F' : AuxNs196 g ℤ) (hF : F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ)) (d0 : F'.det ≠ 0) {Λ W : aux_sym_3628 g}
    (h1 : AuxNs6879.aux_sym_9701 F' * aux_sym_1179 τ' = aux_sym_1179 τ * Λ) (h2 : AuxNs6879.aux_sym_9701 F * aux_sym_1179 τ = aux_sym_1179 τ' * W) (h3 : (Λ * W).det ≠ 0)
    (T : aux_sym_5046 r (Polynomial ℤ)) {q : ℕ} (hq : 0 < q) (t1 : Tᵀ = T) (t2 : (T * T).map (aeval (F' * F)) = diagonal fun _ => q ^ 2 • (F' * F)) :
    ∃ α ∈ symplecticGroup (Fin G) ℚ, (∀ i j, (α i j).den ∣ q * F'.det.natAbs) ∧ complexDef_601 α (aux_decl_102 ε ℂ τ) = aux_decl_102 ε ℂ τ' ∧
      (Λ.det ^ r * ((aux_sym_9701 α).toBlocks₂₁ * aux_decl_102 ε ℂ τ + (aux_sym_9701 α).toBlocks₂₂).det) ^ 2 = (Λ * W).det ^ r := by
  have aux_sym_8407 : AuxNs6879.aux_sym_9701 (F' * F) * aux_sym_1179 τ = aux_sym_1179 τ * (Λ * W) := by
    rw [map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc]
  have f1 : F * J (Fin g) ℤ = J (Fin g) ℤ * F'ᵀ := by
    simp only [hF, transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      J_squared, one_mul]
  have aux_sym_6691 : F' * F * J (Fin g) ℤ = J (Fin g) ℤ * (F' * F)ᵀ := by
    rw [transpose_mul, mul_assoc, f1, ← mul_assoc, ← mul_assoc, hF, neg_mul, mul_assoc _ (J _ _), J_squared, mul_neg, neg_neg,
      mul_one]
  obtain ⟨U, hU⟩ : ∃ U, U = aux_sym_3452 (aux_sym_2758 ε) ℤ (T.map (aeval (F' * F))) := ⟨_, rfl⟩
  have u1 : U * U = (q : ℤ) ^ 2 • aux_decl_102 (aux_sym_2758 ε) ℤ (F' * F) := by
    rw [hU, ← map_mul, ← Matrix.map_mul, t2, ← eq_of_matrix_lem_58, ← map_smul, ← Nat.cast_pow, natCast_zsmul]
  have aux_sym_8753 : J (Fin G) ℤ * Uᵀ = U * J (Fin G) ℤ := by
    have : Uᵀ = aux_sym_3452 (aux_sym_2758 ε) ℤ (T.map (aeval (F' * F)ᵀ)) := by
      ext i j
      rw [hU, transpose_apply, eq_of_matrix_lem_443, eq_of_matrix_lem_443, map_apply, map_apply, ← aeval_eq_of_poly_lem_6, transpose_apply, ← transpose_apply T, t1]
    rw [this, hU, ← aux_eq_lem_10050 ε, eq_of_matrix_lem_58, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aux_sym_1933 aux_sym_6691]
  obtain ⟨Y, aux_sym_10939⟩ : ∃ Y : aux_sym_3628 G, AuxNs6879.aux_sym_9701 U * aux_sym_1179 (aux_decl_102 ε ℂ τ) = aux_sym_1179 (aux_decl_102 ε ℂ τ) * Y := by
    refine ⟨_, eq_of_complex_lem_676 (Y := aux_sym_3452 (aux_sym_2758 ε) ℂ (T.map (aeval (fromBlocks 0 0 0 (Λ * W))))) ?_⟩
    have : AuxNs6879.aux_sym_9701 U = aux_sym_3452 (aux_sym_2758 ε) ℂ (T.map (aeval (AuxNs6879.aux_sym_9701 (F' * F)))) := by
      ext i j
      rw [hU, AuxNs6879.eq_of_matrix_lem_860, eq_of_matrix_lem_443, eq_of_matrix_lem_443, map_apply, map_apply, ← AuxNs6879.eq_of_matrix_lem_860, aeval_lem_43]
    rw [this, ← complex_eq_lem_606, eq_of_matrix_lem_58, ← map_mul, ← map_mul]
    congr 1
    ext1 k l
    rw [diagonal_mul, mul_diagonal, map_apply, map_apply, aux_sym_1933 (eq_of_complex_lem_503 aux_sym_8407)]
  have u4 : Y * Y = (q : ℂ) ^ 2 • aux_decl_102 ε ℂ (Λ * W) := aux_eq_lem_8755 (τ := aux_decl_102 ε ℂ τ) (by
    rw [← Matrix.mul_assoc, ← aux_sym_10939, Matrix.mul_assoc, ← aux_sym_10939, ← Matrix.mul_assoc, ← map_mul, u1, AuxNs6879.complex_eq_of_matrix_lem_94, complex_eq_of_matrix_lem_47, Matrix.smul_mul,
      complex_eq_lem_134 ε aux_sym_8407, Matrix.mul_smul]
    norm_cast)
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have d1 : (F'.det : ℂ) ≠ 0 := by exact_mod_cast d0
  have aux_sym_7933 : (aux_decl_102 ε ℂ Λ).det ≠ 0 := by rw [det_complex_eq_lem_3]; exact pow_ne_zero _ (left_ne_zero_of_mul (det_mul Λ W ▸ h3))
  have e1 : (Λ.det ^ r * ((q : ℂ)⁻¹ • ((aux_decl_102 ε ℂ Λ)⁻¹ * Y)).det) ^ 2 = (Λ * W).det ^ r := by
    rw [← det_complex_eq_lem_3 ε, ← det_mul, mul_smul_comm, mul_nonsing_inv_cancel_left _ _ aux_sym_7933.isUnit, sq, ← det_mul, smul_mul_smul_comm, u4,
      smul_smul, ← det_complex_eq_lem_3 ε]
    congr 1
    convert one_smul ℂ _
    field_simp
  obtain ⟨a1, a2⟩ := aux_sym_10528 (α := ((q * F'.det : ℤ) : ℚ)⁻¹ • aux_sym_345 (aux_decl_102 (aux_sym_2758 ε) ℤ F'.adjugate * U)) (τ := aux_decl_102 ε ℂ τ)
    (τ' := aux_decl_102 ε ℂ τ') (Δ := (q : ℂ)⁻¹ • ((aux_decl_102 ε ℂ Λ)⁻¹ * Y)) (by
      rw [complex_eq_of_matrix_lem_94, aux_eq_lem_5979, map_mul, Matrix.smul_mul, Matrix.mul_assoc, aux_sym_10939, ← mul_nonsing_inv_cancel_left _ Y aux_sym_7933.isUnit,
        ← Matrix.mul_assoc (aux_sym_1179 _), ← complex_eq_lem_134 ε h1, ← complex_eq_of_matrix_lem_47, ← Matrix.mul_assoc, ← Matrix.mul_assoc (AuxNs6879.aux_sym_9701 _), ← map_mul, ← map_mul,
        adjugate_mul, map_smul, map_one, AuxNs6879.complex_eq_of_matrix_lem_94, map_one, nonsing_inv_mul_cancel_left _ _ aux_sym_7933.isUnit, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, smul_smul]
      congr 1
      generalize F'.det = d at d1
      push_cast
      field_simp) (fun h0 => pow_ne_zero r h3 (by rw [← e1, h0]; simp))
  refine ⟨_, SymplecticGroup.mem_iff.2 ?_, fun i j => ?_, a1, a2 ▸ e1⟩
  · have : aux_decl_102 (aux_sym_2758 ε) ℤ F'.adjugate * U * J (Fin G) ℤ * (aux_decl_102 (aux_sym_2758 ε) ℤ F'.adjugate * U)ᵀ = (q * F'.det : ℤ) ^ 2 • J (Fin G) ℤ := by
      rw [transpose_mul, ← mul_assoc, mul_assoc _ _ Uᵀ, aux_sym_8753, ← mul_assoc, mul_assoc _ U U, u1, ← aux_eq_lem_10050 ε, eq_of_matrix_lem_689, ← map_smul, ← map_mul,
        ← map_mul, ← map_mul, ← map_smul, mul_smul_comm, ← mul_assoc, adjugate_mul, smul_mul_assoc, smul_mul_assoc,
        smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, one_mul, f1, mul_assoc, ← transpose_mul, adjugate_mul, transpose_smul,
        transpose_one, mul_smul_comm, mul_one, smul_smul, smul_smul]
      congr 2
      ring
    have n0 : ((q * F'.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero (Int.natCast_ne_zero.2 hq.ne') d0
    rw [transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← aux_sym_9508, ← aux_eq_lem_7955, ← aux_sym_2869, ← aux_sym_2869, this, aux_eq_lem_8133,
      smul_smul, smul_smul, Int.cast_pow]
    convert one_smul ℚ _
    field_simp
  · rw [Matrix.smul_apply, aux_sym_345, map_apply, smul_eq_mul, ← div_eq_inv_mul, Rat.intCast_div_eq_divInt]
    simpa [Int.natAbs_mul] using Int.natCast_dvd.1 (Rat.den_dvd _ (q * F'.det))

theorem aux_sym_369 : auxDef_12492 := fun aux_sym_5344 cf g => by
  obtain ⟨c₀, r, aux_sym_6612, cf⟩ := cf (g + g)
  obtain ⟨M₀, m0, aux_sym_5344⟩ := aux_sym_5344 (g * r)
  refine ⟨M₀, m0, fun M hM hd => ?_⟩
  obtain ⟨c₁, aux_sym_5344⟩ := aux_sym_5344 M hM hd
  refine ⟨g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3), fun τ hτ τ' hτ' φ N B Λ hB ⟨aux_sym_5027, ⟨q₀, q0, h_step_15625, hq⟩, aux_sym_8154, aux_sym_2139⟩ hΛ
    ⟨n0, s, s0, hs⟩ => ?_⟩
  let ε : Fin (g * r) ≃ Fin g × Fin r := finProdFinEquiv.symm
  obtain ⟨F, hF : aux_sym_345 F = _⟩ := clear hq
  obtain ⟨F', hF'⟩ : ∃ F', F' = -(J (Fin g) ℤ * Fᵀ * J (Fin g) ℤ) := ⟨_, rfl⟩
  obtain ⟨h1, W, h2⟩ := complex_eq_lem_489 hτ.1 hτ'.1 (X := AuxNs6879.aux_sym_9701 F) (Λ := (q₀ : ℂ) • Λ) (by
    rw [← aux_eq_lem_5979, hF, complex_eq_of_matrix_lem_94, Matrix.mul_smul, hΛ, Matrix.smul_mul, Rat.cast_natCast])
  rw [← Matrix.map_J _ (Int.castRingHom ℂ)] at h1
  replace h1 : AuxNs6879.aux_sym_9701 F' * aux_sym_1179 τ' = aux_sym_1179 τ * ((q₀ : ℂ) • Λ)ᵀ := by rw [hF', map_neg, map_mul, map_mul]; exact h1
  have sp : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x.im = 0 ∧ 0 < x.re ∧ x.re ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨-, aux_sym_7635, aux_sym_4725, -⟩ := (aux_lem_18853 g).1 τ hτ
    obtain ⟨-, aux_sym_7167, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 τ' hτ'
    have c1 : AuxNs6879.aux_sym_1372 F * aux_sym_822 τ = aux_sym_822 τ' * AuxNs6879.aux_sym_1372 F := by rw [← aux_eq_lem_8692, hF, aux_eq_lem_5416, smul_mul_assoc, mul_smul_comm, aux_sym_2139]
    have c2 : aux_sym_9137 τ * AuxNs6879.aux_sym_1372 (F' * F) = (AuxNs6879.aux_sym_1372 F)ᴴ * aux_sym_9137 τ' * AuxNs6879.aux_sym_1372 F := by
      rw [aux_sym_9137, aux_sym_9137, ← eq_neg_of_add_eq_zero_left aux_sym_7635, ← eq_neg_of_add_eq_zero_left aux_sym_7167, conjTranspose_eq_transpose_of_trivial,
        ← mul_assoc, ← transpose_mul, ← c1, transpose_mul, hF', map_mul, map_neg, map_mul, map_mul, aux_eq_lem_14722, eq_of_matrix_lem_570]
      simp only [mul_assoc, neg_mul, mul_neg, ← mul_assoc (J (Fin g) ℝ) (J _ _), J_squared, neg_neg, one_mul]
    have aux_sym_1305 : (AuxNs6879.aux_sym_1372 F).det ≠ 0 := by
      rw [← aux_eq_lem_8692, hF, aux_eq_lem_5416, det_smul, show (toR φ).det = φ.det from ((Rat.castHom ℝ).map_det φ).symm]
      simp [aux_sym_5027, q0.ne']
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := spec aux_sym_4725 (c2 ▸ aux_sym_4350.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 aux_sym_1305.isUnit))) x (by convert hx using 2; exact aux_eq_lem_13068 _)
    refine ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657.trans ?_⟩
    have : (aux_sym_345 (F' * F)).trace = q₀ ^ 2 * aux_decl_777 φ := by
      rw [hF', neg_mul, ← neg_one_smul ℤ, aux_eq_lem_8133, aux_sym_2869, aux_sym_2869, aux_sym_2869, aux_eq_lem_7955, aux_sym_9508, hF, aux_decl_777]
      simp
      ring
    rw [← aux_eq_lem_8692, aux_sym_7320.T.trace_eq_lem_32, this]
    have : (q₀ : ℚ) ^ 2 * aux_decl_777 φ ≤ N ^ 2 * N := (mul_le_mul_of_nonneg_left aux_sym_8154 (by positivity)).trans (by gcongr)
    exact_mod_cast this
  have aux_sym_7584 : ∀ x ∈ spectrum ℂ ((F' * F).map (Int.cast : ℤ → ℂ)), x ≠ 0 ∧ ‖x‖ ≤ (N ^ 3 : ℕ) := fun x hx => by
    obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := sp x hx
    exact ⟨fun h => by simp [h] at aux_sym_5555, by rwa [← abs_re_eq_norm.2 aux_sym_5336, abs_of_pos aux_sym_5555]⟩
  obtain ⟨d1, -, d2⟩ := det_lem_60 _ _ aux_sym_7584 subset_rfl
  obtain ⟨e1, e2, aux_sym_7858⟩ := det_lem_60 _ (((q₀ : ℂ) • Λ)ᵀ * W) aux_sym_7584 fun x hx => by
    obtain ⟨v, v0, aux_sym_6589⟩ := aux_sym_7358.1 hx
    refine aux_sym_7358.2 ⟨aux_sym_1179 τ *ᵥ v, fun h => v0 (funext fun i => by simpa [aux_sym_1179] using congrFun h (.inr i)), ?_⟩
    change AuxNs6879.aux_sym_9701 (F' * F) *ᵥ _ = _
    rw [mulVec_mulVec, map_mul, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, h1, Matrix.mul_assoc, ← mulVec_mulVec, aux_sym_6589, mulVec_smul]
  replace d2 := d2 (RingEquiv.refl ℂ)
  rw [← Int.cast_det, det_mul] at d1 d2
  have d3 : F'.det.natAbs ≤ (N ^ 3) ^ (g + g) := by
    refine (Int.natAbs_le_of_dvd_ne_zero (dvd_mul_right _ F.det) (by exact_mod_cast d1)).trans ?_
    rw [RingEquiv.refl_apply, Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs, Fintype.card_sum, Fintype.card_fin] at d2
    exact_mod_cast d2
  have d0 : F'.det ≠ 0 := fun h => d1 (by simp [h])
  let ρ := reindexAlgEquiv ℤ ℤ (finSumFinEquiv (m := g) (n := g))
  obtain ⟨T, q, hq, qc, t1, -, t2⟩ := cf (ρ (F' * F)) (N ^ 3) fun x hx =>
    sp x (AlgHom.spectrum_apply_subset (reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := g) (n := g))) _ hx)
  obtain ⟨α, a1, a2, a3, aux_sym_6438⟩ := aux_sym_216 ε F F' hF' d0 h1 h2 e1 T hq t1 (by
    ext1 k l
    have := congrFun (congrFun t2 k) l
    rw [map_apply, Polynomial.aeval_algHom_apply, diagonal_apply] at this
    refine ρ.injective (this.trans ?_)
    rw [diagonal_apply]
    split_ifs
    exacts [(map_nsmul _ _ _).symm, (map_zero _).symm])
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 n0
  have dg : ∀ σ ∈ aux_sym_5808 g, ∀ i : aux_sym_6119 g M, aux_sym_9136 M (aux_decl_102 ε ℂ σ) (fun j => i (aux_sym_2758 ε j).1) = aux_sym_9136 M σ i ^ r := fun σ h i => by
    rw [complex_prod_eq_lem_5 ε h, ← Fin.prod_const]
    exact Finset.prod_congr rfl fun k _ => congrArg _ (funext fun j => by simp [aux_decl_224])
  obtain ⟨-, t, t0, ht⟩ := (aux_sym_5344 _ (complex_eq_lem_561 ε hτ).1 (r * B) _ (by positivity) (Nat.mul_pos hq (Int.natAbs_pos.2 d0))
    ⟨Function.ne_iff.2 ⟨_, (dg τ hτ i₀).trans_ne (pow_ne_zero r hi)⟩, s ^ r, pow_ne_zero r s0, fun c => by
      simpa [complex_prod_eq_lem_5 ε hτ, Finset.prod_mul_distrib] using
        aux_decl_100 Finset.univ _ (fun _ => B) fun k _ => hs (aux_decl_224 (aux_sym_2758 ε) c k)⟩).2 α a1 a2
  rw [a3] at ht
  generalize ((aux_sym_9701 α).toBlocks₂₁ * aux_decl_102 ε ℂ τ + (aux_sym_9701 α).toBlocks₂₂).det = Δ at aux_sym_6438 ht
  rw [det_transpose, det_smul, Fintype.card_fin] at aux_sym_6438
  have aux_sym_3759 : (0 : ℝ) ≤ N := N.cast_nonneg
  have aux_sym_9368 : 2 ≤ B + N + 2 := by linarith
  have x1 := one_le_two.trans aux_sym_9368
  have h_step_28263 : (N : ℝ) ^ 3 + 2 ≤ (B + N + 2) ^ 3 := le_trans (by nlinarith [sq_nonneg (N : ℝ)])
    (pow_le_pow_left₀ (by positivity) (show (N : ℝ) + 2 ≤ B + N + 2 by linarith) 3)
  have aux_sym_2926 : (g * r : ℕ) * (N ^ 3 : ℕ) + (r * B + (q * F'.det.natAbs : ℕ) + 2) ^ c₁ ≤
      (B + N + 2) ^ (g * r + 1 + ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁ + 3)) := by
    have aux_sym_7014 : ((q * F'.det.natAbs : ℕ) : ℝ) ≤ (B + N + 2) ^ (3 * c₀ + 3 * (g + g) + 1) := by
      refine le_trans (by exact_mod_cast Nat.mul_le_mul qc d3) (le_trans (b := (B + N + 2) ^ (3 * c₀ + 3 * (g + g))) ?_
        (pow_le_pow_right₀ x1 (Nat.le_succ _))) (b := ((N : ℝ) ^ 3 + 2) ^ c₀ * (N ^ 3) ^ (g + g))
      rw [pow_add _ (3 * c₀), pow_mul, pow_mul]
      gcongr
      linarith
    have aux_sym_619 := le_self_pow₀ x1 (n := 3 * c₀ + 3 * (g + g) + 1) (by omega)
    have aux_sym_2634 : r * B + (q * F'.det.natAbs : ℕ) + 2 ≤ (B + N + 2) ^ (r + 2 + (3 * c₀ + 3 * (g + g) + 1)) := by
      refine le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)
      rw [Nat.cast_add, Nat.cast_two]
      nlinarith [mul_le_mul_of_nonneg_left (show B ≤ _ from le_trans (by linarith) aux_sym_619) (r.cast_nonneg (α := ℝ))]
    have aux_sym_6603 := (pow_le_pow_left₀ (by positivity) aux_sym_2634 c₁).trans ((pow_mul _ _ _).ge.trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ 3)))
    have h_step_14060 := h_step_28263.trans (pow_le_pow_right₀ x1 (Nat.le_add_left 3 ((r + 2 + (3 * c₀ + 3 * (g + g) + 1)) * c₁)))
    refine le_trans ?_ (aux_decl_80 _ _ aux_sym_9368)
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.cast_pow]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) aux_sym_6603
  obtain ⟨s', hs'⟩ := IsAlgClosed.exists_pow_nat_eq (t * Δ * q₀ ^ (g * r)) aux_sym_6612
  have h_step_1397 : Δ ≠ 0 := fun h => pow_ne_zero r e1 (by rw [← aux_sym_6438, h]; simp)
  refine ⟨Function.ne_iff.2 ⟨.inl i₀, pow_ne_zero 2 hi⟩, s', fun h => ?_, fun i => of_complex_lem_668 aux_sym_6612 (by positivity) (mono ?_ aux_sym_2926)⟩
  · rw [h, zero_pow aux_sym_6612.ne'] at hs'
    exact absurd hs'.symm (by simp [t0, h_step_1397, q0.ne'])
  rw [mul_pow, hs']
  obtain i | i := i
  · convert mul (mono (B' := (g * r : ℕ) * (N ^ 3 : ℕ)) (aux_lem_11084 q₀ (g * r)) ?_) (ht (.inr fun j => i (aux_sym_2758 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ hτ]
      ring
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h_step_15625.trans (Nat.le_self_pow three_ne_zero N)) (Nat.cast_nonneg _)
  · convert mul (of_complex_lem_668 (B := (g * r : ℕ) * (N ^ 3 : ℕ)) two_pos (by positivity)
      (aux_sym_6438.symm ▸ mono (pow ⟨e2, fun σ => (aux_sym_7858 σ).trans (aux_le_lem_9885 _ _)⟩ r) ?_))
      (ht (.inl fun j => i (aux_sym_2758 ε j).1)) using 1
    · rw [Sum.elim_inl, Sum.elim_inr, dg τ' hτ']
      ring
    · rw [Fintype.card_fin, Nat.cast_mul, mul_left_comm, mul_assoc]

end aux_sym_6671.aux_sym_10278.T
