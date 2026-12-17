import Proofs.Matrix.MatrixFinrankSubmoduleEq10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_10278.R
open Matrix Complex aux_sym_6671.L
open aux_sym_9078 (aux_sym_3628 AuxNs196 aux_sym_6975 aux_sym_5808 aux_sym_822 aux_sym_9036 aux_sym_1179 toR aux_sym_345 matrixDef_73 aux_sym_2941 aux_sym_2528 aux_lem_18853 aux_lem_15994)
open aux_sym_9078.AuxNs6879 (aux_sym_267)
open W (aux_sym_1830 AuxNs173 aux_sym_4831 aux_sym_1372 aux_sym_816 AuxNs5263 auxDef_194 matrixDef_334)
open aux_sym_10665 (aux_decl_156 aux_sym_6806 aux_sym_364)
open aux_sym_9078.aux_sym_7320.T (aux_eq_lem_13430 aux_eq_lem_446 aux_eq_lem_6066 up)
open aux_sym_10665.P (aux_sym_4150 det_complex_eq_lem_14 aux_sym_92 E aux_decl_406)
open AuxStruct23 (aux_sym_304)
open W (aux_sym_5458)
open aux_sym_6671.aux_sym_10278.T (aux_decl_80)
variable {D : AuxStruct54} {g B : ℕ} {q : ℚ} {l : aux_sym_5046 D.n ℚ} {r : Fin D.n → AuxNs196 g ℚ} {τ : aux_sym_3583 D.n ℝ → aux_sym_3628 g} {x y v : aux_sym_3583 D.n ℝ} {ξ : aux_sym_3583 D.n ℂ}
  {σ : aux_sym_3628 g} {T : ℝ} {B₀ : aux_sym_2504 D.L D.y₀}
abbrev aux_sym_10798 {ι : Type} [Fintype ι] [DecidableEq ι] : Matrix ι ι ℤ →+* Matrix ι ι ℂ := aux_sym_9078.AuxNs6879.aux_sym_9701

theorem aux_eq_lem_16057 (δ : aux_sym_9078.aux_sym_5458 g) (h : σ ∈ aux_sym_5808 g) : aux_sym_10798 δ.1 * aux_sym_1179 σ = aux_sym_1179 (aux_sym_9078.aux_sym_47 δ.1 σ) * aux_sym_9078.den δ.1 σ := by
  rw [← fromBlocks_toBlocks (aux_sym_10798 δ.1), aux_sym_1179, aux_sym_1179, fromBlocks_mul_fromRows, fromRows_mul, aux_sym_9078.aux_sym_47,
    nonsing_inv_mul_cancel_right _ _ (((aux_lem_15994 g).2.1 δ).2 σ h).1.isUnit, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul]
  rfl
theorem aux_eq_lem_10098 (h : σ ∈ aux_sym_5808 g) : complexDef_523 (I • aux_sym_267 (aux_sym_822 σ)) = aux_sym_1179 σ * ((aux_sym_9036 (aux_sym_2528 σ) * aux_sym_1179 σ)⁻¹ * aux_sym_9036 (aux_sym_2528 σ)) := by
  obtain ⟨j, -, a, b⟩ := aux_sym_7358 h
  have e : complexDef_523 (I • aux_sym_267 (aux_sym_822 σ)) = (2 : ℂ)⁻¹ • (1 - I • aux_sym_267 (aux_sym_822 σ)) := by rw [complexDef_523, smul_mul_smul_comm, j, I_mul_I, neg_smul_neg, one_smul]
  have k := eq_of_matrix_complex_lem_234 (τ := σ) (Y := complexDef_523 (I • aux_sym_267 (aux_sym_822 σ))) (by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, a, smul_smul, mul_neg, I_mul_I]; simp)
  have k' : aux_sym_9036 (aux_sym_2528 σ) * complexDef_523 (I • aux_sym_267 (aux_sym_822 σ)) = aux_sym_9036 (aux_sym_2528 σ) := by
    rw [e, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, b, smul_smul, I_mul_I, Matrix.mul_one]; module
  rw [k, ← Matrix.mul_assoc] at k'
  nth_rw 2 [← k']
  rwa [nonsing_inv_mul_cancel_left _ _ (aux_lem_28021 (aux_sym_2528 σ) σ ▸ det_ne_zero_lem_6 h).isUnit]
section
variable (hB : AuxNs564 D.L D.y₀ D.y₀ B₀)
include hB
theorem matrix_det_eq_lem_80 {M : aux_sym_5046 D.n ℂ} (hx : x ∈ D.X) (a : N.AuxNs120 D M) (t : N.complexDef_122 D M x y) :
    ∃ u : Matrix (Fin (W.aux_decl_190 D)) (Fin (W.aux_decl_190 D)) ℂ, M * aux_sym_304 D B₀ x = aux_sym_304 D B₀ y * u ∧ u.det = D.aux_sym_9256 M x := by
  have s := aux_sym_2281.MatrixDetNs56.complex_lem_213 hB
  have p := aux_sym_2281.MatrixDetNs56.aux_eq_lem_1168 (D := aux_sym_2281.MatrixDetNs56.aux_sym_9701 _) hB.2.1
  rw [← aux_sym_10665.P.aux_eq_lem_5369, ← aux_sym_10665.P.aux_eq_lem_9843] at s p
  have e := congrArg (· * of B₀) (aux_sym_10665.P.aux_lem_2414 aux_lem_6194 aux_lem_11768 hx a t)
  simp only [Matrix.mul_assoc, p] at e
  refine ⟨((of B₀)ᴴ * aux_sym_9261 D.L ℂ * of B₀)⁻¹ * ((of B₀)ᴴ * aux_sym_9261 D.L ℂ * (M * E D x * of B₀)), e.trans ?_, ?_⟩
  · rw [s]
    simp only [aux_sym_304, Matrix.mul_assoc]
  · rw [det_mul, ← det_complex_eq_lem_14 hB, ← aux_sym_10665.P.eq_of_complex_lem_1033, mul_left_comm, det_nonsing_inv_mul_det _ (aux_sym_2281.MatrixDetNs56.aux_decl_156 hB).isUnit, mul_one]
theorem det_complex_ne_zero_lem_4 (hy : y ∈ D.X) : ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ y).det ≠ 0 ∧
    D.aux_sym_68 y = aux_sym_304 D B₀ y * (((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ y)⁻¹ * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ)) := by
  obtain ⟨b, m, e, e'⟩ := aux_decl_26 aux_sym_4150 hy
  have f := ((aux_lem_25823 _ D.L _ D.mem).2.2.2.2.2.2 b m).2.1 B₀ hB
  rw [e, ← e'] at f
  exact ⟨aux_sym_2281.MatrixDetNs56.aux_decl_156 f, AuxStruct23.complex_eq_of_matrix_lem_80 (AuxStruct23.aux_eq_lem_14501 aux_lem_25823 hy) (aux_sym_10142 hy) f.2.1 f.2.2⟩
theorem det_complex_eq_lem_9 (x y : aux_sym_3583 D.n ℝ) :
    D.aux_sym_9256 (aux_sym_6806 D y) x * ((of B₀)ᴴ * aux_sym_9261 D.L ℂ * of B₀).det = ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ x).det := by
  rw [A.aux_eq_lem_9603, aux_sym_10665.P.eq_of_complex_lem_1033, det_complex_eq_lem_14 hB, aux_sym_304, aux_sym_304, conjTranspose_mul, Matrix.mul_assoc _ _ (aux_sym_9261 D.L ℂ), ← complex_eq_lem_607]
  simp only [Matrix.mul_assoc]
end
variable (l τ B₀) in
def aux_sym_7951 (p b : ℕ) (𝒥 : aux_sym_3583 D.n ℝ → ℂ) (C : ℂ) : Prop := C ≠ 0 ∧ ∀ x ∈ aux_sym_4831 D (aux_sym_1372 l), 𝒥 x ≠ 0 ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l),
  𝒥 x * star (𝒥 y) * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ x).det ^ p = C * (aux_sym_9036 (aux_sym_2528 (τ y)) * aux_sym_1179 (τ x)).det ^ b
section
variable (h : aux_sym_8690 D l r τ B q) (hB : AuxNs564 D.L D.y₀ D.y₀ B₀) {𝒥 : aux_sym_3583 D.n ℝ → ℂ} {p b : ℕ}
include h hB
theorem exists_of_det_norm_lem (k : aux_sym_8323) {C : ℝ} (a : D.aux_sym_8435 𝒥) (C0 : 0 < C) (e : ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ‖𝒥 y‖ ^ 2 * aux_decl_156 D y ^ p = C * ((τ y).map im).det ^ b) :
    ∃ C, aux_sym_7951 l τ B₀ p b 𝒥 C := by
  refine ⟨C * ((of B₀)ᴴ * aux_sym_9261 D.L ℂ * of B₀).det ^ p / ((2 * I) ^ g) ^ b, by simp [C0.ne', aux_sym_2281.MatrixDetNs56.aux_decl_156 hB],
    fun x hx => ⟨aux_sym_9316 h C0 e hx, fun y hy => ?_⟩⟩
  rw [← det_complex_eq_lem_9 hB, aux_lem_28021, div_mul_eq_mul_div, eq_div_iff (by simp)]
  linear_combination ((of B₀)ᴴ * aux_sym_9261 D.L ℂ * of B₀).det ^ p * aux_sym_5331 h k a C0 e hx hy
theorem aux_sym_7951.ext {C : ℂ} (P : aux_sym_7951 l τ B₀ p b 𝒥 C) (hx : x ∈ aux_sym_4831 D (aux_sym_1372 l)) (hy : y ∈ aux_sym_4831 D (aux_sym_1372 l)) (f : aux_decl_322 l *ᵥ ξ = ξ) (m : D.pm x *ᵥ ξ = ξ) :
    𝒥 x * star (𝒥 y) * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * (D.e2 ξ * aux_sym_304 D B₀ x)).det ^ p =
      C * (aux_sym_9036 (aux_sym_2528 (τ y)) * ((1 + aux_sym_9299 r ξ) * aux_sym_1179 (τ x))).det ^ b := by
  refine ext1 h hx f m (F := fun ξ => 𝒥 x * star (𝒥 y) * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * (D.e2 ξ * aux_sym_304 D B₀ x)).det ^ p)
    (G := fun ξ => C * (aux_sym_9036 (aux_sym_2528 (τ y)) * ((1 + aux_sym_9299 r ξ) * aux_sym_1179 (τ x))).det ^ b)
    (((det_complex_of_matrix_lem_18 fun i j => ?_).pow p).const_mul _) (((det_complex_of_matrix_lem_18 fun i j => ?_).pow b).const_mul _) fun z hz => ?_
  · simp only [AuxStruct54.e2, ad, sq, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  · simp only [aux_sym_9299, Fintype.linearCombination_apply, mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    fun_prop
  obtain ⟨c1, c2, -⟩ := ((aux_lem_6194 D).1 x hx.1).2 z hz.1
  obtain ⟨u, u1, -⟩ := matrix_det_eq_lem_80 hB hx.1 ((aux_lem_11768 D).1 _ (((aux_lem_11768 D).2.2 x hx.1).2.1 _ c1)) c2
  obtain ⟨W, aux_sym_3055, aux_sym_2416⟩ := aux_sym_8472 h hz hx
  obtain ⟨aux_sym_6713, g1⟩ := det_complex_ne_zero_lem_4 hB hx.1
  have aux_sym_8753 : ((aux_sym_304 D B₀ x)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ z).det * u.det = ((aux_sym_304 D B₀ x)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ x).det := by
    rw [← det_mul, Matrix.mul_assoc, ← u1, ← det_eq_of_matrix_complex_lem_25 aux_sym_6713 g1, aux_sym_10665.P.aux_sym_10261 hx.1 c1, aux_sym_10665.P.aux_eq_lem_9013 hx.1, add_sub_cancel, det_one, one_mul]
  replace aux_sym_2416 := congrArg det aux_sym_2416
  have a1 := (P.2 z hz).2 x hx
  have a2 := (P.2 x hx).2 x hx
  rw [det_mul, ← aux_lem_28021, ← aux_lem_28021] at aux_sym_2416
  rw [← aux_sym_2416, mul_pow, ← mul_assoc, ← a1, ← aux_sym_8753, mul_pow] at a2
  simp only [u1, aux_sym_3055, ← Matrix.mul_assoc, det_mul, mul_pow]
  refine mul_right_cancel₀ (mul_ne_zero (star_ne_zero.2 (P.2 x hx).1) (pow_ne_zero p (left_ne_zero_of_mul (aux_sym_8753 ▸ aux_sym_6713)))) ?_
  linear_combination star (𝒥 y) * ((aux_sym_304 D B₀ y)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ z).det ^ p * a2 +
    star (𝒥 x) * ((aux_sym_304 D B₀ x)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_304 D B₀ z).det ^ p * W.det ^ b * (P.2 z hz).2 y hy
end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem of_matrix_subring_lem (S : Subring ℂ) (A : Matrix ι ι ℤ) : aux_sym_10343 S (aux_sym_10798 A) := fun _ _ => intCast_mem S _
def aux_sym_10453 (T : ℝ) (P P' : Matrix ι ι ℤ) (H : Matrix ι ι ℂ) : Prop := aux_sym_10343 aux_decl_411.toSubring H ∧
  ∃ d : ℕ, 0 < d ∧ d ≤ T ∧ AuxNs643 T 1 ((d : ℂ) • (aux_sym_10798 P' * H * aux_sym_10798 P))
end
theorem aux_lem_7917 (sp : submoduleRingHomComplexDef_3) (n : ℕ) : ∃ c : ℕ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (matrixDef_73 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (matrixDef_73 u)ᵀ * Q = -(Q * matrixDef_73 u)) →
    aux_sym_10453 (T ^ c) P P' (I • aux_sym_267 A) := by
  obtain ⟨c₀, sp⟩ := aux_sym_4795 sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : matrixDef_73 P * matrixDef_73 P' = 1 := by rw [← aux_eq_lem_13430, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, matrixDef_73 ((P' * u * P).submatrix ε ε) = (matrixDef_73 P' * matrixDef_73 u * matrixDef_73 P).submatrix ε ε := fun u => by
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430]; rfl
  have aux_sym_6568 : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((matrixDef_73 P)ᴴ * Q * matrixDef_73 P).submatrix ε ε) ((matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine aux_sym_6568 ?_
      linear_combination (norm := noncomm_ring) matrixDef_73 P' * (hA + A * e' * A * matrixDef_73 P * matrixDef_73 P' * A + A * A * e' * A) * matrixDef_73 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (matrixDef_73 P) ∘ₗ
      LinearMap.mulLeft ℝ (matrixDef_73 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine aux_sym_6568 ?_
        linear_combination (norm := noncomm_ring) (matrixDef_73 P)ᵀ * ((hU u m).2.2 + (matrixDef_73 u)ᵀ * e2 * Q + Q * e' * matrixDef_73 u) * matrixDef_73 P)
  have aux_sym_5555 : ∀ i j, (aux_sym_10798 P' * I • aux_sym_267 A * aux_sym_10798 P) i j = I * (matrixDef_73 P' * A * matrixDef_73 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068, ← aux_sym_9078.AuxNs6879.aux_eq_lem_13068,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (aux_sym_5684 t (by omega))), fun i j => ?_⟩
  · convert ((of_matrix_subring_lem _ P).mul (show aux_sym_10343 aux_decl_411.toSubring _ from fun i j => (aux_sym_5555 i j).symm ▸ mem_of_ring_hom_complex_lem_9 (d2 _ _).2)).mul (of_matrix_subring_lem _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (aux_sym_10798 P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, aux_sym_5555, pow_one]
    exact W.aux_sym_3091.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((aux_decl_80 _ _ t).trans (aux_sym_5684 t (by omega))))
theorem aux_sym_1184 (hy : y ∈ D.X) (cs : ∀ v w, (v ⬝ᵥ aux_sym_9261 D.L ℝ *ᵥ w) ^ 2 ≤ aux_sym_8639 D y v * aux_sym_8639 D y w) {P : aux_sym_5527 D.n} (t : 2 ≤ T) (t1 : D.n ≤ T) {k : ℕ}
    (hP : ∀ i, aux_sym_8639 D y (aux_sym_3459 (P.1ᵀ i)) ≤ T ^ k) {w : aux_sym_3583 D.n ℤ} (hw : aux_sym_8639 D y (aux_sym_3459 w) ≤ T ^ k) (i : Fin D.n) :
    |((P⁻¹.1 *ᵥ w) i : ℝ)| ≤ T ^ (D.n + k * D.n) := by
  have d0 : (P.1ᵀ * (aux_sym_9261 D.L ℤ * P.1)).det ≠ 0 := by
    have := (isUnit_iff_isUnit_det _).1 P.isUnit |>.ne_zero
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero this (mul_ne_zero (fun z => det_ne_zero_lem_7 (R := ℝ) D.mem (((Int.castRingHom ℝ).map_det (aux_sym_9261 D.L ℤ)).symm.trans
      (by rw [z, map_zero]))) this)
  have e := congrFun (cramer_eq_adjugate_mulVec (P.1ᵀ * (aux_sym_9261 D.L ℤ * P.1)) ((P.1ᵀ * (aux_sym_9261 D.L ℤ * P.1)) *ᵥ P⁻¹.1 *ᵥ w)) i
  rw [mulVec_mulVec _ (adjugate _), adjugate_mul, smul_mulVec, one_mulVec, mulVec_mulVec, mul_assoc, mul_assoc, Units.mul_inv, mul_one,
    ← mulVec_mulVec, cramer_apply, Pi.smul_apply, smul_eq_mul] at e
  have b := det_le (abv := AbsoluteValue.abs) (x := T ^ k) (A := (((P.1ᵀ * (aux_sym_9261 D.L ℤ * P.1)).updateCol i
    (P.1ᵀ *ᵥ aux_sym_9261 D.L ℤ *ᵥ w)).map (Int.cast : ℤ → ℝ))) fun a b => by
      rw [map_apply, updateCol_apply]
      split_ifs
      exacts [aux_le_lem_7554 t ((aux_eq_lem_11333 (P.1ᵀ a) w ▸ cs _ _ :).trans (aux_le_lem_395 t (hP a) hw (aux_le_lem_5219 hy _))),
        aux_le_lem_7554 t ((aux_eq_lem_11333 (P.1ᵀ a) (P.1ᵀ b) ▸ cs _ _ :).trans (aux_le_lem_395 t (hP a) (hP b) (aux_le_lem_5219 hy _)))]
  rw [← Int.cast_det, e, AbsoluteValue.abs_apply, Int.cast_mul, abs_mul, Fintype.card_fin, nsmul_eq_mul, ← pow_mul] at b
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs d0)).trans (b.trans (aux_le_lem_395 t (le_trans
    (by exact_mod_cast Nat.factorial_le_pow D.n) (pow_le_pow_left₀ (Nat.cast_nonneg _) t1 _)) le_rfl (by positivity)))
theorem aux_sym_5356.mono {P : aux_sym_5527 D.n} {δ : aux_sym_9078.aux_sym_5458 g} (h : aux_sym_5356 D τ y T P δ) (t : 0 < T) {T' : ℝ} (k : T ≤ T') : aux_sym_5356 D τ y T' P δ :=
  ⟨fun i => (h.hP i).trans k, fun i j => (h.aux_sym_5952 i j).trans k, fun A s i j => (h.hA A s i j).trans
    (mul_le_mul_of_nonneg_right k (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (h.hA A s i j)) t))⟩
theorem aux_sym_6591 (aux_sym_3555 : aux_sym_9078.auxDef_12687) (nu : AuxNs1720) (aux_sym_4711 : auxDef_4082) (aux_sym_7392 : auxDef_961) (sp : submoduleRingHomComplexDef_3) : auxDef_8334 fun c q D _ l r τ B => ∃ m V R, aux_sym_9732 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), aux_sym_5458 D Z y → ∃ P δ, aux_sym_5356 D τ y T P δ ∧
      aux_sym_10453 T P.1 P⁻¹.1 (aux_decl_427 D.L (aux_sym_135 y)) ∧ aux_sym_10453 T δ⁻¹.1 δ.1 (I • aux_sym_267 (aux_sym_822 (τ y))) := fun n g q => by
  obtain ⟨c, aux_sym_4982⟩ := aux_sym_4982 aux_sym_3555 aux_sym_4711 n g q
  obtain ⟨c', tr⟩ := tor nu aux_sym_7392 n
  obtain ⟨c₁, sp⟩ := aux_lem_7917 sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 aux_sym_5336 h => ?_⟩
  obtain ⟨m, V, R, z, aux_sym_4982⟩ := aux_sym_4982 D l r τ B n1 s1 aux_sym_5336 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, aux_sym_9222, aux_sym_8421⟩, aux_sym_4982⟩ := aux_sym_4982 Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have aux_sym_1247 := (pow_mul _ _ _).ge.trans ((aux_sym_5684 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have aux_sym_1403 : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, aux_sym_10453 ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      aux_sym_10453 T' P P' H := fun ⟨a, d, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ => ⟨a, d, aux_sym_8407, aux_sym_6691.trans aux_sym_1247, fun i j => W.aux_sym_3091.mono (aux_sym_5404 i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, aux_sym_8421.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, aux_sym_4982⟩ := aux_sym_4982 y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 aux_sym_9222 aux_sym_4982.hP
  obtain ⟨U', u1, aux_sym_8753⟩ := submodule_le_lem_12 h z hy u t t2 aux_sym_8421
  obtain ⟨aux_sym_7167, -, aux_sym_4350, -⟩ := (aux_lem_18853 g).1 _ (aux_sym_178 h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, aux_sym_4982.mono (by linarith) l1, ?_, aux_sym_1403 (sp _ _ _ U' _ _ _ (by simp) t' (aux_sym_9078.aux_sym_7320.T.aux_lem_84 δ) aux_sym_4350
    (by rw [pow_three, aux_sym_7167, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (aux_sym_8753 A a).2.2.2, ?_⟩)⟩
  · rw [aux_decl_427, complex_eq_lem_106]
    refine aux_sym_1403 (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (aux_lem_13689 (aux_sym_10142 hy.1)) (aux_sym_10142 hy.1).1
      (Submodule.mem_comap (f := aux_sym_5248 D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (aux_eq_lem_3001 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, aux_sym_6438⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (aux_sym_1184 hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (aux_sym_4982.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (aux_sym_5684 t (by nlinarith))
      rw [aux_eq_lem_7753, show (ad D.L ℤ a).map _ = _ from (aux_eq_lem_3001 a).symm]
      exact (cs _ _).1.trans (aux_le_lem_395 t a3 ((aux_sym_4982.hP j).trans_eq (pow_one T).symm) (aux_le_lem_5219 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact eq_of_matrix_lem_735 (by rw [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_3001, ← aux_eq_lem_3001, ← sub_eq_zero, ← aux_eq_lem_5927, aux_sym_6438 a' m', aux_eq_zero_lem_1359])
    · have := aux_eq_lem_5927 (L := D.L) y (aux_sym_3459 a)
      rw [a2, aux_eq_zero_lem_1359] at this
      rw [← aux_eq_lem_3001, aux_sym_6671.L.aux_sym_9137, aux_sym_2332]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (aux_sym_9261 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        aux_eq_lem_351 (L := D.L) (aux_sym_3459 a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := aux_sym_4982.hA _ (aux_sym_8753 A a).1 i j
    rw [← aux_eq_lem_13430, ← aux_eq_lem_13430, aux_eq_lem_7106 (aux_sym_178 h hy) (aux_sym_8753 A a).1 (aux_sym_8753 A a).2.1] at this
    exact aux_le_lem_7554 t (this.trans ((mul_le_mul_of_nonneg_left (aux_sym_8753 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (aux_sym_5684 t (by omega)))))
  · have : _ = _ := (aux_sym_8753 A a).1
    rw [aux_sym_9078.aux_sym_9137]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * aux_sym_822 (τ y) - J (Fin g) ℝ * (aux_sym_8753 A a).2.1
theorem aux_sym_5615 (aux_sym_5344 : auxDef_5048) (aux_sym_3546 : auxDef_11465) : auxDef_8334 fun c _ D _ l _ _ B => ∀ y ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ x ∈ aux_sym_4831 D (aux_sym_1372 l), ∃ Z ≤ (B + 2) ^ c, aux_sym_5458 D Z x :=
  fun n g q => by
  obtain ⟨c, aux_sym_5344⟩ := aux_sym_5344 n
  obtain ⟨c', aux_sym_3546⟩ := aux_sym_3546 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 aux_sym_5336 h y hy => ?_⟩
  obtain ⟨y, hy, aux_sym_5944, -⟩ := aux_sym_5344 D B n1 s1 aux_sym_5336 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := aux_sym_3546 D B n1 s1 aux_sym_5336 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨aux_sym_5944.1, fun a n => (aux_sym_5944.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (aux_le_lem_5219 aux_sym_5944.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]

end aux_sym_6671.aux_sym_10278.R
