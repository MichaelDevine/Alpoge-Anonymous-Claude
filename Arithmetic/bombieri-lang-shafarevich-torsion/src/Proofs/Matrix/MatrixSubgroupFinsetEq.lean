import Proofs.Matrix.MatrixTraceFinrank10

set_option autoImplicit false
noncomputable section
namespace aux_sym_9716.P.AuxNs5199
open Matrix
open aux_sym_9078.aux_sym_7320 (AuxStruct297)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem aux_eq_lem_1874 {R : Type} [Ring R] (δ : ℕ) : aux_sym_364 R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [aux_sym_364, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem aux_lem_114 (aux_sym_2648 : aux_sym_655) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n aux_sym_6885}
    (h : (δ : aux_sym_6885) • A = (δ : aux_sym_6885) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : aux_sym_6885) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (aux_sym_2648.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem aux_lem_290 {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • aux_sym_364 ℚ T') * aux_sym_364 ℚ T = 1 := by
    rw [Matrix.smul_mul, ← aux_sym_1428, h, aux_eq_lem_1874, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← aux_sym_1428] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change aux_sym_364 ℚ (T * T') = aux_sym_364 ℚ (δ • 1)
  rw [aux_eq_lem_1874]
  calc aux_sym_364 ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • aux_sym_364 ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : aux_sym_364 R T * B = A * aux_sym_364 R T) :
    (δ : R) • (B * aux_sym_364 R T') = (δ : R) • (aux_sym_364 R T' * A) := by
  calc (δ : R) • (B * aux_sym_364 R T') = aux_sym_364 R (T' * T) * B * aux_sym_364 R T' := by
        rw [h1, aux_eq_lem_1874]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = aux_sym_364 R T' * A * aux_sym_364 R (T * T') := by
        rw [aux_sym_1428, aux_sym_1428, Matrix.mul_assoc (aux_sym_364 R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (aux_sym_364 R T' * A) := by rw [h2, aux_eq_lem_1874, Matrix.mul_smul, Matrix.mul_one]

theorem aux_lem_7102 (aux_sym_2648 : aux_sym_655) (k : AuxStruct297) (L : aux_sym_10109 (aux_sym_4831 k) ι) (L' : aux_sym_10109 (aux_sym_4831 k) κ) (hi : AuxNs4167 L' L) (hm : aux_sym_7954 k L) :
    aux_sym_7954 k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have aux_sym_10464 : aux_sym_364 ℝ T * L'.j = L.j * aux_sym_364 ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (aux_sym_4831 k)), aux_sym_364 aux_sym_6885 T * L'.ρ s = L.ρ s * aux_sym_364 aux_sym_6885 T := hT
  have h_step_23329 := aux_lem_290 hc hδ hT'
  have hj' : aux_sym_364 ℝ T' * L.j = L'.j * aux_sym_364 ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' h_step_23329 aux_sym_10464.1)).symm
  have h_step_39170 : ∀ s, aux_sym_364 aux_sym_6885 T' * L.ρ s = L'.ρ s * aux_sym_364 aux_sym_6885 T' := fun s =>
    (aux_lem_114 aux_sym_2648 hδ (move hT' h_step_23329 (aux_sym_10464.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, aux_sym_5952, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : aux_sym_364 ℚ T * aux_sym_364 ℚ T' = (δ : ℚ) • 1 := by rw [← aux_sym_1428, h_step_23329, aux_eq_lem_1874]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((aux_sym_364 ℚ T)ᵀ * E * aux_sym_364 ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← aux_sym_5952]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [aux_sym_1428, transpose_mul]
    calc (aux_sym_364 ℚ (φ i))ᵀ * (aux_sym_364 ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((aux_sym_364 ℚ T)ᵀ * E * aux_sym_364 ℚ T)) * (aux_sym_364 ℚ T' * aux_sym_364 ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((aux_sym_364 ℚ (φ i))ᵀ * (aux_sym_364 ℚ T * aux_sym_364 ℚ T')ᵀ * E * (aux_sym_364 ℚ T * aux_sym_364 ℚ T') * aux_sym_364 ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [aux_sym_1428, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [aux_sym_1428, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, h_step_39170, Matrix.mul_assoc]⟩

end aux_sym_9716.P.AuxNs5199
