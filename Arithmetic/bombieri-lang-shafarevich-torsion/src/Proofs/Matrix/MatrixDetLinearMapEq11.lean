import Proofs.NumberField.NumberFieldMvpolyMatrix62
import Proofs.Matrix.MatrixDetFinrankLe

namespace AuxNs4304

open AuxNs2092.K Matrix SchemeGaloisNs

variable {K : AuxStruct297} {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g q : ℕ} (F : AuxNs4899 A e g)

private theorem AuxNs5872.eq_of_matrix_complex_lem_53 {P : Matrix (Fin g) (AuxNs257 g) ℂ} {j B C : Matrix (AuxNs257 g) (AuxNs257 g) ℝ} (h : AuxNs5872 P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i => congrFun₂ e i v)) u

private theorem complex_eq_of_matrix_lem_24 (B C : Matrix (AuxNs257 g) (AuxNs257 g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) := Matrix.map_mul (f := Complex.ofRealHom)

private theorem eq_of_matrix_lem_652 (B C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem complex_eq_of_matrix_lem_26 (C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem aux_lem_4785 (C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ) : (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [eq_of_matrix_lem_652, eq_of_matrix_lem_652, transpose_map]

private theorem matrix_injective_of_complex_lem {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ}
    (hP : N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.fld_501.2.1 (by
  have cast (x : AuxNs257 g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_of_matrix_complex_lem_2 {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ}
    (hP : N * (matrixComplexDef_84 Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.AuxNs2025 Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (AuxNs257 g → ℝ) ≃ₗ[ℝ] V (Fin g) := (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (matrix_injective_of_complex_lem F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) : T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, aux_sym_5201]
    congr 3 <;> exact funext fun i => by simp [hT, aux_sym_822, mulVec, dotProduct]
  · ext <;> simp [hT, aux_sym_5846, mulVec, dotProduct]
  · rw [aux_lem_4785, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, sym, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem complex_eq_of_matrix_lem_91 (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_5201 Ω (aux_sym_5846 l) = matrixComplexDef_84 Ω *ᵥ fun i => ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, aux_sym_5201]
  congr 2

theorem AuxNs4899.aux_lem_26653 {Γ} (X : aux_sym_280 g q (aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014))) Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ aux_sym_5201 X.Ω a)) :
    ∃ T E, F.AuxNs2025 X.Ω N T E ∧ AuxNs1974 F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.aux_sym_5808.aux_lem_29120
  obtain ⟨j, hj, aux_sym_6819⟩ := exists_of_matrix_complex_lem_16 X.aux_sym_5808
  have first (u : AuxNs257 g) : ∃ c : AuxNs257 g → ℤ, N *ᵥ (matrixComplexDef_84 X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ aux_sym_5201 X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, complex_eq_of_matrix_lem_91 X.Ω l ▸ e⟩
  have second (u : AuxNs257 g) : ∃ d : AuxNs257 g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * matrixComplexDef_84 X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : AuxNs257 g → ℤ) ∘ Sum.inl, (Pi.single u 1 : AuxNs257 g → ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, complex_eq_of_matrix_lem_91, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * matrixComplexDef_84 X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ : ∃ C : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, N * (matrixComplexDef_84 X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (AuxNs257 g) (AuxNs257 g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * matrixComplexDef_84 X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (AuxNs257 g) (AuxNs257 g) ℝ} (h : N * (matrixComplexDef_84 X.Ω * B.map ((↑) : ℝ → ℂ)) =
      N * (matrixComplexDef_84 X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.eq_of_matrix_complex_lem_53 (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (AuxNs257 g) (AuxNs257 g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have aux_sym_4261 : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, eq_of_matrix_lem_652, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, complex_eq_of_matrix_lem_26, ← Matrix.mul_assoc (matrixComplexDef_84 _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have aux_sym_7604 : D * C = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.fld_501.eq_of_matrix_complex_lem_53 (by
    dsimp only
    rw [scalar, eq_of_matrix_lem_652, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, complex_eq_of_matrix_lem_26, ← Matrix.mul_assoc, hD, Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_24, complex_eq_of_matrix_lem_26, ← Matrix.mul_assoc (matrixComplexDef_84 _), ← Matrix.mul_assoc, hC,
      F.fld_501.1, ← Matrix.mul_assoc (matrixComplexDef_84 _), hj.1, Matrix.smul_mul, Matrix.mul_smul, hC])
  obtain ⟨T, hT⟩ := exists_of_matrix_complex_lem_2 F hC
  obtain ⟨m, hm⟩ := Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero)) le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, aux_sym_6819.alternating, transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, mul_assoc]
  · have := aux_sym_6819.positive.conjTranspose_mul_mul_same (matrix_injective_of_complex_lem F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul, mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← aux_lem_4785] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, aux_sym_4261, transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared, neg_neg, mul_one, aux_sym_7604,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem AuxNs4899.det_ne_zero_of_matrix_lem_21 {E : Matrix (AuxNs257 g) (AuxNs257 g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) : ∃ Ω N T, aux_sym_4990 Ω ∧ N.det ≠ 0 ∧ F.AuxNs2025 Ω N T E := by
  obtain ⟨Ω, N, C, h_step_54887, hN, hP, rfl⟩ := matrix_det_ne_zero_lem_33 F.fld_501 alt pos
  obtain ⟨T, hT⟩ := exists_of_matrix_complex_lem_2 F hP
  exact ⟨Ω, N, T, h_step_54887, hN, hT⟩

end AuxNs4304
