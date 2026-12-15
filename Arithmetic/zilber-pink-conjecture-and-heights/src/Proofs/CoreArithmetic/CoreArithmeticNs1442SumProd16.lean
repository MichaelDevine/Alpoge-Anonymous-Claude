import Proofs.MatrixLinear.CoreArithmeticNs1442NormLe972

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs192.CoreArithmeticNs1442
open Matrix Complex MatrixLinearNs2372
open CoreArithmeticNs192.ConvexMeasureNs1588 (matrix_linear_eq_lem_10708 cone_2 matrix_linear_eq_lem_120 CoreArithmeticNs1370)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def sumProdDef_16 (X Y Z : AbelianHeightsNs14 g ℝ) : ℝ := (X * Y * X * Z).trace
theorem core_arithmetic_eq_lem_13298 (X Y Z : AbelianHeightsNs14 g ℝ) : sumProdDef_16 X (Y + Z) (Y + Z) = sumProdDef_16 X Y Y + 2 * sumProdDef_16 X Z Y + sumProdDef_16 X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [sumProdDef_16, mul_add, add_mul, trace_add, this]
  ring
theorem combinatorics_graph_eq_of_tendsto_lem_4 {Y Z : AbelianHeightsNs14 g ℝ} (a : PolynomialRingsNs660 Y) (b : PolynomialRingsNs660 Z) (t : ℝ) : PolynomialRingsNs660 (Y + t • Z) := by
  unfold PolynomialRingsNs660 at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : coefficientNorm) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) {Y Z : AbelianHeightsNs14 g ℝ} (a : PolynomialRingsNs660 Y)
include l1 h a
theorem artin_galois_eq_lem_3514 : (matrixMatrixDef_250 τ)⁻¹ * Yᵀ * matrixMatrixDef_250 τ = artinGaloisDef_132 τ * Y * artinGaloisDef_132 τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (matrixMatrixDef_250 τ)⁻¹ = -(artinGaloisDef_132 τ * J _ ℝ) from inv_eq_right_inv (by
    rw [matrixMatrixDef_250, neg_mul_neg, mul_assoc, ← mul_assoc (artinGaloisDef_132 τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), matrixMatrixDef_250]
  unfold PolynomialRingsNs660 at a
  linear_combination (norm := noncomm_ring) artinGaloisDef_132 τ * J (Fin g) ℝ * a * artinGaloisDef_132 τ - artinGaloisDef_132 τ * J_squared (Fin g) ℝ * Y * artinGaloisDef_132 τ
theorem core_arithmetic_ne_zero_lem_346 : (Yᵀ * matrixMatrixDef_250 τ * Y * (matrixMatrixDef_250 τ)⁻¹).trace = sumProdDef_16 (artinGaloisDef_132 τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, artin_galois_eq_lem_3514 l1 h a, sumProdDef_16]
theorem core_arithmetic_lt_lem_384 (n : Y ≠ 0) : 0 < sumProdDef_16 (artinGaloisDef_132 τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, core_arithmetic_ne_zero_lem_346 l1 h a] at this
theorem abs_le_lem_1158 : 0 ≤ sumProdDef_16 (artinGaloisDef_132 τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [sumProdDef_16], (core_arithmetic_lt_lem_384 l1 h a n).le]
theorem artin_galois_le_lem_1308 (b : PolynomialRingsNs660 Z) : 2 * |(Z * Y).trace| ≤ sumProdDef_16 (artinGaloisDef_132 τ) Y Y + sumProdDef_16 (artinGaloisDef_132 τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : PolynomialRingsNs660 (artinGaloisDef_132 τ * Z * artinGaloisDef_132 τ) := by
    unfold PolynomialRingsNs660 at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (artinGaloisDef_132 τ)ᵀ * Zᵀ * c - (artinGaloisDef_132 τ)ᵀ * b * artinGaloisDef_132 τ + c * Z * artinGaloisDef_132 τ
  have e : artinGaloisDef_132 τ * (artinGaloisDef_132 τ * Z * artinGaloisDef_132 τ) * artinGaloisDef_132 τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * artinGaloisDef_132 τ * artinGaloisDef_132 τ - Z * s
  have p := fun t => abs_le_lem_1158 l1 h (combinatorics_graph_eq_of_tendsto_lem_4 a k t)
  simp only [core_arithmetic_eq_lem_13298] at p
  simp only [sumProdDef_16, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def card_iff_lem_18 : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem core_arithmetic_eq_lem_3774 (A : AbelianHeightsNs14 g ℤ) : toR (combinatoricsGraphDef_32 A) = card_iff_lem_18 A := by ext; simp [toR, combinatoricsGraphDef_32, card_iff_lem_18]
theorem core_arithmetic_eq_lem_25754 (δ : IsMultiplicativeSpectrumPoint g) : card_iff_lem_18 δ⁻¹.1 * card_iff_lem_18 δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : IsMultiplicativeSpectrumPoint g) : AbelianHeightsNs14 g ℝ →ₐ[ℝ] AbelianHeightsNs14 g ℝ :=
  .ofLinearMap (.mulRight ℝ (card_iff_lem_18 δ⁻¹.1) ∘ₗ .mulLeft ℝ (card_iff_lem_18 δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (core_arithmetic_eq_lem_25754 δ))) fun A B => (CoreArithmeticNs1442.D.matrix_det_eq_zero_lem_2 (core_arithmetic_eq_lem_25754 δ) A B).symm
theorem core_arithmetic_eq_lem_188 (δ : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g ℝ) : ad δ Y = card_iff_lem_18 δ.1 * Y * card_iff_lem_18 δ⁻¹.1 := rfl
theorem core_arithmetic_eq_lem_10442 (δ : IsMultiplicativeSpectrumPoint g) (Y : AbelianHeightsNs14 g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [core_arithmetic_eq_lem_188, trace_mul_comm, ← mul_assoc, core_arithmetic_eq_lem_25754, one_mul]
theorem core_arithmetic_eq_lem_8180 (δ : IsMultiplicativeSpectrumPoint g) (X Y Z : AbelianHeightsNs14 g ℝ) : sumProdDef_16 (ad δ X) (ad δ Y) (ad δ Z) = sumProdDef_16 X Y Z := by
  simp only [sumProdDef_16, ← map_mul, core_arithmetic_eq_lem_10442]
theorem core_arithmetic_eq_lem_22642 (δ : IsMultiplicativeSpectrumPoint g) {Y : AbelianHeightsNs14 g ℝ} (a : PolynomialRingsNs660 Y) : PolynomialRingsNs660 (ad δ Y) := by
  have s := congrArg card_iff_lem_18 (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show card_iff_lem_18 (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show card_iff_lem_18 δ.1ᵀ = (card_iff_lem_18 δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (core_arithmetic_eq_lem_25754 δ)
  have j := congrArg transpose i
  unfold PolynomialRingsNs660 at *
  rw [transpose_mul, transpose_one] at j
  rw [core_arithmetic_eq_lem_188, transpose_mul, transpose_mul]
  generalize card_iff_lem_18 δ⁻¹.1 = b at *
  generalize card_iff_lem_18 δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem core_arithmetic_exists_lem_870 (sqrtNormIntegralDef : ArtinGaloisNs94) (δ : IsMultiplicativeSpectrumPoint g) {τ : ArtinGaloisNs1088 g} (h : τ ∈ absDef_314 g) : artinGaloisDef_132 (arithmeticAction δ.1 τ) = ad δ (artinGaloisDef_132 τ) := by
  rw [(sqrtNormIntegralDef g).1, (((sqrtNormIntegralDef g).2.2.2 _ ((sqrtNormIntegralDef g).2.1 δ).1).2 τ h).2.1, core_arithmetic_eq_lem_3774, inv_eq_left_inv (core_arithmetic_eq_lem_25754 δ), core_arithmetic_eq_lem_188]
variable (K : ArtinGaloisNs2300 Q g)
theorem prod_exists_lem_4 : ∃ (D : ℕ) (C : Fin m → AbelianHeightsNs14 g ℤ), 0 < D ∧ ∀ i, card_iff_lem_18 (C i) = (D : ℝ) • K.IsNormLePred22 ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × artinGaloisDef_1040 g × artinGaloisDef_1040 g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), ArtinGaloisNs2300.IsNormLePred22, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem artin_galois_eq_lem_24 (δ : IsMultiplicativeSpectrumPoint g) (h : MatrixLinearNs1734 m ℤ) (e : ∀ v, ad δ (K.IsNormLePred22 ℝ v) = K.IsNormLePred22 ℝ (primeDef ℝ h *ᵥ v)) : K.Lift (combinatoricsGraphDef_32 δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.IsNormLePred22 ℚ v) = K.IsNormLePred22 ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, ArtinGaloisNs2300.IsNormLePred22, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : AbelianHeightsNs14 g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, core_arithmetic_eq_lem_3774, show (fun i => ((primeDef ℚ h *ᵥ v) i : ℝ)) = primeDef ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [primeDef, mulVec, dotProduct], ← e, core_arithmetic_eq_lem_188, mul_assoc, core_arithmetic_eq_lem_25754, mul_one]
end N
open N

theorem deriv_norm_integral_le_lem_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (alg : ArtinGaloisStruct436) (convex_measure_exists_lem_240 : IsAnalyticExistsPred8) : IsCoreArithmeticExistsPred84 := by
  intro m g Q K N MatrixLinearNs996 z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := convex_measure_exists_lem_240 m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have mvpolyPolyDef_720 : ∀ z ∈ K.MatrixLinearProductsNs, ∀ v, ∃ w, artinGaloisDef_132 (K.sumDef_80 z) * K.IsNormLePred22 ℝ v * artinGaloisDef_132 (K.sumDef_80 z) = K.IsNormLePred22 ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg convex_measure_exists_lem_240
  obtain ⟨D, C, CoreArithmeticNs646, hC⟩ := prod_exists_lem_4 K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, sumProdDef_16 (artinGaloisDef_132 (K.sumDef_80 z)) (K.IsNormLePred22 ℝ (Pi.single i 1)) (K.IsNormLePred22 ℝ (Pi.single i 1)))
  have matrixLinearDef_936 := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', complexAnalyticDef_58⟩ => ?_⟩
  choose X hX using c
  have zmodDef_180 : card_iff_lem_18 δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • card_iff_lem_18 (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one card_iff_lem_18, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [card_iff_lem_18]
  obtain ⟨V, hV⟩ : ∃ V : MatrixLinearNs1734 m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.IsNormLePred22 ℝ - K.IsNormLePred22 ℝ ∘ₗ (primeDef ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.IsNormLePred22 ℝ v) = y v + K.IsNormLePred22 ℝ (primeDef ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have IsMatrixSumEqPred2 : ∀ v, PolynomialRingsNs660 (y v) := fun v => by simpa [hy] using combinatorics_graph_eq_of_tendsto_lem_4 (core_arithmetic_eq_lem_22642 δ (sp v)) (sp (primeDef ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.IsNormLePred22 ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (card_iff_lem_18 _).trace at a
    have b : ∀ Y, ad δ Y = Y + (card_iff_lem_18 δ.1 * Y - Y * card_iff_lem_18 δ.1) * card_iff_lem_18 δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (core_arithmetic_eq_lem_25754 δ), mul_one, add_sub_cancel, core_arithmetic_eq_lem_188]
    rw [eq_sub_of_add_eq (hy _).symm, b, zmodDef_180, add_mul 1, mul_add (K.IsNormLePred22 ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.IsNormLePred22 ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← CoreArithmeticNs1442.D.matrix_eq_lem_2852, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      primeDef, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.IsNormLePred22 ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ primeDef ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := core_arithmetic_eq_lem_10442 δ (K.IsNormLePred22 ℝ v * K.IsNormLePred22 ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.IsNormLePred22 ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show primeDef ℝ (Q - Mᵀ * Q * M) = primeDef ℝ Q - primeDef ℝ (Mᵀ * Q * M) by ext; simp [primeDef], CoreArithmeticNs1442.D.matrix_eq_lem_2852, CoreArithmeticNs1442.D.matrix_eq_lem_2852, sub_mulVec,
      dotProduct_sub, show primeDef ℝ Mᵀ = (primeDef ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : artinGaloisDef_132 (K.sumDef_80 z') = ad δ (artinGaloisDef_132 (K.sumDef_80 z)) := complexAnalyticDef_58 ▸ core_arithmetic_exists_lem_870 sqrtNormIntegralDef δ s
  have h3 : ∀ w v, sumProdDef_16 (artinGaloisDef_132 (K.sumDef_80 z')) (K.IsNormLePred22 ℝ w) (y v) = 0 := fun w v =>
    (mvpolyPolyDef_720 z' hz' w).elim fun u e => by rw [sumProdDef_16, e, h1]
  have h4 : ∀ i, sumProdDef_16 (artinGaloisDef_132 (K.sumDef_80 z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => abs_le_lem_1158 l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← core_arithmetic_eq_lem_8180 δ (artinGaloisDef_132 (K.sumDef_80 z)), ← e', hy, core_arithmetic_eq_lem_13298, h3]
    linarith [abs_le_lem_1158 l1 s' (sp (primeDef ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := artin_galois_le_lem_1308 l1 s' (IsMatrixSumEqPred2 (Pi.single j 1)) (IsMatrixSumEqPred2 (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, primeDef, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast matrixLinearDef_936
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have core_arithmetic_eq_lem_23628 := artin_galois_eq_lem_24 K δ M fun v => by
    obtain ⟨u, e⟩ := mvpolyPolyDef_720 z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (core_arithmetic_lt_lem_384 l1 s' (IsMatrixSumEqPred2 v) n).ne' (by
      have b := h3 (primeDef ℝ M *ᵥ v) v
      rw [sumProdDef_16] at b ⊢
      rw [b] at a
      simpa [primeDef] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : IsMultiplicativeSpectrumPoint g, combinatoricsGraphDef_32 δ⁻¹.1 * combinatoricsGraphDef_32 δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨matrix_linear_eq_lem_120 h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (CoreArithmeticNs1442.D.det_abs_eq_lem_8 core_arithmetic_eq_lem_23628 (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, core_arithmetic_eq_lem_23628⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h core_arithmetic_eq_lem_23628).1
  · change primeDef ℂ _ *ᵥ primeDef ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← CoreArithmeticNs1442.D.matrix_eq_lem_2852, h.mul_inv, CoreArithmeticNs1442.D.matrix_eq_lem_76, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end CoreArithmeticNs192.CoreArithmeticNs1442
