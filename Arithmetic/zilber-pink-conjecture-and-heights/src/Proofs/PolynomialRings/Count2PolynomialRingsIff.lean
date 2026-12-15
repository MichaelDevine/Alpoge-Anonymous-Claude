import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040
import Proofs.MatrixLinear.Count2AbelianHeightsNs112
import Proofs.CoreArithmetic.PolynomialRingsNs1066ExpAbsEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.Count2
open Matrix Complex PolynomialRingsNs410

variable {g : ℕ}

theorem polynomial_rings_iff_of_matrix_lem {n : Type} (τ : ArtinGaloisNs1088 g) (Z : Matrix (artinGaloisDef_1040 g) n ℂ) : matrixDef_792 τ * Z = 0 ↔ MatrixLinearNs192 τ * Z = 0 := by
  have e1 : MatrixLinearNs192 τ = fromRows (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) * matrixDef_792 τ := by
    simp [MatrixLinearNs192, matrixDef_792, fromRows_mul_fromCols]
  have e2 : matrixDef_792 τ = fromCols (1 : ArtinGaloisNs1088 g) (0 : ArtinGaloisNs1088 g) * MatrixLinearNs192 τ := by
    simp [MatrixLinearNs192, matrixDef_792, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem polynomial_rings_iff_of_matrix_lem_2 {n : Type} (τ : ArtinGaloisNs1088 g) (Z : Matrix n (artinGaloisDef_1040 g) ℂ) :
    Z * matrixDef_106 τ = 0 ↔ Z * (1 - MatrixLinearNs192 τ) = 0 := by
  have e0 : 1 - MatrixLinearNs192 τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, MatrixLinearNs192, fromBlocks_add]
    simp
  have e1 : 1 - MatrixLinearNs192 τ = matrixDef_106 τ * fromCols (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) := by
    rw [e0, matrixDef_106, fromRows_mul_fromCols]
    simp
  have e2 : matrixDef_106 τ = (1 - MatrixLinearNs192 τ) * fromRows (0 : ArtinGaloisNs1088 g) (1 : ArtinGaloisNs1088 g) := by
    rw [e0, matrixDef_106, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem polynomial_rings_iff_lem_330 (v : PlacedSiteTensor g ℂ) (τ : ArtinGaloisNs1088 g) : WittSubspacePointsNs4 v τ ↔ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => v e.1 e.2) (MatrixLinearNs192 τ) := by
  have h : ∀ Y : AbelianHeightsNs14 g ℂ, matrixDef_792 τ * Y * matrixDef_106 τ = 0 ↔ MatrixLinearNs192 τ * Y * (1 - MatrixLinearNs192 τ) = 0 := fun Y => by
    rw [polynomial_rings_iff_of_matrix_lem_2, Matrix.mul_assoc, polynomial_rings_iff_of_matrix_lem, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, polynomial_rings_iff_of_matrix_lem, polynomial_rings_iff_of_matrix_lem, polynomial_rings_iff_of_matrix_lem_2, polynomial_rings_iff_of_matrix_lem_2]
  rfl

theorem abs_mem_lem_240 (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : MatrixLinearNs1568 g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (polynomial_rings_eq_lem_5644 ζ) = matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 w ζ) i) ∧
      ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' {ζ | AbelianHeightsNs112 c (tau_2 w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := PolynomialRingsNs1066.matrix_linear_dvd_of_ideal_prime_lem ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
    (fun n => ex ((∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) : ℂ)) (fun n => by
      generalize (∑ j, (n j + a j) * b j - (∑ j, a j * b j) / 2 : ℚ) = x
      rw [ex, Complex.norm_exp]
      simp) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans (tsum_congr fun n => ?_), h2⟩
  simp only [ex, ← Complex.exp_add]
  congr 1
  simp only [a, b, dotProduct, sub_eq_add_neg]
  push_cast
  ring

theorem polynomial_rings_eq_lem_4368 {c : ℝ} (hc : 0 < c) {τ : ArtinGaloisNs1088 g} (h : CombinatoricsGraphNs10 c τ) : CoreArithmeticNs3170 c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem matrix_iff_lem_180 (d : matrixDef_236 g → ℂ) (τ : ArtinGaloisNs1088 g) :
    WittSubspacePointsNs4 (Matrix.of fun x y => d (x, y)) τ ↔ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 d) (MatrixLinearNs192 τ) := polynomial_rings_iff_lem_330 _ _

theorem polynomial_rings_iff_lem_468 (v : PlacedSiteTensor g ℤ) (τ : ArtinGaloisNs1088 g) :
    WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) τ ↔ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 fun e => ((v e.1 e.2 : ℤ) : ℂ)) (MatrixLinearNs192 τ) :=
  polynomial_rings_iff_lem_330 _ _

theorem polynomial_rings_exists_lem_314 (Q : ArtinGaloisNs1088 g → Prop) (v : PlacedSiteTensor g ℤ) (p : ArtinGaloisNs1088 g)
    (h : ArtinGaloisNs88 (fun d τ => Q τ ∧ CoreArithmeticNs2718 (core_arithmetic_eq_lem_8784 d) (MatrixLinearNs192 τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
      ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ absDef_314 g ∧ Q (τ t)) ∧ WittSubspacePointsNs4 (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  have he : artinGaloisDef_934 (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (matrix_iff_lem_180 (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := core_arithmetic_eq_lem_23628 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem mvpoly_poly_abs_mem_lem_20 (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (MatrixLinearNs1568 g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (polynomial_rings_eq_lem_5644 ζ) = MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 w ζ)) P) ∧
      ∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' {ζ | AbelianHeightsNs112 c (tau_2 w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using abs_mem_lem_240 ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => mvpoly_poly_eq_lem_776 F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem mvpoly_poly_abs_eq_zero_lem_4 (h0 : IsMvpolyPolyAbsExistsPred20) (hch : IsPolynomialRingsExistsPred436) (ha : IsNormSumProdLtPred) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (MatrixLinearNs1568 g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (ArtinGaloisNs1088 g)),
      V = {τ ∈ absDef_314 g | ∀ k, ∑ i, a k i * MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (ArtinGaloisNs1088 g)) (v : ArtinGaloisNs1088 g → PlacedSiteTensor g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ CombinatoricsGraphNs10 c p ∧ WittSubspacePointsNs4 ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → ArtinGaloisNs1088 g) (w : ℂ → PlacedSiteTensor g ℂ),
        ArtinGaloisNs2220 τ ∧ ComplexAnalyticNs154 (artinGaloisDef_934 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ IsMvpolyPolyMatrixExistsPred142 1 (artinGaloisDef_934 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ WittSubspacePointsNs4 (w t) (τ t) := by
  obtain ⟨C, hC⟩ := abs_prop_of_matrix_lem h0 hch β (fun i τ => MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => mvpoly_poly_abs_mem_lem_20 ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ absDef_314 g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨polynomial_rings_eq_lem_4368 hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (polynomial_rings_iff_lem_468 (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := polynomial_rings_exists_lem_314
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (core_arithmetic_eq_lem_23628 t ht).1, (core_arithmetic_eq_lem_23628 t ht).2⟩⟩

theorem polynomial_rings_eq_lem_4150 (h0 : IsMvpolyPolyAbsExistsPred20) (hch : IsPolynomialRingsExistsPred436) (ha : IsNormSumProdLtPred) : MatrixLinearNs2372.MvpolyPolyIdealStruct166 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, h_step_hyp_14498, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := mvpoly_poly_iff_lem_98 {Q : MvPolynomial (MatrixLinearNs1568 g M) ℂ |
    (fun τ => MvPolynomial.eval (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := mvpoly_poly_abs_eq_zero_lem_4 h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := h_step_hyp_14498 hf
  exact h Q hf

end MatrixLinearNs2372.Count2
