import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix22
import Proofs.MvPolynomial.MvpolyMatrixSubmodule40
import Proofs.Matrix.MatrixComplexAnalytic

set_option autoImplicit false

noncomputable section
namespace aux_sym_9078.AuxNs20
open Matrix Complex aux_sym_1701

variable {g : ℕ}

theorem iff_of_matrix_complex_lem_7 {n : Type} (τ : aux_sym_3628 g) (Z : Matrix (aux_sym_6975 g) n ℂ) : aux_sym_9036 τ * Z = 0 ↔ aux_sym_604 τ * Z = 0 := by
  have e1 : aux_sym_604 τ = fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) * aux_sym_9036 τ := by
    simp [aux_sym_604, aux_sym_9036, fromRows_mul_fromCols]
  have e2 : aux_sym_9036 τ = fromCols (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) * aux_sym_604 τ := by
    simp [aux_sym_604, aux_sym_9036, fromCols_mul_fromBlocks]
  exact ⟨fun h => by rw [e1, Matrix.mul_assoc, h, Matrix.mul_zero],
    fun h => by rw [e2, Matrix.mul_assoc, h, Matrix.mul_zero]⟩

theorem iff_of_matrix_complex_lem_16 {n : Type} (τ : aux_sym_3628 g) (Z : Matrix n (aux_sym_6975 g) ℂ) :
    Z * aux_sym_1179 τ = 0 ↔ Z * (1 - aux_sym_604 τ) = 0 := by
  have e0 : 1 - aux_sym_604 τ = fromBlocks 0 τ 0 1 := by
    rw [sub_eq_iff_eq_add, ← fromBlocks_one, aux_sym_604, fromBlocks_add]
    simp
  have e1 : 1 - aux_sym_604 τ = aux_sym_1179 τ * fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) := by
    rw [e0, aux_sym_1179, fromRows_mul_fromCols]
    simp
  have e2 : aux_sym_1179 τ = (1 - aux_sym_604 τ) * fromRows (0 : aux_sym_3628 g) (1 : aux_sym_3628 g) := by
    rw [e0, aux_sym_1179, fromBlocks_mul_fromRows]
    simp
  exact ⟨fun h => by rw [e1, ← Matrix.mul_assoc, h, Matrix.zero_mul],
    fun h => by rw [e2, ← Matrix.mul_assoc, h, Matrix.zero_mul]⟩

theorem aux_sym_6701 (v : aux_decl_822 g ℂ) (τ : aux_sym_3628 g) : AuxNs5301 v τ ↔ aux_sym_7328 (aux_decl_635 fun e => v e.1 e.2) (aux_sym_604 τ) := by
  have h : ∀ Y : AuxNs196 g ℂ, aux_sym_9036 τ * Y * aux_sym_1179 τ = 0 ↔ aux_sym_604 τ * Y * (1 - aux_sym_604 τ) = 0 := fun Y => by
    rw [iff_of_matrix_complex_lem_16, Matrix.mul_assoc, iff_of_matrix_complex_lem_7, Matrix.mul_assoc]
  refine forall_congr' fun Y => ?_
  rw [h, h, iff_of_matrix_complex_lem_7, iff_of_matrix_complex_lem_7, iff_of_matrix_complex_lem_16, iff_of_matrix_complex_lem_16]
  rfl

theorem complex_analytic_eq_lem_13 (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (i : aux_sym_6119 g M) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (aux_sym_8398 ζ) = aux_sym_9136 M (aux_sym_358 w ζ) i) ∧
      ∀ q ∈ closure (aux_sym_8398 '' {ζ | AuxNs1402 c (aux_sym_358 w ζ)}), AnalyticAt ℂ F q := by
  let a : Fin g → ℚ := fun j => -(((i (.inr j) : ℕ) : ℚ) / M)
  let b : Fin g → ℚ := fun j => ((i (.inl j) : ℕ) : ℚ) / M
  obtain ⟨F, h1, h2⟩ := aux_sym_4881.aux_sym_3533 ha M hM w hw (fun j => ((i (.inr j) : ℕ) : ℤ))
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

theorem aux_lem_19732 {c : ℝ} (hc : 0 < c) {τ : aux_sym_3628 g} (h : AuxNs143 c τ) : aux_sym_8606 c c⁻¹ (c * c) τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1.1, fun a b => (h5 a b).trans (by norm_num), fun m => le_trans ?_ (h4 m),
    fun a => (τ a a).im, fun a => hc.trans_le (h2 a), fun a b => ?_, fun m => (h4 m).trans_eq ?_⟩
  · rw [mul_assoc, Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
      mul_le_mul_of_nonneg_right (h2 a) (sq_nonneg _)) hc.le
  · rw [le_inv_mul_iff₀ hc]
    exact h3 a b
  · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]

theorem aux_lem_32609 (d : aux_sym_2563 g → ℂ) (τ : aux_sym_3628 g) :
    AuxNs5301 (Matrix.of fun x y => d (x, y)) τ ↔ aux_sym_7328 (aux_decl_635 d) (aux_sym_604 τ) := aux_sym_6701 _ _

theorem complex_iff_lem_73 (v : aux_decl_822 g ℤ) (τ : aux_sym_3628 g) :
    AuxNs5301 (v.map (Int.cast : ℤ → ℂ)) τ ↔ aux_sym_7328 (aux_decl_635 fun e => ((v e.1 e.2 : ℤ) : ℂ)) (aux_sym_604 τ) :=
  aux_sym_6701 _ _

theorem complex_dist_eq_lem_3 (Q : aux_sym_3628 g → Prop) (v : aux_decl_822 g ℤ) (p : aux_sym_3628 g)
    (h : AuxNs444 (fun d τ => Q τ ∧ aux_sym_7328 (aux_decl_635 d) (aux_sym_604 τ)) (fun e => v e.1 e.2) p) :
    ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
      AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, (τ t ∈ aux_sym_5808 g ∧ Q (τ t)) ∧ AuxNs5301 (w t) (τ t) := by
  obtain ⟨τ, d, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ := h
  have he : aux_sym_6188 (fun t => Matrix.of fun x y => d t (x, y)) = d := rfl
  refine ⟨τ, fun t => Matrix.of fun x y => d t (x, y),
    ⟨fun q => h1 q.1 q.2, fun t ht => ⟨(h7 t ht).1, (h7 t ht).2.1⟩, h5⟩, ?_, h3, ?_, ?_,
    fun t ht => ⟨⟨⟨(h7 t ht).1, (h7 t ht).2.1⟩, (h7 t ht).2.2.1⟩,
      (aux_lem_32609 (d t) (τ t)).2 (h7 t ht).2.2.2⟩⟩
  · rw [he]
    exact h2
  · ext x y
    exact congrFun h4 (x, y)
  · rw [he]
    intro j
    obtain ⟨H, hH, hz⟩ := aux_sym_10106 (j 0) (j 1)
    refine ⟨H, hH, fun t ht => ?_⟩
    have : (fun i => d t (j i)) = ![d t (j 0), d t (j 1)] := by
      funext i
      fin_cases i <;> rfl
    rw [this]
    exact hz t ht

theorem mvpoly_complex_eq_lem_28 (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) {K : ℕ} (w : Fin K → Fin g → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) {c : ℝ} (hc : 0 < c) (P : MvPolynomial (aux_sym_6119 g M) ℂ) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (aux_sym_8398 ζ) = MvPolynomial.eval (aux_sym_9136 M (aux_sym_358 w ζ)) P) ∧
      ∀ q ∈ closure (aux_sym_8398 '' {ζ | AuxNs1402 c (aux_sym_358 w ζ)}), AnalyticAt ℂ F q := by
  choose F h1 h2 using complex_analytic_eq_lem_13 ha M hM w hw hc
  refine ⟨fun x => MvPolynomial.eval (fun j => F j x) P, fun ζ => ?_,
    fun q hq => aux_sym_3368 F q (fun j => h2 j q hq) _⟩
  exact congrArg (fun x => MvPolynomial.eval x P) (funext fun j => h1 j ζ)

theorem mvpoly_complex_eq_zero_lem_4 (h0 : mvpolyComplexAnalyticDef_3) (hch : auxDef_11963) (ha : complexNormDef_34) (M : ℕ) (hM : 0 < M) {α : Type} [Fintype α]
    (β : Type) [Fintype β] (P : α → MvPolynomial (aux_sym_6119 g M) ℂ) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (a : β → α → ℂ) (V : Set (aux_sym_3628 g)),
      V = {τ ∈ aux_sym_5808 g | ∀ k, ∑ i, a k i * MvPolynomial.eval (aux_sym_9136 M τ) (P i) = 0} →
      ∀ (T : ℝ) (S : Finset (aux_sym_3628 g)) (v : aux_sym_3628 g → aux_decl_822 g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ V ∧ AuxNs143 c p ∧ AuxNs5301 ((v p).map (Int.cast : ℤ → ℂ)) p ∧
        ∀ a b, |(v p a b : ℝ)| ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → aux_sym_3628 g) (w : ℂ → aux_decl_822 g ℂ),
        AuxNs4853 τ ∧ aux_sym_8435 (aux_sym_6188 w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ mvpolyComplexDistDef_12 1 (aux_sym_6188 w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ V ∧ AuxNs5301 (w t) (τ t) := by
  obtain ⟨C, hC⟩ := of_matrix_complex_lem_128 h0 hch β (fun i τ => MvPolynomial.eval (aux_sym_9136 M τ) (P i)) hε (2 * M)
    (by omega) c⁻¹ hc (mul_pos hc hc)
    (fun K w hw i => mvpoly_complex_eq_lem_28 ha M hM w hw (mul_pos hc hc) (P i))
  refine ⟨C, fun a V hV T S v hT hS hcard => ?_⟩
  have hV' : ∀ τ, τ ∈ V ↔ τ ∈ aux_sym_5808 g ∧ ∀ k, ∑ i, a k i * MvPolynomial.eval (aux_sym_9136 M τ) (P i) = 0 :=
    fun τ => by rw [hV]; rfl
  obtain ⟨p, hp, p', hp', hD⟩ := hC a T S (fun p e => v p e.1 e.2) hT
    (fun p hp => ⟨aux_lem_19732 hc (hS p hp).2.1, ((hV' p).1 (hS p hp).1).2,
      (complex_iff_lem_73 (v p) p).1 (hS p hp).2.2.1, fun e => (hS p hp).2.2.2 e.1 e.2⟩) hcard
  obtain ⟨τ, w, h1, h2, h3, h4, h5, aux_sym_10106⟩ := complex_dist_eq_lem_3
    (fun τ => ∀ k, ∑ i, a k i * MvPolynomial.eval (aux_sym_9136 M τ) (P i) = 0) (v p') p hD
  exact ⟨p, hp, p', hp', τ, w, h1, h2, h3, h4, h5, fun t ht => ⟨(hV' _).2 (aux_sym_10106 t ht).1, (aux_sym_10106 t ht).2⟩⟩

theorem aux_decl_763 (h0 : mvpolyComplexAnalyticDef_3) (hch : auxDef_11963) (ha : complexNormDef_34) : aux_sym_9078.auxDef_12337 := by
  intro g
  refine ⟨1, one_pos, fun M hM _ V c ε ⟨𝒯, h_step_12787, hV⟩ hc hε => ?_⟩
  obtain ⟨n, P, hP⟩ := mvpoly_complex_iff_lem_9 {Q : MvPolynomial (aux_sym_6119 g M) ℂ |
    (fun τ => MvPolynomial.eval (aux_sym_9136 M τ) Q) ∈ 𝒯}
  obtain ⟨C, hC⟩ := mvpoly_complex_eq_zero_lem_4 h0 hch ha M hM (Fin n) P hc hε
  refine ⟨C, hC (fun k i => if k = i then 1 else 0) V ?_⟩
  rw [hV]
  ext τ
  refine and_congr_right fun _ => ?_
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, hP]
  refine ⟨fun h Q hQ => h _ hQ, fun h f hf => ?_⟩
  obtain ⟨k, Q, -, -, rfl⟩ := h_step_12787 hf
  exact h Q hf

end aux_sym_9078.AuxNs20
