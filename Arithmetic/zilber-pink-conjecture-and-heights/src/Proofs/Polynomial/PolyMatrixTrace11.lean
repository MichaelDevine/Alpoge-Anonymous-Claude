import Proofs.Polynomial.PolyMatrixTrace19
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe2
import Proofs.Matrix.MatrixDetTraceLe9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_9078 aux_sym_9078.AuxNs6879
open scoped Kronecker
variable {g : ℕ}
section
variable {R : Type} [CommRing R] {x y : AuxNs196 g R}
def aux_sym_92 (x : AuxNs196 g R) : AuxNs196 g R := -J (Fin g) R * xᵀ * J (Fin g) R
theorem aux_lem_23440 (x : AuxNs196 g R) : xᵀ * J (Fin g) R = J (Fin g) R * aux_sym_92 x := by
  rw [aux_sym_92, ← mul_assoc, ← mul_assoc, mul_neg, J_squared, neg_neg, one_mul]
theorem aux_sym_7060 (h : xᵀ * J (Fin g) R = J (Fin g) R * y) : aux_sym_92 x = y := by
  rw [aux_sym_92, mul_assoc, h, ← mul_assoc, neg_mul, J_squared, neg_neg, one_mul]
theorem aux_lem_10103 (x y : AuxNs196 g R) : aux_sym_92 (x * y) = aux_sym_92 y * aux_sym_92 x :=
  aux_sym_7060 (by rw [transpose_mul, mul_assoc, aux_lem_23440, ← mul_assoc, aux_lem_23440, mul_assoc])
theorem aux_lem_22058 : aux_sym_92 (1 : AuxNs196 g R) = 1 := aux_sym_7060 (by simp)
theorem aux_eq_lem_2873 (x : AuxNs196 g R) : aux_sym_92 (-x) = -aux_sym_92 x := by simp [aux_sym_92]
theorem aux_eq_lem_9412 (x : AuxNs196 g R) : aux_sym_92 (aux_sym_92 x) = x := aux_sym_7060 (by
  simpa [J_transpose] using (congrArg transpose (aux_lem_23440 x)).symm)
theorem aux_iff_lem_278 : aux_sym_2941 x ↔ aux_sym_92 x = -x :=
  ⟨fun h => aux_sym_7060 (by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h), fun h => by rw [aux_sym_2941, aux_lem_23440, h, mul_neg, neg_add_cancel]⟩
theorem of_subring_lem_23 {Γ : Subring R} (h : x ∈ Γ.matrix) : aux_sym_92 x ∈ Γ.matrix := by
  have : J (Fin g) R ∈ Γ.matrix := by
    rw [← Matrix.map_J _ (Int.castRingHom R)]; exact fun i j => intCast_mem Γ _
  exact mul_mem (mul_mem (neg_mem this) fun i j => h j i) this
theorem aux_eq_lem_2801 {a a' b b' : AuxNs196 g R} (h : x * a = b * x) (p : aux_sym_92 a = a') (q : aux_sym_92 b = b') : aux_sym_92 x * b' = a' * aux_sym_92 x := by
  rw [← p, ← q, ← aux_lem_10103, ← h, aux_lem_10103]
end
theorem aux_eq_lem_12815 (K : Type) [Field K] [CharZero K] (x : AuxNs196 g ℚ) : aux_sym_4055 K (aux_sym_92 x) = aux_sym_92 (aux_sym_4055 K x) := by
  rw [aux_sym_92, aux_sym_92, map_mul, map_mul, map_neg, ← Matrix.map_J _ (Rat.castHom K)]; rfl
theorem aux_eq_lem_6915 (l1 : AuxNs382) {τ₁ τ₂ : aux_sym_3628 g} (h₁ : τ₁ ∈ aux_sym_5808 g) (h₂ : τ₂ ∈ aux_sym_5808 g) {ψ : AuxNs196 g ℝ} (h : ψ * aux_sym_822 τ₁ = aux_sym_822 τ₂ * ψ) :
    ψᵀ * aux_sym_9137 τ₂ = aux_sym_9137 τ₁ * aux_sym_92 ψ := by
  have := aux_eq_lem_2801 h (aux_iff_lem_278.1 ((l1 g).1 _ h₁).2.1) (aux_iff_lem_278.1 ((l1 g).1 _ h₂).2.1)
  rw [aux_sym_9137, aux_sym_9137, ← mul_neg, ← mul_neg, ← mul_assoc, aux_lem_23440, mul_assoc, this, mul_assoc]
def AuxNs2893 (δ : ℕ) (τ₁ τ₂ : aux_sym_3628 g) : Prop := ∃ 𝔞 : Submodule ℚ (AuxNs196 g ℚ), (∃ φ ∈ 𝔞, IsUnit φ) ∧
  (∀ φ ∈ 𝔞, aux_sym_4055 ℝ φ * aux_sym_822 τ₁ = aux_sym_822 τ₂ * aux_sym_4055 ℝ φ) ∧ ∀ T, aux_sym_10136 T → ∃ φ ∈ 𝔞, aux_sym_10136 ((δ : ℚ) • φ) ∧ ∀ ψ ∈ 𝔞, (aux_sym_92 ψ * φ).trace = (aux_sym_92 ψ * T).trace
theorem AuxNs2893.aux_sym_47 (aux_sym_1247 : AuxNs459) {δ : ℕ} {τ₁ τ₂ : aux_sym_3628 g} (h₁ : τ₁ ∈ aux_sym_5808 g) (h₂ : τ₂ ∈ aux_sym_5808 g) (h : AuxNs2893 δ τ₁ τ₂) (γ₁ γ₂ : aux_sym_5458 g) :
    AuxNs2893 δ (aux_sym_9078.aux_sym_47 γ₁.1 τ₁) (aux_sym_9078.aux_sym_47 γ₂.1 τ₂) := by
  obtain ⟨𝔞, ⟨φ, a, u⟩, b, c⟩ := h
  have k : ∀ γ : aux_sym_5458 g, ∃ x : AuxNs196 g ℚ, aux_sym_10136 x ∧ aux_sym_10136 (aux_sym_92 x) ∧ aux_sym_92 x * x = 1 ∧ ∀ τ ∈ aux_sym_5808 g, aux_sym_4055 ℝ x * aux_sym_822 τ = aux_sym_822 (aux_sym_9078.aux_sym_47 γ.1 τ) * aux_sym_4055 ℝ x :=
    fun γ => ⟨aux_sym_345 γ.1, of_matrix_lem_47 _, of_subring_lem_23 (Γ := (Int.castRingHom ℚ).range) (of_matrix_lem_47 _), by
      rw [aux_sym_92, mul_assoc, mul_assoc, ← mul_assoc _ᵀ, SymplecticGroup.mem_iff'.1 ((aux_sym_1247 g).2.1 γ).1, neg_mul, J_squared, neg_neg],
      fun τ m => by rw [(aux_sym_1247 g).1]; exact (aux_eq_lem_16387 aux_sym_1247 ((aux_sym_1247 g).2.1 γ).1 m).2⟩
  obtain ⟨x, x1, aux_sym_9368, aux_sym_9616, aux_sym_647⟩ := k γ₁
  obtain ⟨y, aux_sym_2778, y2, h_step_28263, aux_sym_9215⟩ := k γ₂
  have aux_sym_3929 := mul_eq_one_comm.1 aux_sym_9616
  refine ⟨𝔞.map (LinearMap.mulLeft ℚ y ∘ₗ LinearMap.mulRight ℚ (aux_sym_92 x)), ⟨_, ⟨φ, a, rfl⟩, (IsUnit.of_mul_eq_one_right _ h_step_28263).mul
    (u.mul (.of_mul_eq_one _ aux_sym_9616))⟩, ?_, fun T z => ?_⟩
  · rintro _ ⟨φ, a, rfl⟩
    refine ((IsUnit.of_mul_eq_one_right _ aux_sym_9616).map (aux_sym_4055 ℝ)).mul_right_cancel ?_
    change aux_sym_4055 ℝ (y * (φ * aux_sym_92 x)) * _ * _ = _ * aux_sym_4055 ℝ (y * (φ * aux_sym_92 x)) * _
    rw [mul_assoc, ← aux_sym_647 _ h₁, ← mul_assoc, mul_assoc (aux_sym_822 _), ← map_mul, mul_assoc y, mul_assoc φ, aux_sym_9616, mul_one, map_mul, mul_assoc,
      b φ a, ← mul_assoc, aux_sym_9215 _ h₂, mul_assoc]
  · obtain ⟨φ, a, d, e⟩ := c _ (y2.mul (z.mul x1))
    refine ⟨_, ⟨φ, a, rfl⟩, by simpa using aux_sym_2778.mul (d.mul aux_sym_9368), ?_⟩
    rintro _ ⟨ψ, m, rfl⟩
    change (aux_sym_92 (y * (ψ * aux_sym_92 x)) * (y * (φ * aux_sym_92 x))).trace = (aux_sym_92 (y * (ψ * aux_sym_92 x)) * T).trace
    simp only [aux_lem_10103, aux_eq_lem_9412, mul_assoc, ← mul_assoc (aux_sym_92 y) y, h_step_28263, one_mul]
    rw [trace_mul_comm x, trace_mul_comm x]
    simp only [mul_assoc, aux_sym_9616, mul_one, e ψ m]
theorem aux_decl_297 (l1 : AuxNs382) (aux_sym_1247 : AuxNs459) (red : aux_sym_9078.auxDef_12687) (s1 : AuxNs238) (aux_sym_7098 : aux_sym_9301) (aux_sym_9858 : aux_sym_448) (aux_sym_4813 : aux_sym_7618) (g : ℕ) : ∃ c : ℕ, ∀ δ, 0 < δ →
    ∀ τ₁ ∈ aux_sym_5808 g, ∃ F : Finset (aux_sym_3628 g), F.card ≤ (δ + 2) ^ c ∧ ∀ τ₂ ∈ aux_sym_5808 g, AuxNs2893 δ τ₁ τ₂ → ∃ γ : aux_sym_5458 g, aux_sym_9078.aux_sym_47 γ.1 τ₂ ∈ F := by
  obtain ⟨c₀, c0, red⟩ := red g
  obtain ⟨c₁, c1, aux_sym_9858⟩ := aux_sym_9858 g c₀ c0
  obtain ⟨c₂, c2, s1⟩ := s1 (aux_sym_6975 g) c₁ c1
  have aux_sym_10146 := lt_min c1 c2
  obtain ⟨C, aux_sym_6198⟩ := aux_sym_6671.R.aux_sym_6198 aux_sym_4813 (aux_sym_6975 g × aux_sym_6975 g) (pow_pos aux_sym_10146 2)
  obtain ⟨A, hA⟩ := exists_nat_ge C
  obtain ⟨c, hc⟩ := aux_decl_11 (((2 * (Polynomial.C A * (Polynomial.X * (Polynomial.X * Polynomial.C (Fintype.card (aux_sym_6975 g × aux_sym_6975 g))) + 1)) + 1) ^
    Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) ^ Fintype.card (aux_sym_6975 g × aux_sym_6975 g))
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_one] at hc
  refine ⟨c, fun δ d0 τ₁ h₁ => ?_⟩
  obtain ⟨γ₁, r₁⟩ := red τ₁ h₁
  suffices H : aux_sym_8690 _ fun τ => AuxNs143 c₀ τ ∧ AuxNs2893 δ (aux_sym_9078.aux_sym_47 γ₁.1 τ₁) τ by
    obtain ⟨F, a, b⟩ := H
    exact ⟨F, a.trans (hc δ), fun τ₂ h₂ i => (red τ₂ h₂).imp fun γ r => b _ ⟨r, i.aux_sym_47 aux_sym_1247 h₁ h₂ _ _⟩⟩
  generalize aux_sym_9078.aux_sym_47 γ₁.1 τ₁ = τ₁ at r₁
  generalize hX : A * (δ * (δ * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + 1) = X
  have : ∀ τ, AuxNs143 c₀ τ ∧ AuxNs2893 δ τ₁ τ → ∃ M : Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) ℤ, (∀ p q, M p q ∈ Finset.Icc (-X : ℤ) X) ∧
      (∀ T w, matrixDef_73 M *ᵥ w = aux_sym_4028 T → T * aux_sym_822 τ₁ = aux_sym_822 τ * T) ∧ ∃ φ w, IsUnit φ ∧ matrixDef_73 M *ᵥ w = aux_sym_4028 φ := by
    rintro τ ⟨r, 𝔞, ⟨φ₀, a, u⟩, b, e⟩
    choose φ e1 e2 aux_sym_7858 using fun q : aux_sym_6975 g × aux_sym_6975 g => e (aux_sym_7081 (single q.1 q.2 1)) (of_matrix_lem_47 _)
    choose Z aux_sym_5944 using fun q => (e2 q).ex
    obtain ⟨P, hP⟩ : ∃ P : Matrix (aux_sym_6975 g × aux_sym_6975 g) (aux_sym_6975 g × aux_sym_6975 g) ℝ, P = Matrix.of fun p q => aux_sym_4028 (aux_sym_4055 ℝ (φ q)) p := ⟨_, rfl⟩
    have m1 : matrixDef_73 (Matrix.of fun p q : aux_sym_6975 g × aux_sym_6975 g => Z q p.1 p.2) = (δ : ℝ) • P := by
      ext p q
      simpa [matrixDef_73, aux_sym_7081, hP, aux_sym_4028] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun (aux_sym_5944 q) p.1) p.2)
    have p1 := ((l1 g).1 _ r₁.1).2.2.1
    have w := ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ aux_sym_10146 ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ c1 (aux_sym_9858 τ r).1).1 _ aux_sym_10146 (min_le_left _ _))).2 _ _
      ((aux_sym_7098 _ (aux_sym_6975 g) _ _ _ c2 (s1 _ _ (aux_sym_9858 τ₁ r₁).1).2).1 _ aux_sym_10146 (min_le_right _ _))).1
    have aux_sym_1208 := ((l1 g).1 _ r.1).2.2.1.kronecker p1.inv
    have k : ∀ ψ ∈ 𝔞, aux_sym_4028 (aux_sym_4055 ℝ ψ) ᵥ* (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹ * P) = aux_sym_4028 (aux_sym_4055 ℝ ψ) ᵥ* (aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹) := fun ψ m => funext fun q => by
      have := trace_eq_of_matrix_lem_26 p1 (aux_eq_lem_6915 l1 r₁.1 r.1 (b ψ m))
      rw [hP]
      refine (this (aux_sym_4055 ℝ (φ q))).trans ?_
      rw [← aux_eq_lem_12815, ← map_mul, trace_eq_of_matrix_lem, aux_sym_7858 q ψ m, ← trace_eq_of_matrix_lem, map_mul, aux_eq_lem_12815, ← this,
        show aux_sym_4028 (aux_sym_4055 ℝ (aux_sym_7081 (single q.1 q.2 1))) = Pi.single q 1 by
          ext p
          by_cases o : q = p
          · subst o; simp [aux_sym_4028, aux_sym_7081]
          · have n : ¬(q.1 = p.1 ∧ q.2 = p.2) := fun k => o (Prod.ext k.1 k.2)
            simp [aux_sym_4028, aux_sym_7081, single_apply, n, Pi.single_eq_of_ne' o], mulVec_single_one]
      rfl
    generalize aux_sym_9137 τ ⊗ₖ (aux_sym_9137 τ₁)⁻¹ = G at w aux_sym_1208 k
    have s : Gᵀ = G := aux_sym_1208.1
    have aux_sym_5336 : Pᵀ * (G * P) = Pᵀ * G := Matrix.ext fun p q => by
      have := congrFun (k _ (e1 p)) q
      rw [hP] at this ⊢; exact this
    have aux_sym_5555 : Pᵀ * G = G * P := by
      have := congrArg transpose aux_sym_5336
      rwa [transpose_mul, transpose_mul, transpose_transpose, s, mul_assoc, aux_sym_5336, transpose_mul, s, transpose_transpose] at this
    obtain ⟨j, aux_sym_7167, aux_sym_4350⟩ := aux_sym_6671.R.trace_card_le_of_matrix_lem (aux_sym_1208.isUnit.mul_left_cancel (by rw [← mul_assoc, ← aux_sym_5555, mul_assoc, aux_sym_5336]) : P * P = P)
    have aux_sym_3657 : P * P = P := aux_sym_1208.isUnit.mul_left_cancel (by rw [← mul_assoc, ← aux_sym_5555, mul_assoc, aux_sym_5336])
    have d1 : (δ : ℝ) ≠ 0 := by positivity
    refine ⟨Matrix.of fun p q => Z q p.1 p.2, fun p q => Finset.mem_Icc.2 (abs_le.1 ?_), fun T v h => ?_, _,
      (δ : ℝ)⁻¹ • aux_sym_4028 (aux_sym_4055 ℝ φ₀), u.map (aux_sym_4055 ℝ), ?_⟩
    · have := aux_sym_6198 G _ 1 1 _ (δ * (δ * Fintype.card (aux_sym_6975 g × aux_sym_6975 g)) + 1) (one_mul 1) (by simpa [matrixDef_73] using w) aux_sym_1208.det_pos.ne'
        (by rw [m1, transpose_smul, smul_mul_assoc, aux_sym_5555, mul_smul_comm]) (by positivity) (by
          rw [m1, smul_mul_assoc, mul_smul_comm, aux_sym_3657, trace_smul, trace_smul, aux_sym_4350, smul_eq_mul, smul_eq_mul]
          refine le_trans ?_ (le_add_of_nonneg_right zero_le_one); gcongr) p q
      rw [one_mul, mul_one] at this
      rw [← hX]
      exact_mod_cast this.trans (mul_le_mul_of_nonneg_right hA (by positivity))
    · have : T = ∑ q, (δ * v q) • aux_sym_4055 ℝ (φ q) := Matrix.ext fun a b => (congrFun h (a, b)).symm.trans (by
        simp only [m1, hP, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, aux_sym_4028, smul_eq_mul, mul_right_comm])
      simp only [this, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, b _ (e1 _)]
    · rw [m1, smul_mulVec, mulVec_smul, smul_inv_smul₀ d1]
      have := k φ₀ a
      rw [← aux_sym_5555, ← vecMul_vecMul, vecMul_transpose] at this
      exact vecMul_injective_of_isUnit aux_sym_1208.isUnit this
  choose! f f1 f2 aux_sym_2616 using this
  refine aux_lem_21111 (card_lem_97 fun _ => card_lem_97 fun _ => ⟨Finset.Icc (-X : ℤ) X, by rw [Int.card_Icc]; omega, fun _ => id⟩) f f1
    fun τ τ' a b e => (l1 g).2.1 a.1.1 b.1.1 ?_
  obtain ⟨φ, w, u, k⟩ := aux_sym_2616 τ a
  exact u.mul_right_cancel ((f2 τ a φ w k).symm.trans (f2 τ' b φ w (e ▸ k)))

end aux_sym_6671.aux_sym_4958
