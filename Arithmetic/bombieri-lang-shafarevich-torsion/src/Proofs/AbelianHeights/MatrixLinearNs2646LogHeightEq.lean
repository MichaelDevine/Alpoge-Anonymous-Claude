import Proofs.WittSubspace.MatrixLinearNs2646PolynomialRingsNs1832

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm
open AbcStatement (ht)
open Fintype (card)
open scoped Pointwise

private theorem log_height_eq_zero_lem_2 {E : Type} [Field E] [NumberField E] (x y : E) : ht (x * y) ≤ ht x + ht y := by
  simp only [AbcStatement.ht, ← add_div]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le x y) (Nat.cast_nonneg _)

private theorem log_height_eq_zero_lem {E : Type} [Field E] [NumberField E] : ht (1 : E) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_one]

private theorem log_height_eq_zero_lem_42 {E : Type} [Field E] [NumberField E] : ht (0 : E) = 0 := by
  simp [AbcStatement.ht, Height.logHeight₁_zero]

private theorem log_height_le_lem_50 {E : Type} [Field E] [NumberField E] (x : E) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem finrank_le_lem_262 (F : Type) [Field F] [NumberField F] : 0 ≤ finrankLogDef_14 F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
  have hD' : (1 : ℝ) ≤ |(discr F : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hD
  have h1 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have h2 : 0 ≤ discrFinrankLogDef_4 F := div_nonneg (Real.log_nonneg hD') (by positivity)
  unfold finrankLogDef_14
  positivity

private theorem finrank_le_lem_36 (hC : LinearRecurrenceNs100) {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (x : E) : ht (Algebra.trace F E x) ≤ finrank F E * (ht x + 1) := by
  let bs := Module.finBasis F E
  have : Nonempty (Fin (finrank F E)) := Fin.pos_iff_nonempty.1 Module.finrank_pos
  have matrix_linear_mem_lem_1702 : Algebra.trace F E x = -(LinearMap.charpoly (Algebra.lmul F E x)).coeff (finrank F E - 1) := by
    rw [Algebra.trace_eq_matrix_trace bs, Matrix.trace_eq_neg_charpoly_coeff, Algebra.leftMulMatrix_apply,
      LinearMap.charpoly_toMatrix, Fintype.card_fin]
  rw [matrix_linear_mem_lem_1702, AbcStatement.ht, Height.logHeight₁_neg, ← AbcStatement.ht]
  exact hC F E x _

private theorem abelian_heights_mem_lem_8 {E : Type} [Monoid E] [DecidableEq E] (S : Finset E) (P : ℕ → E → Prop)
    (h0 : P 0 1) (hs : ∀ m a x, P m a → x ∈ S → P (m + 1) (a * x)) : ∀ m, ∀ ω ∈ S ^ m, P m ω := by
  intro m
  induction m with
  | zero => intro ω hω; rw [pow_zero, Finset.mem_one] at hω; exact hω ▸ h0
  | succ m ih =>
    intro ω hω
    rw [pow_succ] at hω
    obtain ⟨a, ha, x, hx, rfl⟩ := Finset.mem_mul.1 hω
    exact hs m a x (ih a ha) hx

private theorem norm_le_lem_300 {E : Type} [Field E] [NumberField E] [DecidableEq E] (S : Finset E) (M H : ℝ)
    (hM : 0 ≤ M) (hS : ∀ x ∈ S, IsIntegral ℤ x ∧ (∀ τ : E →+* ℂ, ‖τ x‖ ≤ M) ∧ ht x ≤ H) (m : ℕ) :
    ∀ ω ∈ S ^ m, IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ M ^ m) ∧ ht ω ≤ m * H := by
  refine abelian_heights_mem_lem_8 S (fun m ω => IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ M ^ m) ∧ ht ω ≤ m * H) ?_ ?_ m
  · exact ⟨isIntegral_one, fun τ => by simp, by simp [log_height_eq_zero_lem]⟩
  · rintro m a x ⟨ha, core_arithmetic_prop_lem_2528, h_lt_hyp_1910⟩ hx
    obtain ⟨hx1, hx2, hx3⟩ := hS x hx
    refine ⟨ha.mul hx1, fun τ => ?_, ?_⟩
    · rw [map_mul, norm_mul, pow_succ]
      exact mul_le_mul (core_arithmetic_prop_lem_2528 τ) (hx2 τ) (norm_nonneg _) (pow_nonneg hM _)
    · have := log_height_eq_zero_lem_2 a x
      push_cast
      linarith

private theorem abelian_heights_le_lem_556 (N : ℕ) {h e : ℝ} (h1 : 1 ≤ h) (he : 0 ≤ e) :
    (N : ℝ) * ((N + 1) * (wittSubspaceDef_586 N h e + h) + 1) ≤ (N + 2) ^ 6 * (h + e) := by
  set n : ℝ := (N : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hA : n * (n + 1) * (n ^ 3 + 1) + (n * (n + 1) * n ^ 3 + n) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - (n * (n + 1) * (n ^ 3 + 1) + (n * (n + 1) * n ^ 3 + n)) =
        n ^ 6 + 10 * n ^ 5 + 58 * n ^ 4 + 160 * n ^ 3 + 239 * n ^ 2 + 190 * n + 64 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 10 * n ^ 5 + 58 * n ^ 4 + 160 * n ^ 3 + 239 * n ^ 2 + 190 * n + 64 by positivity]
  have hE : 2 * n * (n + 1) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - 2 * n * (n + 1) =
        n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 238 * n ^ 2 + 190 * n + 64 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 238 * n ^ 2 + 190 * n + 64 by positivity]
  have hC : 0 ≤ n * (n + 1) * n ^ 3 + n := by positivity
  have h0 : 0 ≤ h := by linarith
  simp only [wittSubspaceDef_586]
  nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hE he, mul_le_mul_of_nonneg_left h1 hC]

private theorem exp_le_lem_284 {N d : ℕ} (hd : d ≤ N) {h e : ℝ} (h1 : 1 ≤ h) (he : 0 ≤ e) :
    (d : ℝ) * ((2 * Real.exp (wittSubspaceDef_586 N h e)) ^ N * (2 * (2 * N * Real.exp (wittSubspaceDef_586 N h e)))) ≤
      Real.exp ((N + 2) ^ 6 * (h + e)) := by
  set B := wittSubspaceDef_586 N h e with hB
  set n : ℝ := (N : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hdn : (d : ℝ) ≤ n := Nat.cast_le.2 hd
  have e1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have en : n ≤ Real.exp n := by linarith [Real.add_one_le_exp n]
  have deriv_coeff_nat_deg_le_lem_6 : (2 * Real.exp B) ^ N ≤ Real.exp (n * (1 + B)) := by
    rw [Real.exp_nat_mul, Real.exp_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right e1 (Real.exp_pos B).le) N
  have h4 : 2 * (2 * n * Real.exp B) ≤ Real.exp (1 + 1 + n + B) := by
    rw [Real.exp_add, Real.exp_add, Real.exp_add]
    have hb := (Real.exp_pos B).le
    have := mul_le_mul e1 e1 (by norm_num) (by positivity)
    have := mul_le_mul this en hn (by positivity)
    nlinarith
  have core_arithmetic_exists_lem_630 : (d : ℝ) * ((2 * Real.exp B) ^ N * (2 * (2 * n * Real.exp B))) ≤
      Real.exp n * (Real.exp (n * (1 + B)) * Real.exp (1 + 1 + n + B)) :=
    mul_le_mul (hdn.trans en) (mul_le_mul deriv_coeff_nat_deg_le_lem_6 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
  refine core_arithmetic_exists_lem_630.trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hA : (n + 1) * n ^ 3 + ((n + 1) * n ^ 3 + 3 * n + 2) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - ((n + 1) * n ^ 3 + ((n + 1) * n ^ 3 + 3 * n + 2)) =
        n ^ 6 + 12 * n ^ 5 + 58 * n ^ 4 + 158 * n ^ 3 + 240 * n ^ 2 + 189 * n + 62 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 58 * n ^ 4 + 158 * n ^ 3 + 240 * n ^ 2 + 189 * n + 62 by positivity]
  have hE : 2 * (n + 1) ≤ (n + 2) ^ 6 := by
    have : (n + 2) ^ 6 - 2 * (n + 1) =
        n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 240 * n ^ 2 + 190 * n + 62 := by ring
    nlinarith [this, show 0 ≤ n ^ 6 + 12 * n ^ 5 + 60 * n ^ 4 + 160 * n ^ 3 + 240 * n ^ 2 + 190 * n + 62 by positivity]
  have hC : 0 ≤ (n + 1) * n ^ 3 + 3 * n + 2 := by positivity
  have h0 : 0 ≤ h := by linarith
  simp only [hB, wittSubspaceDef_586]
  nlinarith [mul_le_mul_of_nonneg_left hA h0, mul_le_mul_of_nonneg_left hE he, mul_le_mul_of_nonneg_left h1 hC]

theorem witt_subspace_eq_lem_962 : IsWittSubspaceEqPred830 := by
  intro h_eq_hyp_1110 h_step_hyp_18118 h_step_hyp_34918 h_step_hyp_56042 h_step_hyp_29500 F γ σ E _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c h y z q t₀ h_step_hyp_47282 hW IsPolyCoeffNatDegLePred6 hcard hN h1 hy hz hq
  classical
  have : FiniteDimensional F E := Module.Finite.of_restrictScalars_finite ℚ F E
  obtain ⟨D, hD0, h_step_hyp_13790, h_step_hyp_25838, h_step_hyp_13630⟩ := h_eq_hyp_1110 F E N h y IsPolyCoeffNatDegLePred6 hcard h1 hy
  have he := finrank_le_lem_262 F
  set B := wittSubspaceDef_586 N h (finrankLogDef_14 F) with hB
  have hB0 : 0 ≤ B := by
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have : 0 ≤ (N : ℝ) * h + N := by nlinarith
    simp only [hB, wittSubspaceDef_586]
    positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD0
  set d : E := algebraMap F E (D : F) with hd
  set Ω₀ : Finset E := insert 1 (y.image (d * ·)) ^ N with h_step_hyp_43744
  set Ω : Finset E := Ω₀.image (· * d) with h_step_hyp_61992
  have hM : (0 : ℝ) ≤ 2 * Real.exp B := by positivity
  have key : ∀ ω ∈ insert 0 Ω₀, IsIntegral ℤ ω ∧ (∀ τ : E →+* ℂ, ‖τ ω‖ ≤ (2 * Real.exp B) ^ N) ∧
      ht ω ≤ N * (B + h) := by
    intro ω hω
    rcases Finset.mem_insert.1 hω with rfl | hω
    · refine ⟨isIntegral_zero, fun τ => ?_, ?_⟩
      · rw [map_zero, norm_zero]; positivity
      · rw [log_height_eq_zero_lem_42]; exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
    · refine norm_le_lem_300 _ _ _ hM (fun x hx => ?_) N ω hω
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨isIntegral_one, fun τ => ?_, ?_⟩
        · rw [map_one, norm_one]; linarith [Real.add_one_le_exp B]
        · rw [log_height_eq_zero_lem]; linarith
      · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨hi, hτ⟩ := h_step_hyp_13630 u hu
        exact ⟨hi, hτ, (log_height_eq_zero_lem_2 _ _).trans (by linarith [hy u hu])⟩
  have h_sum_le_hyp_20 : d ∈ Algebra.adjoin F (y : Set E) := Subalgebra.algebraMap_mem _ _
  have h_mem_hyp_4028 : ∀ ω ∈ Ω, ω ∈ Algebra.adjoin F (y : Set E) := by
    intro ω' h_step_hyp_25444
    obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 h_step_hyp_25444
    refine Subalgebra.mul_mem _ ?_ h_sum_le_hyp_20
    refine abelian_heights_mem_lem_8 _ (fun _ ω => ω ∈ Algebra.adjoin F (y : Set E)) (Subalgebra.one_mem _) ?_ N ω hω
    intro m a x ha hx
    refine Subalgebra.mul_mem _ ha ?_
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact Subalgebra.one_mem _
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hx
      exact Subalgebra.mul_mem _ h_sum_le_hyp_20 (Algebra.subset_adjoin hu)
  have hle : Algebra.adjoin F (y : Set E) ≤ Algebra.adjoin F ((y.image (d * ·) : Finset E) : Set E) := by
    refine Algebra.adjoin_le fun x hx => ?_
    have hx' : x = algebraMap F E (D : F)⁻¹ * (d * x) := by
      rw [hd, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hD', map_one, one_mul]
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
  have h_submodule_hyp_46 : Subalgebra.toSubmodule (Algebra.adjoin F (y : Set E)) ≤ Submodule.span F (Ω : Set E) := by
    intro x hx
    have hx1 : (D : F)⁻¹ • x ∈ Submodule.span F (Ω₀ : Set E) :=
      h_step_hyp_34918 F E _ N IsPolyCoeffNatDegLePred6 (hle (Subalgebra.smul_mem _ hx _))
    have h_closed_hyp_32 : (Ω : Set E) = LinearMap.mulRight F d '' (Ω₀ : Set E) := by
      ext; simp [h_step_hyp_61992]
    rw [h_closed_hyp_32, Submodule.span_image]
    refine ⟨(D : F)⁻¹ • x, hx1, ?_⟩
    rw [LinearMap.mulRight_apply, Algebra.smul_def, mul_comm, ← mul_assoc, hd, ← map_mul, mul_inv_cancel₀ hD',
      map_one, one_mul]
  obtain ⟨IsCoreArithmeticExistsPred526, prop_fld_1984, h_mem_hyp_2074⟩ := h_step_hyp_56042 F γ σ E s r 𝒮 c y z t₀ h_step_hyp_47282 Ω hz h_mem_hyp_4028 h_submodule_hyp_46 hW.2.2.1
  have hrep : ∀ b, ∃ ω ∈ insert 0 Ω₀, ∃ b', ∀ k,
      ((IsCoreArithmeticExistsPred526 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k)) = Algebra.trace F E (ω * (d * z b' k)) := by
    intro b
    cases hb : IsCoreArithmeticExistsPred526 b with
    | none => exact ⟨0, Finset.mem_insert_self _ _, b, fun k => by simp⟩
    | some p =>
      obtain ⟨ω, hω, h_step_hyp_28110⟩ := Finset.mem_image.1 (prop_fld_1984 b p hb)
      exact ⟨ω, Finset.mem_insert_of_mem hω, p.2, fun k => by simp [← h_step_hyp_28110, mul_assoc]⟩
  choose ω hω b' hb' using hrep
  refine ⟨fun b k => (IsCoreArithmeticExistsPred526 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k), fun b k => ?_, h_mem_hyp_2074,
    fun t ϑ hreg b => ?_⟩
  · beta_reduce
    rw [hb' b k]
    obtain ⟨-, -, h_log_height_hyp_26⟩ := key (ω b) (hω b)
    have hx : ht (ω b * (d * z (b' b) k)) ≤ (N + 1) * (B + h) := by
      have := log_height_eq_zero_lem_2 (ω b) (d * z (b' b) k)
      have := log_height_eq_zero_lem_2 d (z (b' b) k)
      have := hy _ (hz (b' b) k)
      linarith
    have hx0 := log_height_le_lem_50 (ω b * (d * z (b' b) k))
    calc ht (Algebra.trace F E (ω b * (d * z (b' b) k)))
        ≤ finrank F E * (ht (ω b * (d * z (b' b) k)) + 1) := finrank_le_lem_36 h_step_hyp_18118 _
      _ ≤ N * ((N + 1) * (B + h) + 1) :=
        mul_le_mul (Nat.cast_le.2 IsPolyCoeffNatDegLePred6) (by linarith) (by linarith) (Nat.cast_nonneg _)
      _ ≤ _ := abelian_heights_le_lem_556 N h1 he
  · obtain ⟨h_step_hyp_12738, h_ne_hyp_346, -⟩ := key (ω b) (hω b)
    have hP := h_step_hyp_29500 F γ σ E s r n N 𝒮 ρ c B ((2 * Real.exp B) ^ N) y z q t₀ h_step_hyp_47282 D (ω b) hW hN hz hq h_step_hyp_13790 h_step_hyp_13630 h_step_hyp_12738 h_ne_hyp_346
      t ϑ hreg (b' b)
    have h_eq_hyp_9734 : (fun k => (IsCoreArithmeticExistsPred526 b).elim 0 fun p => Algebra.trace F E (p.1 * z p.2 k)) =
        fun k => Algebra.trace F E (ω b * (d * z (b' b) k)) := funext (hb' b)
    beta_reduce
    rw [h_eq_hyp_9734]
    refine ⟨hP.1, fun I v hI core_arithmetic_eq_lem_15176 l => ?_⟩
    obtain ⟨hf, hi⟩ := hP.2 I v hI core_arithmetic_eq_lem_15176 l
    exact ⟨hf, fun w hw => (hi w hw).trans (exp_le_lem_284 IsPolyCoeffNatDegLePred6 h1 he)⟩

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
