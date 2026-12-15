module
public import Proofs.WittSubspace.AbelianHeightsConvexMeasureNs624

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3174

open Matrix Complex

variable {g : ℕ}

lemma core_arithmetic_eq_lem_18280 {z : ℂ} {N : ℕ} (k : ℤ)
    (h : (N : ℂ) * z = k * (2 * Real.pi * I)) : exp z ^ N = 1 := by
  rw [← Complex.exp_nat_mul, h, Complex.exp_int_mul_two_pi_mul_I]

lemma matrix_linear_eq_of_matrix_lem_536 {R : Type*} [Ring R] {m n o : Type*} [Fintype n]
    (X : Matrix m n ℤ) (Y : Matrix n o ℤ) :
    (X * Y).map (Int.cast : ℤ → R) = X.map Int.cast * Y.map Int.cast :=
  Matrix.map_mul (f := Int.castRingHom R)

lemma core_arithmetic_eq_of_matrix_lem_478 {m : Type*} (X : Matrix m (Fin g) ℤ) (a : Fin g → ℤ) (M : ℕ) :
    X.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (a j : ℝ) / M) = fun i => ((X *ᵥ a) i : ℝ) / M := by
  funext i
  simp only [mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma core_arithmetic_eq_lem_17740 (a b : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M) = ((a ⬝ᵥ b : ℤ) : ℝ) / (M : ℝ) ^ 2 := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma core_arithmetic_eq_lem_15338 (a k : Fin g → ℤ) (M : ℕ) :
    ((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ)) = ((a ⬝ᵥ k : ℤ) : ℝ) / M := by
  simp only [dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma core_arithmetic_eq_lem_14392 (M : ℕ) (a k : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (k j : ℝ) : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine core_arithmetic_eq_lem_18280 (8 * M * (a ⬝ᵥ k)) ?_
  rw [core_arithmetic_eq_lem_15338]
  push_cast
  field_simp

def coreArithmeticDef_1358 (M : ℕ) (hM : 0 < M) (p : Fin g → ℤ) : Fin g → Fin M :=
  fun j => ⟨(p j % M).toNat, by
    have h1 := Int.emod_nonneg (p j) (by exact_mod_cast hM.ne' : (M : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos (p j) (by exact_mod_cast hM : (0 : ℤ) < M)
    generalize p j % (M : ℤ) = r at h1 h2
    omega⟩

lemma core_arithmetic_eq_lem_10936 {M : ℕ} (hM : 0 < M) (p : Fin g → ℤ) (j : Fin g) :
    ((coreArithmeticDef_1358 M hM p j : ℕ) : ℤ) = p j % M :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hM.ne'))

lemma core_arithmetic_eq_lem_11160 {M : ℕ} {x y : Fin M} (h : (M : ℤ) ∣ ((x : ℕ) : ℤ) - ((y : ℕ) : ℤ)) :
    x = y := by
  have h' : ((y : ℕ) : ℤ) % M = ((x : ℕ) : ℤ) % M := Int.modEq_iff_dvd.mpr h
  rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast y.2),
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast x.2)] at h'
  exact Fin.ext (by exact_mod_cast h'.symm)

lemma core_arithmetic_eq_of_matrix_lem_516 (hsym : IsMatrixEqPred50) {M : ℕ} (hM : 0 < M)
    (τ : Matrix (Fin g) (Fin g) ℂ) (p q : Fin g → ℤ) :
    matrixSumMatrixDef_32 τ (fun j => (p j : ℝ) / M) (fun j => (q j : ℝ) / M) =
      exp (2 * Real.pi * I * (((fun j => ((p j % M : ℤ) : ℝ) / M) ⬝ᵥ
          fun j => ((q j / M : ℤ) : ℝ) : ℝ) : ℂ)) *
        matrixDef_668 M τ (coreArithmeticDef_1358 M hM p, coreArithmeticDef_1358 M hM q) := by
  obtain ⟨h1, -, h3⟩ := hsym g
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have split : ∀ x : Fin g → ℤ, (fun j => (x j : ℝ) / M) =
      (fun j => ((x j % M : ℤ) : ℝ) / M) + fun j => ((x j / M : ℤ) : ℝ) := by
    intro x
    funext j
    have := congrArg (Int.cast : ℤ → ℝ) (Int.emod_def (x j) M)
    push_cast at this
    simp only [Pi.add_apply]
    field_simp
    linarith
  have e1 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => (q j : ℝ) / M)
    (fun j => p j / M)).1
  have e2 := (h1 τ (fun j => ((p j % M : ℤ) : ℝ) / M) (fun j => ((q j % M : ℤ) : ℝ) / M)
    (fun j => q j / M)).2
  rw [split p, e1, split q, e2, h3]
  have matrix_linear_eq_lem_9940 : ∀ x : Fin g → ℤ, (fun j => ((coreArithmeticDef_1358 M hM x j : ℕ) : ℝ) / M) =
      fun j => ((x j % M : ℤ) : ℝ) / M := by
    intro x
    funext j
    rw [← Int.cast_natCast, core_arithmetic_eq_lem_10936]
  rw [matrix_linear_eq_lem_9940, matrix_linear_eq_lem_9940]

lemma core_arithmetic_dvd_of_matrix_lem_4 (X : Matrix (Fin g) (Fin g) ℤ) {x : Fin g → ℤ} {m : ℤ}
    (h : ∀ j, m ∣ x j) (i : Fin g) : m ∣ (X *ᵥ x) i := by
  simp only [mulVec, dotProduct]
  exact Finset.dvd_sum fun k _ => (h k).mul_left _

lemma core_arithmetic_dvd_of_matrix_lem_8 (X V : Matrix (Fin g) (Fin g) ℤ) (h_le_hyp_10942 : V * X = 1)
    {x y : Fin g → ℤ} {m : ℤ} (h : ∀ j, m ∣ (X *ᵥ x) j - (X *ᵥ y) j) (j : Fin g) :
    m ∣ x j - y j := by
  have e : x - y = V *ᵥ (X *ᵥ x - X *ᵥ y) := by
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, h_le_hyp_10942, one_mulVec, one_mulVec]
  have := congrFun e j
  simp only [Pi.sub_apply] at this
  rw [this]
  exact core_arithmetic_dvd_of_matrix_lem_4 V (fun i => by simpa only [Pi.sub_apply] using h i) j

lemma core_arithmetic_eq_of_matrix_lem_474 (X : Matrix (Fin g) (Fin g) ℤ) (v : Fin g → ℤ) (c : ℤ)
    (j : Fin g) : c * (X *ᵥ v) j = (X *ᵥ fun k => c * v k) j := by
  simp only [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma core_arithmetic_eq_of_matrix_lem_418 (X : Matrix (Fin g) (Fin g) ℤ) {v : Fin g → ℤ} {m : ℤ} (hm : m ≠ 0)
    (h : ∀ k, m ∣ v k) (j : Fin g) : (X *ᵥ v) j / m = (X *ᵥ fun k => v k / m) j := by
  have e : (X *ᵥ v) j = m * (X *ᵥ fun k => v k / m) j := by
    rw [core_arithmetic_eq_of_matrix_lem_474]
    exact congrFun (congrArg (X *ᵥ ·) (funext fun k => (Int.mul_ediv_cancel' (h k)).symm)) j
  rw [e, Int.mul_ediv_cancel_left _ hm]

lemma core_arithmetic_eq_lem_13156 {M : ℕ} (c : CoreArithmeticNs3768 g M) (j : Fin g) :
    (((polynomialRingsDef_768 M c).1 j : ℕ) : ℤ) = 4 * ((c.1 j : ℕ) : ℤ) / M % 2 := by
  simp [polynomialRingsDef_768]

lemma core_arithmetic_eq_lem_6984 {M : ℕ} (c : CoreArithmeticNs3768 g M) (j : Fin g) :
    (((polynomialRingsDef_768 M c).2 j : ℕ) : ℤ) = 4 * ((c.2 j : ℕ) : ℤ) / M % 2 := by
  simp [polynomialRingsDef_768]

lemma core_arithmetic_iff_lem_750 {M : ℕ} (c c' : CoreArithmeticNs3768 g M) :
    polynomialRingsDef_768 M c = polynomialRingsDef_768 M c' ↔
      (∀ j, (2 : ℤ) ∣ 4 * ((c.1 j : ℕ) : ℤ) / M - 4 * ((c'.1 j : ℕ) : ℤ) / M) ∧
        ∀ j, (2 : ℤ) ∣ 4 * ((c.2 j : ℕ) : ℤ) / M - 4 * ((c'.2 j : ℕ) : ℤ) / M := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun j => ?_⟩
    · have e := congrArg (fun e => ((e.1 j : ℕ) : ℤ)) h
      simp only [core_arithmetic_eq_lem_13156] at e
      exact Int.ModEq.dvd e.symm
    · have e := congrArg (fun e => ((e.2 j : ℕ) : ℤ)) h
      simp only [core_arithmetic_eq_lem_6984] at e
      exact Int.ModEq.dvd e.symm
  · rintro ⟨h1, h2⟩
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · have e : (4 * ((c'.1 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.1 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h1 j)
      have := (core_arithmetic_eq_lem_13156 c j).trans (e.symm.trans (core_arithmetic_eq_lem_13156 c' j).symm)
      exact_mod_cast this
    · have e : (4 * ((c'.2 j : ℕ) : ℤ) / M) % 2 = (4 * ((c.2 j : ℕ) : ℤ) / M) % 2 :=
        Int.modEq_iff_dvd.mpr (h2 j)
      have := (core_arithmetic_eq_lem_6984 c j).trans (e.symm.trans (core_arithmetic_eq_lem_6984 c' j).symm)
      exact_mod_cast this

lemma core_arithmetic_dvd_lem_96 {M : ℕ} (hM : 0 < M) {p : ℤ} (h : (M : ℤ) ∣ 4 * p) :
    (M : ℤ) ∣ 4 * (p % M) ∧ 4 * (p % M) / M % 2 = 4 * p / M % 2 := by
  obtain ⟨t, ht⟩ := h
  have prop_fld_1538 : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have e : 4 * (p % M) = M * (t - 4 * (p / M)) := by
    rw [Int.emod_def]
    linear_combination ht
  refine ⟨⟨_, e⟩, ?_⟩
  rw [e, ht, Int.mul_ediv_cancel_left _ prop_fld_1538, Int.mul_ediv_cancel_left _ prop_fld_1538]
  omega

lemma core_arithmetic_prop_of_inj_lem_32 {M : ℕ} (f : CoreArithmeticNs3768 g M → CoreArithmeticNs3768 g M)
    (finj : Function.Injective f) (hq : ∀ c, IsPolynomialRingsDvdPred2 M c → IsPolynomialRingsDvdPred2 M (f c))
    (polynomial_rings_eq_lem_148 : ∀ c c', IsPolynomialRingsDvdPred2 M c → IsPolynomialRingsDvdPred2 M c' → polynomialRingsDef_768 M (f c) = polynomialRingsDef_768 M (f c') →
      polynomialRingsDef_768 M c = polynomialRingsDef_768 M c')
    (T : Finset (CoreArithmeticNs3768 g M)) (hT : IsMvpolyPolyAbsLtPred M T) :
    IsMvpolyPolyAbsLtPred M (T.image f) := by
  obtain ⟨h_step_hyp_6192, h_le_hyp_12414⟩ := hT
  refine ⟨fun d hd => ?_, ?_⟩
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
    exact hq c (h_step_hyp_6192 c hc)
  rw [Finset.coe_image]
  have hinj : Set.InjOn (polynomialRingsDef_768 M) (f '' T) := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ h
    rw [h_le_hyp_12414.injOn hc hc' (polynomial_rings_eq_lem_148 c c' (h_step_hyp_6192 c hc) (h_step_hyp_6192 c' hc') h)]
  have hmaps : Set.MapsTo (polynomialRingsDef_768 M) (f '' T) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} :=
    fun e _ j => ⟨Nat.mod_lt _ two_pos, Nat.mod_lt _ two_pos⟩
  refine ⟨hmaps, hinj, ?_⟩
  have hS := h_le_hyp_12414.image_eq
  have hfin : ({e | ∀ j, e.1 j < 2 ∧ e.2 j < 2} : Set ((Fin g → ℕ) × (Fin g → ℕ))).Finite :=
    hS ▸ (T.finite_toSet.image _)
  have heq := Set.eq_of_subset_of_ncard_le hmaps.image_subset (by
    rw [← hS, h_le_hyp_12414.injOn.ncard_image, hinj.ncard_image, Set.ncard_image_of_injective _ finj])
    hfin
  intro e he
  rw [← heq] at he
  exact he

lemma core_arithmetic_prop_lem_1888 {M : ℕ} (σ : CoreArithmeticNs3768 g M ≃ CoreArithmeticNs3768 g M)
    (hσ : ∀ T : Finset (CoreArithmeticNs3768 g M), IsMvpolyPolyAbsLtPred M T →
      IsMvpolyPolyAbsLtPred M (T.map σ.toEmbedding))
    (T : Finset (CoreArithmeticNs3768 g M)) (hT : IsMvpolyPolyAbsLtPred M T) :
    IsMvpolyPolyAbsLtPred M (T.map σ.symm.toEmbedding) := by
  let F : {T : Finset (CoreArithmeticNs3768 g M) // IsMvpolyPolyAbsLtPred M T} →
      {T : Finset (CoreArithmeticNs3768 g M) // IsMvpolyPolyAbsLtPred M T} :=
    fun T => ⟨T.1.map σ.toEmbedding, hσ T.1 T.2⟩
  have hF : Function.Injective F := fun T T' h =>
    Subtype.ext (Finset.map_injective σ.toEmbedding (congrArg Subtype.val h))
  obtain ⟨T', hT'⟩ := Finite.injective_iff_surjective.mp hF ⟨T, hT⟩
  have e : T.map σ.symm.toEmbedding = T'.1 := by
    have core_arithmetic_eq_lem_15176 : T'.1.map σ.toEmbedding = T := congrArg Subtype.val hT'
    rw [← core_arithmetic_eq_lem_15176]
    ext x
    simp [Finset.mem_map_equiv]
  rw [e]
  exact T'.2

lemma core_arithmetic_eq_of_matrix_lem_410 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₁ = γ'.toBlocks₂₁ * γ.toBlocks₁₁ + γ'.toBlocks₂₂ * γ.toBlocks₂₁ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₁, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma core_arithmetic_eq_of_matrix_lem_144 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) :
    (γ' * γ).toBlocks₂₂ = γ'.toBlocks₂₁ * γ.toBlocks₁₂ + γ'.toBlocks₂₂ * γ.toBlocks₂₂ := by
  ext i j
  simp [toBlocks₂₁, toBlocks₁₂, toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type]

lemma core_arithmetic_eq_of_matrix_lem_312 (A B C D C' D' τ : Matrix (Fin g) (Fin g) ℂ)
    (h : (C * τ + D)⁻¹ * (C * τ + D) = 1) :
    (C' * A + D' * C) * τ + (C' * B + D' * D) =
      (C' * ((A * τ + B) * (C * τ + D)⁻¹) + D') * (C * τ + D) := by
  have e : C' * ((A * τ + B) * (C * τ + D)⁻¹) * (C * τ + D) = C' * (A * τ + B) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one]
  rw [Matrix.add_mul _ D', e]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  abel

lemma matrix_linear_eq_of_matrix_lem_1024 (γ' γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (hτ : IsUnit (matrixMatrixDef_46 γ τ).det) :
    matrixMatrixDef_46 (γ' * γ) τ =
      matrixMatrixDef_46 γ' (matrixMatrixDef_50 γ τ) * matrixMatrixDef_46 γ τ := by
  have hinv := nonsing_inv_mul _ hτ
  simp only [matrixMatrixDef_46, matrixMatrixDef_50, matrixMatrixDef_42] at hinv ⊢
  rw [core_arithmetic_eq_of_matrix_lem_410, core_arithmetic_eq_of_matrix_lem_144, Matrix.map_add, Matrix.map_add, matrix_linear_eq_of_matrix_lem_536,
    matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536, matrix_linear_eq_of_matrix_lem_536]
  exact core_arithmetic_eq_of_matrix_lem_312 _ _ _ _ _ _ _ hinv
  all_goals exact fun a b => Int.cast_add a b

lemma core_arithmetic_eq_of_matrix_lem_424 (τ : Matrix (Fin g) (Fin g) ℂ) :
    matrixMatrixDef_46 1 τ = 1 := by
  have h21 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₁ = 0 := by
    ext i j
    simp [toBlocks₂₁, one_apply]
  have h_step_hyp_13280 : (1 : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).toBlocks₂₂ = 1 := by
    ext i j
    simp [toBlocks₂₂, one_apply]
  simp [matrixMatrixDef_46, h21, h_step_hyp_13280]

lemma core_arithmetic_eq_lem_20936 {M : ℕ} (a : Fin g → Fin M) :
    (fun j => ((a j : ℕ) : ℝ) / M) = fun j => (((a j : ℕ) : ℤ) : ℝ) / M := by
  simp only [Int.cast_natCast]

lemma core_arithmetic_eq_lem_22016 {M : ℕ} (hM : 0 < M) (a b : Fin g → ℤ) :
    exp (2 * Real.pi * I * (((fun j => (a j : ℝ) / M) ⬝ᵥ fun j => (b j : ℝ) / M : ℝ) : ℂ)) ^
      (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  refine core_arithmetic_eq_lem_18280 (8 * (a ⬝ᵥ b)) ?_
  rw [core_arithmetic_eq_lem_17740]
  push_cast
  field_simp

end Arithmetic2.AbelianHeights.CoreArithmeticNs3174
