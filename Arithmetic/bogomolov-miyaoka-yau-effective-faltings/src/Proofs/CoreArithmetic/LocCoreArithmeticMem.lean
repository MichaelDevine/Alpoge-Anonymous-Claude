import Proofs.MatrixLinear.LocMatrixDetInj

noncomputable section

namespace Arithmetic2.Parshin.Loc

open Module CoreArithmeticNs3662 Val
open scoped NNReal Classical

namespace CoreArithmeticNs720

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem core_arithmetic_mem_lem_408 {A B : Set F} (f : F → F) (matrix_linear_le_lem_250 : ∀ a a', f (a + a') = f a + f a')
    (supp_deg_mem_lem : ∀ (c : Ω) a, f (c • a) = c • f a) (hf : ∀ a ∈ A, f a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B) {a : F}
    (h : a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) A) : f a ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) B :=
  matrix_linear_mem_lem_68 (b := b) { toFun := f, map_add' := matrix_linear_le_lem_250, map_smul' := supp_deg_mem_lem } hf h

theorem sum_mem_lem_884 (D : Derivation Ω F F) {ι ι' : Type} (e : ι → F) (e' : ι' → F) (T : Set F)
    (hT : ∀ i i' l, (e i * D (e i') - e i' * D (e i)) * e' l ∈ T) {x y z : F}
    (hx : x ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range e)) (hy : y ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range e))
    (hz : z ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range e')) : (x * D y - y * D x) * z ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) T := by
  refine core_arithmetic_mem_lem_408 (fun x => (x * D y - y * D x) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hx
  rintro _ ⟨i, rfl⟩
  refine core_arithmetic_mem_lem_408 (fun y => (e i * D y - y * D (e i)) * z)
    (fun a a' => by simp only [Derivation.map_add]; ring)
    (fun c a => by simp only [Derivation.map_smul]; simp only [Algebra.smul_def]; ring) ?_ hy
  rintro _ ⟨i', rfl⟩
  refine core_arithmetic_mem_lem_408 (fun z => (e i * D (e i') - e i' * D (e i)) * z)
    (fun a a' => mul_add _ a a') (fun c a => mul_smul_comm c _ a) ?_ hz
  rintro _ ⟨l, rfl⟩
  exact submodule_mem_lem_82 (hT i i' l)

theorem matrix_linear_mem_lem_20 {ι : Type} (c : F) (e : ι → F) (T : Set F) (hT : ∀ l, c * e l ∈ T) {y : F}
    (hy : y ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range e)) : c * y ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) T := by
  refine core_arithmetic_mem_lem_408 (fun y => c * y) (fun a a' => mul_add c a a')
    (fun t a => mul_smul_comm t c a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact submodule_mem_lem_82 (hT l)

theorem artin_galois_mem_lem_26 {ι : Type} (q : Ω) (e : ι → F) (T : Set F) (hT : ∀ l, q • e l ∈ T) {y : F}
    (hy : y ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) (.range e)) : q • y ∈ polynomial_rings_mem_lem_2 (matrix_linear_le_lem_4 b) T := by
  refine core_arithmetic_mem_lem_408 (fun y => q • y) (fun a a' => smul_add q a a')
    (fun t a => smul_comm q t a) ?_ hy
  rintro _ ⟨l, rfl⟩
  exact submodule_mem_lem_82 (hT l)

theorem matrix_linear_le_lem_42 {x y : Ω} (hx : b x ≤ 1) (hy : b y ≤ 1) : b (x * y) ≤ 1 := by
  rw [map_mul]; exact mul_le_one' hx hy

theorem artin_galois_le_of_nat_deg_lem {x : Ω} (hx : b x ≤ 1) (n : ℕ) : b (x ^ n) ≤ 1 := by
  rw [map_pow]; exact pow_le_one' hx n

end CoreArithmeticNs720

open CoreArithmeticNs720 in
theorem core_arithmetic_eq_lem_6002 : CoreArithmeticNs720 := by
  intro Ω F _ _ _ X b g ν G q q' κ μ φ hκ hμ hq hG mvpoly_poly_tot_deg_le_lem_206 hφ h_eq_hyp_1856
  have h2 := hG 2 (by simp)
  have h7 := hG 7 (by simp)
  have h_le_hyp_4630 := hG 17 (by simp)
  have h_le_hyp_10858 := hG 30 (by simp)
  have h32 := hG 32 (by simp)
  have h_step_hyp_32334 : b (κ ^ 3) ≤ 1 := artin_galois_le_of_nat_deg_lem hκ 3
  unfold artin_galois_prop_of_mvpoly_poly_lem_6
  refine ⟨?_, fun j => ?_⟩
  · have e : (μ * κ ^ 4) • φ = (μ * κ ^ 3) • (κ • φ) := by rw [smul_smul]; ring_nf
    rw [e]
    exact convex_measure_eq_of_zmod_lem_578 (matrix_linear_le_lem_42 hμ h_step_hyp_32334) (h2.2 φ hφ)
  · have e : (μ * κ ^ 4) • φ * G 30 j = κ ^ 3 • (μ • (φ * (κ • G 30 j))) := by
      simp only [Algebra.smul_def, map_mul, map_pow]; ring
    have H := h_eq_hyp_1856 _ (h_le_hyp_10858.1 j)
    change (μ * κ ^ 4) • φ * G 30 j ∈ _
    rw [e]
    refine core_arithmetic_mem_lem_408 (fun x => κ ^ 3 • x) (fun a a' => smul_add _ a a') (fun t a => smul_comm _ t a) ?_ H
    rintro _ (⟨_, ⟨a₁, ha₁, a₂, ha₂, rfl⟩, h, hh, rfl⟩ | ⟨_, ⟨i, rfl⟩, h, hh, rfl⟩)
    · have e' : κ ^ 3 • ((a₁ * X.D a₂ - a₂ * X.D a₁) * h) =
          ((κ • a₁) * X.D (κ • a₂) - (κ • a₂) * X.D (κ • a₁)) * (κ • h) := by
        simp only [Derivation.map_smul]; simp only [Algebra.smul_def, map_pow]; ring
      simp only [e']
      exact sum_mem_lem_884 X.D (G 7) (G 17) _ (fun i i' l => Or.inl (Or.inl ⟨i, i', l, rfl⟩))
        (h7.2 _ ha₁) (h7.2 _ ha₂) (h_le_hyp_4630.2 _ hh)
    · by_cases hi : ν ≤ (i : ℕ)
      · have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else q' * κ) • G 2 i * h) =
            κ ^ 3 • (G 2 i * (κ • h)) := by
          simp only [hi, ↓reduceIte, Algebra.smul_def]; ring
        simp only [e']
        exact convex_measure_eq_of_zmod_lem_578 h_step_hyp_32334 (matrix_linear_mem_lem_20 (G 2 i) (G 30) _
          (fun l => Or.inl (Or.inr ⟨i, l, hi, rfl⟩)) (h_le_hyp_10858.2 _ hh))
      · by_cases polynomial_rings_eq_lem_1442 : q = 0
        · have hq' : q' = 0 := by
            rw [polynomial_rings_eq_lem_1442, map_zero] at hq
            exact (Valuation.zero_iff b).mp (le_antisymm hq zero_le)
          simp only [hi, ↓reduceIte, hq', zero_mul, zero_smul, smul_zero]
          exact sum_eq_zero_lem_160
        · obtain ⟨t, ht, rfl⟩ : ∃ t, b t ≤ 1 ∧ q' = t * q := by
            refine ⟨q' / q, ?_, (div_mul_cancel₀ q' polynomial_rings_eq_lem_1442).symm⟩
            rw [map_div₀]
            exact div_le_one_of_le₀ hq zero_le
          have e' : κ ^ 3 • ((if ν ≤ (i : ℕ) then κ else t * q * κ) • G 2 i * h) =
              (t * κ ^ 2) • (q • (κ • ((κ • G 2 i) * h))) := by
            simp only [hi, ↓reduceIte, Algebra.smul_def, map_mul, map_pow]; ring
          simp only [e']
          have hp : (κ • G 2 i) * h ∈ core_arithmetic_mem_lem_4 X b 32 := mvpoly_poly_tot_deg_le_lem_206 ⟨_, h2.1 i, h, hh, rfl⟩
          exact convex_measure_eq_of_zmod_lem_578 (matrix_linear_le_lem_42 ht (artin_galois_le_of_nat_deg_lem hκ 2)) (artin_galois_mem_lem_26 q (G 32) _
            (fun l => Or.inr ⟨l, rfl⟩) (h32.2 _ hp))

end Arithmetic2.Parshin.Loc
