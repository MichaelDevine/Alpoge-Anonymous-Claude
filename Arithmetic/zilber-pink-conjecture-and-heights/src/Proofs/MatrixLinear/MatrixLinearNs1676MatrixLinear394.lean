import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearProducts
import Proofs.MatrixLinear.MatrixLinearNs1676MeasurableSubmoduleStruct

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36

abbrev matrixLinearDef_394 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) : PolynomialRingsNs280 := ⟨D.n, D.L, y, connectedComponentIn_subset _ _ hy⟩

theorem matrix_linear_eq_lem_6784 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) : (matrixLinearDef_394 D y hy).X = D.X := by
  show connectedComponentIn (matrix_linear_nonempty_lem_12 D.L) y = connectedComponentIn (matrix_linear_nonempty_lem_12 D.L) D.y₀
  exact (connectedComponentIn_eq hy).symm

theorem matrix_linear_eq_lem_9452 (D : PolynomialRingsNs280) (f g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (hf : D.ComplexAnalyticNs154 f) (hg : D.ComplexAnalyticNs154 g) :
    D.ComplexAnalyticNs154 (fun x => f x * g x) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  obtain ⟨ψ, hψ, h_eq_hyp_2262⟩ := hg
  exact ⟨fun z => φ z * ψ z, hφ.mul hψ, fun y hy => by simp only [hfφ y hy, h_eq_hyp_2262 y hy]⟩

theorem matrix_linear_eq_lem_322 (D : PolynomialRingsNs280) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (hf : D.ComplexAnalyticNs154 f) (k : ℕ) : D.ComplexAnalyticNs154 (fun x => f x ^ k) := by
  obtain ⟨φ, hφ, hfφ⟩ := hf
  exact ⟨fun z => φ z ^ k, hφ.pow k, fun y hy => by simp only [hfφ y hy]⟩

theorem matrix_linear_eq_lem_1682 {n : ℕ} (A B : CoreArithmeticNs1920 n ℚ) : artin_galois_iff_lem_86 (A * B) = artin_galois_iff_lem_86 A * artin_galois_iff_lem_86 B := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa [artin_galois_iff_lem_86] using h

theorem matrix_linear_eq_of_matrix_lem_1020 {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (B : Matrix (Fin b) (Fin c) ℚ) :
    (A * B).map (Rat.cast : ℚ → ℝ) = A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) := by
  have h := Matrix.map_mul (L := A) (M := B) (f := Rat.castHom ℝ)
  simpa using h

theorem matrix_linear_eq_of_matrix_lem_226 {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) (x : IsPolynomialRingsEqPred490 b ℚ) :
    matrix_linear_prop_of_prime_lem_26 (A *ᵥ x) = A.map (Rat.cast : ℚ → ℝ) *ᵥ matrix_linear_prop_of_prime_lem_26 x := by
  ext i
  simp [matrix_linear_prop_of_prime_lem_26, Matrix.mulVec, dotProduct]

theorem matrix_linear_eq_lem_5070 (D : PolynomialRingsNs280) (ω : CoreArithmeticNs1920 D.n ℚ) (hω : ω ∈ IsMvpolyPolyExistsPred54 D) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    artin_galois_iff_lem_86 ω * ad D.L ℝ x = ad D.L ℝ x * artin_galois_iff_lem_86 ω := by
  have key : ∀ i, artin_galois_iff_lem_86 ω * (D.L.c i).map (Int.cast : ℤ → ℝ) = (D.L.c i).map (Int.cast : ℤ → ℝ) * artin_galois_iff_lem_86 ω := by
    intro i
    have h := hω (Pi.single i 1)
    have hs : ad D.L ℚ (Pi.single i 1) = (D.L.c i).map (Int.cast : ℤ → ℚ) := by
      simp [ad, Pi.single_apply]
    rw [hs] at h
    have h2 := congrArg (fun M : CoreArithmeticNs1920 D.n ℚ => M.map (Rat.cast : ℚ → ℝ)) h
    simp only [matrix_linear_eq_of_matrix_lem_1020, Matrix.map_map] at h2
    have hc : ((Rat.cast : ℚ → ℝ) ∘ (Int.cast : ℤ → ℚ)) = (Int.cast : ℤ → ℝ) := by
      funext z; simp
    rw [hc] at h2
    exact h2
  simp only [ad, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, key]

theorem matrix_linear_eq_of_submodule_lem_134 (D : PolynomialRingsNs280) (P : CoreArithmeticNs1920 D.n ℝ) (hP : P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    P * ad D.L ℝ x = ad D.L ℝ x * P := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact matrix_linear_eq_lem_5070 D ω hω x
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem matrix_linear_eq_of_submodule_lem_10 (D : PolynomialRingsNs280) (T : CoreArithmeticNs1920 D.n ℝ) (hT : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, artin_galois_iff_lem_86 ω * T = T * artin_galois_iff_lem_86 ω) (Q : CoreArithmeticNs1920 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)) : Q * T = T * Q := by
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hT ω hω
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul, mul_add, ha, hb]
  | smul r a _ ha => rw [smul_mul_assoc, mul_smul_comm, ha]

theorem submodule_exists_of_matrix_lem_2 (D D' : PolynomialRingsNs280) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (hg : ∀ ω ∈ IsMvpolyPolyExistsPred54 D', ∃ ω' ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), g * artin_galois_iff_lem_86 ω = ω' * g) (P : CoreArithmeticNs1920 D'.n ℝ)
    (hP : P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D')) : ∃ Q ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), g * P = Q * g := by
  induction hP using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ω, hω, rfl⟩ := hy
    exact hg ω hω
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_step_hyp_34288, hQa, matrix_linear_eq_lem_13958⟩ := ha
    obtain ⟨AlgebraicNumbers, hQb, artin_galois_le_lem_2990⟩ := hb
    exact ⟨h_step_hyp_34288 + AlgebraicNumbers, Submodule.add_mem _ hQa hQb, by rw [Matrix.mul_add, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, Matrix.add_mul]⟩
  | smul r a _ ha =>
    obtain ⟨h_step_hyp_34288, hQa, matrix_linear_eq_lem_13958⟩ := ha
    exact ⟨r • h_step_hyp_34288, Submodule.smul_mem _ r hQa, by rw [Matrix.mul_smul, matrix_linear_eq_lem_13958, Matrix.smul_mul]⟩

theorem matrix_linear_eq_of_matrix_lem_468 {m p q : ℕ} (g : Matrix (Fin m) (Fin p) ℝ) (hg : g.rank = m) (A B : Matrix (Fin q) (Fin m) ℝ)
    (h : A * g = B * g) : A = B := by
  have htop : LinearMap.range g.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact hg
  have core_arithmetic_eq_lem_15176 : ∀ y, A *ᵥ y = B *ᵥ y := by
    intro y
    have hy : y ∈ LinearMap.range g.mulVecLin := by rw [htop]; exact Submodule.mem_top
    obtain ⟨x, rfl⟩ := hy
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, h]
  ext i k
  have := congrFun (core_arithmetic_eq_lem_15176 (Pi.single k 1)) i
  simpa [Matrix.mulVec_single_one] using this

theorem matrix_prod_exists_lem_2 {a b : ℕ} (α : Matrix (Fin a) (Fin b) ℚ) : ∃ B, IsMatrixMatrixExistsPred24 B α := by
  refine ⟨∏ i, ∏ j, (α i j).den, ∏ i, ∏ j, (α i j).den, ?_, le_refl _, ?_⟩
  · exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Rat.den_pos _
  · intro i j
    exact (Finset.dvd_prod_of_mem (fun j => (α i j).den) (Finset.mem_univ j)).trans
      (Finset.dvd_prod_of_mem (fun i => ∏ j, (α i j).den) (Finset.mem_univ i))

theorem matrix_linear_prop_of_submodule_matrix_lem_16 (D₀ D D' : PolynomialRingsNs280) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ)
    (t₀ : CoreArithmeticNs1920 D₀.n ℚ) (t : CoreArithmeticNs1920 D.n ℚ) (t' : CoreArithmeticNs1920 D'.n ℚ) (g : Matrix (Fin D.n) (Fin D'.n) ℝ)
    (ht : t * ι = ι * t₀) (htc : ∀ ω ∈ IsMvpolyPolyExistsPred54 D, ω * t = t * ω)
    (ht' : t' * ι' = ι' * t₀) (h_step_hyp_58458 : ∀ ω ∈ IsMvpolyPolyExistsPred54 D', ω * t' = t' * ω)
    (h_eq_hyp_6550 : g * ι'.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ))
    (hg : ∀ ω ∈ IsMvpolyPolyExistsPred54 D', ∃ ω' ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), g * artin_galois_iff_lem_86 ω = ω' * g)
    (mvpoly_poly_submodule_exists_lem_6 : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : CoreArithmeticNs1920 D'.n ℚ) (x : IsPolynomialRingsEqPred490 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x}) : g * artin_galois_iff_lem_86 t' = artin_galois_iff_lem_86 t * g := by
  have h_mem_hyp_1064 : ∀ Q ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), Q * artin_galois_iff_lem_86 t = artin_galois_iff_lem_86 t * Q := by
    intro Q hQ
    exact matrix_linear_eq_of_submodule_lem_10 D (artin_galois_iff_lem_86 t) (fun ω hω => by rw [← matrix_linear_eq_lem_1682, ← matrix_linear_eq_lem_1682, htc ω hω]) Q hQ
  have hι : artin_galois_iff_lem_86 t * ι.map (Rat.cast : ℚ → ℝ) = ι.map (Rat.cast : ℚ → ℝ) * artin_galois_iff_lem_86 t₀ := by
    simp only [artin_galois_iff_lem_86]; rw [← matrix_linear_eq_of_matrix_lem_1020, ← matrix_linear_eq_of_matrix_lem_1020, ht]
  have hι' : artin_galois_iff_lem_86 t' * ι'.map (Rat.cast : ℚ → ℝ) = ι'.map (Rat.cast : ℚ → ℝ) * artin_galois_iff_lem_86 t₀ := by
    simp only [artin_galois_iff_lem_86]; rw [← matrix_linear_eq_of_matrix_lem_1020, ← matrix_linear_eq_of_matrix_lem_1020, ht']
  have hgen : ∀ v : IsPolynomialRingsEqPred490 D'.n ℚ, g *ᵥ (artin_galois_iff_lem_86 t' *ᵥ matrix_linear_prop_of_prime_lem_26 v) = artin_galois_iff_lem_86 t *ᵥ (g *ᵥ matrix_linear_prop_of_prime_lem_26 v) := by
    intro v
    have core_arithmetic_eq_lem_15176 : v ∈ Submodule.span ℚ {v | ∃ (ω : CoreArithmeticNs1920 D'.n ℚ) (x : IsPolynomialRingsEqPred490 D₀.n ℚ), (∀ z, ω * ad D'.L ℚ z = ad D'.L ℚ z * ω) ∧
      v = ω *ᵥ ι' *ᵥ x} := mvpoly_poly_submodule_exists_lem_6 Submodule.mem_top
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨ω, x, hω, rfl⟩ := hy
      obtain ⟨ω', h_step_hyp_25444, e⟩ := hg ω hω
      have h1 : matrix_linear_prop_of_prime_lem_26 (ω *ᵥ ι' *ᵥ x) = artin_galois_iff_lem_86 ω *ᵥ (ι'.map (Rat.cast : ℚ → ℝ) *ᵥ matrix_linear_prop_of_prime_lem_26 x) := by
        rw [matrix_linear_eq_of_matrix_lem_226, matrix_linear_eq_of_matrix_lem_226] <;> rfl
      have hc : artin_galois_iff_lem_86 t' * artin_galois_iff_lem_86 ω = artin_galois_iff_lem_86 ω * artin_galois_iff_lem_86 t' := by rw [← matrix_linear_eq_lem_1682, ← matrix_linear_eq_lem_1682, h_step_hyp_58458 ω hω]
      have key : g * (artin_galois_iff_lem_86 t' * (artin_galois_iff_lem_86 ω * ι'.map (Rat.cast : ℚ → ℝ))) =
          artin_galois_iff_lem_86 t * (g * (artin_galois_iff_lem_86 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
        calc g * (artin_galois_iff_lem_86 t' * (artin_galois_iff_lem_86 ω * ι'.map (Rat.cast : ℚ → ℝ)))
            = g * (artin_galois_iff_lem_86 ω * (artin_galois_iff_lem_86 t' * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← Matrix.mul_assoc (artin_galois_iff_lem_86 t'), hc, Matrix.mul_assoc]
          _ = ω' * (g * ι'.map (Rat.cast : ℚ → ℝ) * artin_galois_iff_lem_86 t₀) := by
              rw [hι', ← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = ω' * (artin_galois_iff_lem_86 t * ι.map (Rat.cast : ℚ → ℝ)) := by rw [h_eq_hyp_6550, ← hι]
          _ = artin_galois_iff_lem_86 t * (ω' * ι.map (Rat.cast : ℚ → ℝ)) := by
              rw [← Matrix.mul_assoc, h_mem_hyp_1064 ω' h_step_hyp_25444, Matrix.mul_assoc]
          _ = artin_galois_iff_lem_86 t * (g * (artin_galois_iff_lem_86 ω * ι'.map (Rat.cast : ℚ → ℝ))) := by
              rw [← h_eq_hyp_6550, ← Matrix.mul_assoc ω', ← e, Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.mulVec_mulVec]
      rw [key]
    | zero =>
      have h_le_hyp_2628 : matrix_linear_prop_of_prime_lem_26 (0 : IsPolynomialRingsEqPred490 D'.n ℚ) = 0 := by ext i; simp [matrix_linear_prop_of_prime_lem_26]
      simp [h_le_hyp_2628]
    | add a b _ _ ha hb =>
      have h_le_hyp_2628 : matrix_linear_prop_of_prime_lem_26 (a + b) = matrix_linear_prop_of_prime_lem_26 a + matrix_linear_prop_of_prime_lem_26 b := by ext i; simp [matrix_linear_prop_of_prime_lem_26]
      simp only [h_le_hyp_2628, Matrix.mulVec_add, ha, hb]
    | smul r a _ ha =>
      have h_le_hyp_2628 : matrix_linear_prop_of_prime_lem_26 (r • a) = (r : ℝ) • matrix_linear_prop_of_prime_lem_26 a := by ext i; simp [matrix_linear_prop_of_prime_lem_26]
      simp only [h_le_hyp_2628, Matrix.mulVec_smul, ha]
  ext a b
  have h := congrFun (hgen (Pi.single b 1)) a
  have hs : matrix_linear_prop_of_prime_lem_26 (Pi.single b (1 : ℚ)) = Pi.single b (1 : ℝ) := by
    ext i; by_cases h : i = b <;> simp [matrix_linear_prop_of_prime_lem_26, Pi.single_apply, h]
  rw [hs, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single_one] using h


theorem submodule_exists_of_det_lem (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (hα : D.MatrixLinearNs62 D α) (diff_det_eq_of_matrix_lem_6 : IsUnit α.det) (Q : CoreArithmeticNs1920 D.n ℝ)
    (hQ : Q ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D)) : ∃ Q' ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D), Q' * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * Q := by
  have hinv : α * α⁻¹ = 1 := Matrix.mul_nonsing_inv α diff_det_eq_of_matrix_lem_6
  have hinv' : α⁻¹ * α = 1 := Matrix.nonsing_inv_mul α diff_det_eq_of_matrix_lem_6
  have h_step_hyp_8366 : ∀ x, α * ad D.L ℚ x = ad D.L ℚ (α *ᵥ x) * α := hα.2.2.1
  have h1 : ∀ z, α * ad D.L ℚ (α⁻¹ *ᵥ z) = ad D.L ℚ z * α := by
    intro z
    have := h_step_hyp_8366 (α⁻¹ *ᵥ z)
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] at this
  have hk : ∀ z, α⁻¹ * ad D.L ℚ z = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by
    intro z
    calc α⁻¹ * ad D.L ℚ z = α⁻¹ * ad D.L ℚ z * (α * α⁻¹) := by rw [hinv, mul_one]
      _ = α⁻¹ * (ad D.L ℚ z * α) * α⁻¹ := by simp only [mul_assoc]
      _ = α⁻¹ * (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * α⁻¹ := by rw [h1]
      _ = (α⁻¹ * α) * ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by simp only [mul_assoc]
      _ = ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹ := by rw [hinv', one_mul]
  induction hQ using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨q, hq, rfl⟩ := hy
    refine ⟨artin_galois_iff_lem_86 (α * q * α⁻¹), ⟨α * q * α⁻¹, ?_, rfl⟩ |> Submodule.subset_span, ?_⟩
    · intro z
      calc α * q * α⁻¹ * ad D.L ℚ z = α * (q * (α⁻¹ * ad D.L ℚ z)) := by simp only [mul_assoc]
        _ = α * (q * (ad D.L ℚ (α⁻¹ *ᵥ z) * α⁻¹)) := by rw [hk z]
        _ = α * (ad D.L ℚ (α⁻¹ *ᵥ z) * q * α⁻¹) := by rw [← mul_assoc q, hq]
        _ = (α * ad D.L ℚ (α⁻¹ *ᵥ z)) * (q * α⁻¹) := by simp only [mul_assoc]
        _ = (ad D.L ℚ z * α) * (q * α⁻¹) := by rw [h1]
        _ = ad D.L ℚ z * (α * q * α⁻¹) := by simp only [mul_assoc]
    · rw [← matrix_linear_eq_lem_1682, ← matrix_linear_eq_lem_1682]
      congr 1
      simp only [mul_assoc, hinv', mul_one]
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨h_step_hyp_34288, hQa, matrix_linear_eq_lem_13958⟩ := ha
    obtain ⟨AlgebraicNumbers, hQb, artin_galois_le_lem_2990⟩ := hb
    exact ⟨h_step_hyp_34288 + AlgebraicNumbers, Submodule.add_mem _ hQa hQb, by rw [add_mul, mul_add, matrix_linear_eq_lem_13958, artin_galois_le_lem_2990]⟩
  | smul r a _ ha =>
    obtain ⟨h_step_hyp_34288, hQa, matrix_linear_eq_lem_13958⟩ := ha
    exact ⟨r • h_step_hyp_34288, Submodule.smul_mem _ r hQa, by rw [smul_mul_assoc, mul_smul_comm, matrix_linear_eq_lem_13958]⟩

theorem det_eq_lem_236 (D : PolynomialRingsNs280) (α : CoreArithmeticNs1920 D.n ℚ) (hu : IsUnit (artin_galois_iff_lem_86 α).det) : IsUnit α.det := by
  have h : (artin_galois_iff_lem_86 α).det = ((α.det : ℚ) : ℝ) := by
    have h := RingHom.map_det (Rat.castHom ℝ) α
    simpa [artin_galois_iff_lem_86, RingHom.mapMatrix_apply] using h.symm
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  rw [h, h0, Rat.cast_zero] at hu
  exact not_isUnit_zero hu

theorem matrix_linear_eq_lem_11324 (D : PolynomialRingsNs280) (Z Z' : ℕ) (y : IsPolynomialRingsEqPred490 D.n ℝ) (h : MatrixLinearReductionNs D Z y) (IsConvexMeasureExistsPred82 : Z ≤ Z') : MatrixLinearReductionNs D Z' y := by
  refine ⟨h.1, fun a ha => ?_⟩
  have h1 := h.2 a ha
  have hq : 0 ≤ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) := by
    by_contra hneg
    push_neg at hneg
    have : (Z : ℝ) * (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hneg.le
    linarith
  calc (1 : ℝ) ≤ Z * (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) := h1
    _ ≤ Z' * (matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a) ⬝ᵥ D.exp_norm_exists_lem_6 y *ᵥ matrix_linear_prop_of_prime_lem_26 (submoduleDef_248 a)) := mul_le_mul_of_nonneg_right (by exact_mod_cast IsConvexMeasureExistsPred82) hq

def IsMatrixLinearExistsPred22 (c : ℕ) (D : PolynomialRingsNs280) (X : ℕ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (i : Fin 2) : Prop :=
  ∀ B (Z k : ℕ) (f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ), 0 < k → D.ComplexAnalyticNs154 f → ∀ l, SchemesCurvesNs922 D B (t i) l → ∀ x ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l),
    (∀ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), norm_integral_eq_of_measurable_lem D k f y ≤ 1) → MatrixLinearReductionNs D Z x →
      ∃ y ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l), MatrixLinearReductionNs D ((X + 2) ^ c) y ∧ norm_integral_eq_of_measurable_lem D k f x ≤ (X + Z + 2) ^ (c * k) * norm_integral_eq_of_measurable_lem D k f y

theorem matrix_linear_prop_lem_1106 (c c' : ℕ) (hc : c ≤ c') (D : PolynomialRingsNs280) (X : ℕ) (t : Fin 2 → CoreArithmeticNs1920 D.n ℚ) (i : Fin 2)
    (h : IsMatrixLinearExistsPred22 c D X t i) : IsMatrixLinearExistsPred22 c' D X t i := by
  intro B Z k f hk hf l hl x hx supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_7972
  obtain ⟨y, hy, h_step_hyp_21492, core_arithmetic_prop_lem_2620⟩ := h B Z k f hk hf l hl x hx supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_7972
  refine ⟨y, hy, matrix_linear_eq_lem_11324 D _ _ y h_step_hyp_21492 (Nat.pow_le_pow_right (by omega) hc), core_arithmetic_prop_lem_2620.trans ?_⟩
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem D k f y := by unfold norm_integral_eq_of_measurable_lem; positivity
  apply mul_le_mul_of_nonneg_right _ h0
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ Z := Nat.cast_nonneg _
  exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right k hc)

theorem matrix_linear_prop_of_matrix_lem_58 (hTR : ArtinGaloisNs3102) (h_le_hyp_3118 : ArtinGaloisStruct496) (hFI : IsArtinGaloisExistsPred328) (h_eq_hyp_3928 : WittSubspaceNs386)
    (D₀ : PolynomialRingsNs280) (t₀ : Fin 2 → CoreArithmeticNs1920 D₀.n ℚ) (h_eq_hyp_2056 : IsPolynomialRingsNeZeroPred D₀)
    (D' : PolynomialRingsNs280) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → CoreArithmeticNs1920 D'.n ℚ) (hS' : IsPolynomialRingsNeZeroPred D')
    (hbc' : IsMatrixPrimeNormExistsPred4 D₀ D' ι' X' X') (hex' : WittSubspaceNs304 D' ι' t₀ t') (i : Fin 2) (y' : IsPolynomialRingsEqPred490 D'.n ℝ) (hy' : y' ∈ D'.X)
    (hRA : CoreArithmeticNs1730 D' (artin_galois_iff_lem_86 (t' i))) (h_ne_hyp_304 : t' i * t' i = 1) (h_step_hyp_46168 : coreArithmeticDef_224 (t' i) y' = y')
    (P : CoreArithmeticNs1920 D'.n ℝ) (hPs : P ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D')) (hP0 : P ≠ 0) (h_eq_hyp_7050 : P * P = P)
    (hW : ∀ W : Submodule ℝ (IsPolynomialRingsEqPred490 D'.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ matrix_linear_mem_lem_2370 D'.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D'.pp y', coreArithmeticDef_224 (t' i) v = v → ad D'.L ℝ v *ᵥ x ∈ W) → W = ⊥) :
    ∃ c, ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D'.n = D.n → IsMatrixPrimeNormExistsPred4 D₀ D ι X X → WittSubspaceNs304 D ι t₀ t → IsMatrixLinearExistsPred22 c D X t i := by
  have hX₁ : (matrixLinearDef_394 D' y' hy').X = D'.X := matrix_linear_eq_lem_6784 D' y' hy'
  have h_step_hyp_26122 : CoreArithmeticNs1730 (matrixLinearDef_394 D' y' hy') (artin_galois_iff_lem_86 (t' i)) := ⟨hRA.1, by rw [hX₁]; exact hRA.2⟩
  have h_step_hyp_53290 : artin_galois_iff_lem_86 (t' i) * artin_galois_iff_lem_86 (t' i) = 1 := by
    rw [← matrix_linear_eq_lem_1682, h_ne_hyp_304]
    ext a b
    by_cases h : a = b <;> simp [artin_galois_iff_lem_86, Matrix.one_apply, h]
  obtain ⟨c, hc⟩ := h_eq_hyp_3928 (matrixLinearDef_394 D' y' hy') (artin_galois_iff_lem_86 (t' i)) P h_step_hyp_26122 h_step_hyp_53290 h_step_hyp_46168 hW hP0 h_eq_hyp_7050
    (fun x => matrix_linear_eq_of_submodule_lem_134 D' P hPs x)
  refine ⟨c, fun D ι X t hS hdim hbc hex => ?_⟩
  intro B Z k f hk hf l hl x hx supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_7972
  obtain ⟨g, h_step_hyp_61634, h_eq_hyp_6550, h_step_hyp_38524⟩ := hFI D₀ D' ι' D ι X' X' X X h_eq_hyp_2056 hS' hS hbc' hbc hdim
  obtain ⟨h_step_hyp_56484, -⟩ := hTR D' D g h_step_hyp_61634
  obtain ⟨hgr, hgn, h_step_hyp_11186, -⟩ := h_step_hyp_61634
  obtain ⟨α, ⟨h_step_hyp_47452, h_step_hyp_22784, -⟩, h_log_height_le_hyp_8⟩ := hl
  have h_step_hyp_40264 : CoreArithmeticNs1730 D (artin_galois_iff_lem_86 α) := connectedComponentIn_subset {g : CoreArithmeticNs1920 D.n ℝ | CoreArithmeticNs1730 D g} 1 h_step_hyp_22784
  have h_step_hyp_27722 : IsUnit (artin_galois_iff_lem_86 α) := (Matrix.isUnit_iff_isUnit_det _).2 h_step_hyp_40264.1.1
  have hconj : g * artin_galois_iff_lem_86 (t' i) = artin_galois_iff_lem_86 (t i) * g :=
    matrix_linear_prop_of_submodule_matrix_lem_16 D₀ D D' ι ι' (t₀ i) (t i) (t' i) g (hex i).1 (hex i).2 (hex' i).1 (hex' i).2 h_eq_hyp_6550 h_step_hyp_38524
      hbc'.2.2.2.2.2
  have h_step_hyp_61326 : artin_galois_iff_lem_86 l * artin_galois_iff_lem_86 α = artin_galois_iff_lem_86 α * artin_galois_iff_lem_86 (t i) := by rw [← matrix_linear_eq_lem_1682, ← matrix_linear_eq_lem_1682, h_log_height_le_hyp_8]
  have h_not_hyp_146 : (artin_galois_iff_lem_86 α * g) * artin_galois_iff_lem_86 (t' i) = artin_galois_iff_lem_86 l * (artin_galois_iff_lem_86 α * g) := by
    rw [Matrix.mul_assoc, hconj, ← Matrix.mul_assoc, ← h_step_hyp_61326, Matrix.mul_assoc]
  have hRI' : IsMvpolyPolyIdealMemPred8 (matrixLinearDef_394 D' y' hy') D (artin_galois_iff_lem_86 α * g) := by
    refine ⟨?_, hgn, ?_, ?_⟩
    · rw [Matrix.rank_mul_eq_right_of_isUnit_det _ _ h_step_hyp_40264.1.1]
      exact hgr
    · intro z
      show artin_galois_iff_lem_86 α * g * ad D'.L ℝ z = ad D.L ℝ ((artin_galois_iff_lem_86 α * g) *ᵥ z) * (artin_galois_iff_lem_86 α * g)
      rw [Matrix.mul_assoc, h_step_hyp_11186 z, ← Matrix.mul_assoc, h_step_hyp_40264.1.2, ← Matrix.mulVec_mulVec, Matrix.mul_assoc]
    · show (artin_galois_iff_lem_86 α * g) *ᵥ y' ∈ D.X
      rw [← Matrix.mulVec_mulVec]
      exact h_step_hyp_40264.2 _ (h_step_hyp_56484.1 hy')
  obtain ⟨hbij, -, -, h_step_hyp_57534, j, hjm, h_step_hyp_42664, h_mem_hyp_4124, -⟩ := hTR (matrixLinearDef_394 D' y' hy') D (artin_galois_iff_lem_86 α * g) hRI'
  have h_step_hyp_9926 : ∀ z ∈ (matrixLinearDef_394 D' y' hy').X, matrixMatrixDef_4 (matrixLinearDef_394 D' y' hy') z ≠ 0 := by
    intro z hz
    have h := ((h_le_hyp_3118 (matrixLinearDef_394 D' y' hy') z hz).2.2.1 z hz).2.1
    exact norm_ne_zero_iff.2 h
  set f₁ : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ := fun z => f ((artin_galois_iff_lem_86 α * g) *ᵥ z) * (j z)⁻¹ ^ k with hf₁
  have h_step_hyp_16176 : ∀ z ∈ (matrixLinearDef_394 D' y' hy').X, norm_integral_eq_of_measurable_lem (matrixLinearDef_394 D' y' hy') k f₁ z = norm_integral_eq_of_measurable_lem D k f ((artin_galois_iff_lem_86 α * g) *ᵥ z) := by
    intro z hz
    have h_step_hyp_16642 := (h_mem_hyp_4124 z hz).1
    have hj0 : j z ≠ 0 := by
      intro h0
      apply h_step_hyp_9926 z hz
      rw [← h_step_hyp_16642, h0]
      simp
    have ha : 0 < ‖j z‖ := norm_pos_iff.2 hj0
    have hG : 0 ≤ matrixMatrixDef_4 D ((artin_galois_iff_lem_86 α * g) *ᵥ z) := norm_nonneg _
    simp only [norm_integral_eq_of_measurable_lem, hf₁]
    rw [← h_step_hyp_16642, show (‖j z‖ ^ 2 * matrixMatrixDef_4 D ((artin_galois_iff_lem_86 α * g) *ᵥ z)) ^ k = (‖j z‖ ^ k) ^ 2 * matrixMatrixDef_4 D ((artin_galois_iff_lem_86 α * g) *ᵥ z) ^ k by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), norm_mul, norm_pow, norm_inv, inv_pow]
    field_simp
  have h_eq_hyp_7312 : (matrixLinearDef_394 D' y' hy').ComplexAnalyticNs154 f₁ :=
    matrix_linear_eq_lem_9452 _ _ _ ((h_step_hyp_57534 f).1 hf) (matrix_linear_eq_lem_322 _ _ h_step_hyp_42664.1 k)
  have mvpoly_poly_coeff_eq_lem_106 : ∀ z ∈ SchemesCurvesNs450 (matrixLinearDef_394 D' y' hy') (artin_galois_iff_lem_86 (t' i)), (artin_galois_iff_lem_86 α * g) *ᵥ z ∈ SchemesCurvesNs450 D (artin_galois_iff_lem_86 l) := by
    intro z hz
    refine ⟨hbij.1 hz.1, ?_⟩
    rw [Matrix.mulVec_mulVec, ← h_not_hyp_146, ← Matrix.mulVec_mulVec, hz.2]
  have h_ne_hyp_442 : ∀ z ∈ SchemesCurvesNs450 (matrixLinearDef_394 D' y' hy') (artin_galois_iff_lem_86 (t' i)), norm_integral_eq_of_measurable_lem (matrixLinearDef_394 D' y' hy') k f₁ z ≤ 1 := by
    intro z hz
    rw [h_step_hyp_16176 z hz.1]
    exact supp_coeff_le_of_mvpoly_poly_lem_80 _ (mvpoly_poly_coeff_eq_lem_106 z hz)
  have prop_fld_860 : ∀ ω : CoreArithmeticNs1920 D.n ℝ, ω * (artin_galois_iff_lem_86 α * g) = (artin_galois_iff_lem_86 α * g) * P → ω ∈ Submodule.span ℝ (artin_galois_iff_lem_86 '' IsMvpolyPolyExistsPred54 D) := by
    intro ω hω
    obtain ⟨Q, hQ, h_step_hyp_13988⟩ := submodule_exists_of_matrix_lem_2 D D' g h_step_hyp_38524 P hPs
    obtain ⟨Q', hQ', h_eq_hyp_2390⟩ := submodule_exists_of_det_lem D α h_step_hyp_47452 (det_eq_lem_236 D α h_step_hyp_40264.1.1) Q hQ
    have e1 : (ω * artin_galois_iff_lem_86 α) * g = (Q' * artin_galois_iff_lem_86 α) * g := by
      calc (ω * artin_galois_iff_lem_86 α) * g = ω * (artin_galois_iff_lem_86 α * g) := Matrix.mul_assoc _ _ _
        _ = artin_galois_iff_lem_86 α * g * P := hω
        _ = artin_galois_iff_lem_86 α * (g * P) := Matrix.mul_assoc _ _ _
        _ = artin_galois_iff_lem_86 α * (Q * g) := by rw [h_step_hyp_13988]
        _ = (artin_galois_iff_lem_86 α * Q) * g := (Matrix.mul_assoc _ _ _).symm
        _ = (Q' * artin_galois_iff_lem_86 α) * g := by rw [h_eq_hyp_2390]
    have e2 := matrix_linear_eq_of_matrix_lem_468 g (hgr.trans hgn) _ _ e1
    have h_step_hyp_63444 : (artin_galois_iff_lem_86 α).rank = D.n := by
      rw [Matrix.rank_of_isUnit _ h_step_hyp_27722, Fintype.card_fin]
    have matrix_linear_eq_lem_9940 := matrix_linear_eq_of_matrix_lem_468 (artin_galois_iff_lem_86 α) h_step_hyp_63444 _ _ e2
    rw [matrix_linear_eq_lem_9940]
    exact hQ'
  obtain ⟨x₁, hx₁, hgx⟩ := hbij.2.2 hx.1
  have hgx' : (artin_galois_iff_lem_86 α * g) *ᵥ x₁ = x := hgx
  have h_mem_hyp_1944 : x₁ ∈ SchemesCurvesNs450 (matrixLinearDef_394 D' y' hy') (artin_galois_iff_lem_86 (t' i)) := by
    refine ⟨hx₁, ?_⟩
    apply hbij.2.1 (h_step_hyp_26122.2 x₁ hx₁) hx₁
    show (artin_galois_iff_lem_86 α * g) *ᵥ (artin_galois_iff_lem_86 (t' i) *ᵥ x₁) = (artin_galois_iff_lem_86 α * g) *ᵥ x₁
    rw [Matrix.mulVec_mulVec, h_not_hyp_146, ← Matrix.mulVec_mulVec, hgx', hx.2]
  obtain ⟨y₁, hy₁, h_step_hyp_21492, core_arithmetic_prop_lem_2620⟩ := hc D (artin_galois_iff_lem_86 α * g) X Z k f₁ hS hRI' prop_fld_860 hbc.2.2.2.2.1 hk h_eq_hyp_7312 h_ne_hyp_442 x₁ h_mem_hyp_1944
    ((congrArg (MatrixLinearReductionNs D Z) hgx').mpr h_step_hyp_7972)
  refine ⟨(artin_galois_iff_lem_86 α * g) *ᵥ y₁, mvpoly_poly_coeff_eq_lem_106 y₁ hy₁, h_step_hyp_21492, ?_⟩
  have e1 := h_step_hyp_16176 x₁ hx₁
  have e2 := h_step_hyp_16176 y₁ hy₁.1
  rw [hgx'] at e1
  rw [← e1]
  exact le_of_le_of_eq core_arithmetic_prop_lem_2620 (congrArg _ e2)

theorem matrix_linear_eq_lem_10082 (hTR : ArtinGaloisNs3102) (h_le_hyp_3118 : ArtinGaloisStruct496) (hFI : IsArtinGaloisExistsPred328) (h_eq_hyp_3928 : WittSubspaceNs386) (hBC : IsSubmoduleExistsPred8) (hHK : IsMatrixLinearEqPred678) : IsMatrixLinearExistsPred610 := by
  intro D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨artinGaloisDef_92, τB, -, hB⟩ := hBC D₀ y₀ t₀ h_eq_hyp_4572 n
  obtain ⟨cH, hH⟩ := hHK n
  have h_eq_hyp_2056 : IsPolynomialRingsNeZeroPred D₀ := h_eq_hyp_4572.matrix_linear_eq_lem_14106.1
  have hy₀ : y₀ ∈ D₀.X := h_eq_hyp_4572.matrix_linear_eq_lem_14106.2.2.2
  have core_arithmetic_eq_lem_7230 : ∀ (m : ℕ) (i : Fin 2), ∃ c, ∀ D ι X t, IsPolynomialRingsNeZeroPred D → D.n ≤ n → D.n = m → IsMatrixPrimeNormExistsPred4 D₀ D ι X X →
      WittSubspaceNs304 D ι t₀ t → IsMatrixLinearExistsPred22 c D X t i := by
    intro m i
    by_cases hm : ∃ (D' : PolynomialRingsNs280) (ι' : Matrix (Fin D'.n) (Fin D₀.n) ℚ) (X' : ℕ) (t' : Fin 2 → CoreArithmeticNs1920 D'.n ℚ),
        IsPolynomialRingsNeZeroPred D' ∧ D'.n ≤ n ∧ D'.n = m ∧ IsMatrixPrimeNormExistsPred4 D₀ D' ι' X' X' ∧ WittSubspaceNs304 D' ι' t₀ t'
    · obtain ⟨D', ι', X', t', hS', hn', hm', hbc', hex'⟩ := hm
      obtain ⟨-, -, -, hBi⟩ := hB D' ι' X' t' hS' hn' hbc' hex'
      obtain ⟨h_step_hyp_42678, h_ne_hyp_304, h_step_hyp_46168, ⟨P, hPs, hP0, h_eq_hyp_7050, hW⟩, -⟩ := hBi i
      have hy' : coreArithmeticDef_224 ι' y₀ ∈ D'.X := hbc'.2.2.2.1 y₀ hy₀
      obtain ⟨B₀, hB₀⟩ := matrix_prod_exists_lem_2 (t' i)
      have hRA : CoreArithmeticNs1730 D' (artin_galois_iff_lem_86 (t' i)) :=
        (hH D' X' hn' hS' hbc'.2.2.2.2.1 B₀ (t' i) (coreArithmeticDef_224 ι' y₀) 0 h_step_hyp_42678 hB₀).1
      obtain ⟨c, hc⟩ := matrix_linear_prop_of_matrix_lem_58 hTR h_le_hyp_3118 hFI h_eq_hyp_3928 D₀ t₀ h_eq_hyp_2056 D' ι' X' t' hS' hbc' hex' i (coreArithmeticDef_224 ι' y₀) hy' hRA h_ne_hyp_304 h_step_hyp_46168
        P hPs hP0 h_eq_hyp_7050 hW
      exact ⟨c, fun D ι X t hS _ hD hbc hex => hc D ι X t hS (hm'.trans hD.symm) hbc hex⟩
    · exact ⟨0, fun D ι X t hS hn hD hbc hex => absurd ⟨D, ι, X, t, hS, hn, hD, hbc, hex⟩ hm⟩
  choose cf hcf using core_arithmetic_eq_lem_7230
  refine ⟨∑ m ∈ Finset.range (n + 1), ∑ j, cf m j, (), trivial, fun D ι X t hS hn hbc hex => ?_⟩
  intro B Z k f hk hf i l hl x hx supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_7972
  have hle : cf D.n i ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j := by
    calc cf D.n i ≤ ∑ j, cf D.n j := Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      _ ≤ ∑ m ∈ Finset.range (n + 1), ∑ j, cf m j :=
        Finset.single_le_sum (f := fun m => ∑ j, cf m j) (fun m _ => Nat.zero_le _)
          (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact matrix_linear_prop_lem_1106 _ _ hle D X t i (hcf D.n i D ι X t hS hn rfl hbc hex) B Z k f hk hf l hl x hx supp_coeff_le_of_mvpoly_poly_lem_80 h_step_hyp_7972

end PureShimura.MatrixLinearNs1676
