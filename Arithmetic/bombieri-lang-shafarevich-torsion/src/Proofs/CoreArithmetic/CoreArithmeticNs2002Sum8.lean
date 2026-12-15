import Proofs.MatrixLinear.TorsionPointsPolynomialRingsExists

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs2002
open Matrix Complex ComplexConjugate

variable {g : ℕ}

def sumDef_8 (R : Type) [Ring R] (g : ℕ) : MatrixLinearNs2372.AbelianHeightsNs14 g R := diagonal (Sum.elim (fun _ => -1) (fun _ => 1))

theorem core_arithmetic_lt_lem_512 (R : Type) [Ring R] : sumDef_8 R g * sumDef_8 R g = 1 := by
  unfold sumDef_8; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; cases i <;> simp

theorem core_arithmetic_eq_lem_12968 (R : Type) [Ring R] : (sumDef_8 R g)ᵀ = sumDef_8 R g := diagonal_transpose _

theorem core_arithmetic_lt_lem_540 (R : Type) [Ring R] : IsAbsPropPred2 R (sumDef_8 ℤ g) = sumDef_8 R g := by
  unfold IsAbsPropPred2 sumDef_8; rw [diagonal_map (by simp)]; congr 1; funext i; cases i <;> simp

theorem matrix_abs_lt_lem_18 (R : Type) [CommRing R] : sumDef_8 R g * J (Fin g) R * sumDef_8 R g = -J (Fin g) R := by
  unfold sumDef_8; ext (i | i) (j | j) <;> simp [Matrix.J, diagonal_mul, mul_diagonal]

def IsMatrixLinearLePred (w : MatrixLinearNs2372.artinGaloisDef_1040 g → ℚ) : MatrixLinearNs2372.artinGaloisDef_1040 g → ℚ := Sum.elim (fun j => -w (.inl j)) (fun j => w (.inr j))

theorem core_arithmetic_eq_lem_24082 (z : ℂ) : conj (MatrixLinearNs2372.ex z) = MatrixLinearNs2372.ex (-conj z) := by
  unfold MatrixLinearNs2372.ex; rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring

theorem core_arithmetic_eq_lem_22888 (z : ℂ) : MatrixLinearNs2372.ex (-z) = (MatrixLinearNs2372.ex z)⁻¹ := by
  unfold MatrixLinearNs2372.ex; rw [← Complex.exp_neg]; congr 1; ring

theorem core_arithmetic_eq_lem_24398 {z : ℂ} (h : conj z = z) : conj (MatrixLinearNs2372.ex z) = (MatrixLinearNs2372.ex z)⁻¹ := by
  rw [core_arithmetic_eq_lem_24082, h, core_arithmetic_eq_lem_22888]

theorem matrix_eq_lem_468 (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) (w : MatrixLinearNs2372.artinGaloisDef_1040 g → ℚ) : MatrixLinearNs2372.mvpolyPolyDef_720 (-(τ.map conj)) (IsMatrixLinearLePred w) = conj (MatrixLinearNs2372.mvpolyPolyDef_720 τ w) := by
  unfold MatrixLinearNs2372.mvpolyPolyDef_720
  rw [Complex.conj_tsum]
  congr 1; funext n
  dsimp only
  rw [core_arithmetic_eq_lem_24082]
  congr 1
  simp only [IsMatrixLinearLePred, Sum.elim_inl, Sum.elim_inr, dotProduct, mulVec, Matrix.neg_apply, Matrix.map_apply,
    map_sub, map_add, map_div₀, map_sum, map_mul, map_neg, map_intCast, map_ratCast, map_ofNat,
    Rat.cast_neg, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_neg, neg_sub]
  ring

theorem core_arithmetic_eq_lem_6970 (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : (-(τ.map conj)).map re = -(τ.map re) := by ext; simp
theorem matrix_linear_eq_zero_lem_336 (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : (-(τ.map conj)).map im = τ.map im := by ext; simp

theorem core_arithmetic_mem_lem_148 {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g} (h : τ ∈ MatrixLinearNs2372.absDef_314 g) : -(τ.map conj) ∈ MatrixLinearNs2372.absDef_314 g := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold Matrix.IsSymm at h1 ⊢
    rw [transpose_neg, ← transpose_map, h1]
  · rw [matrix_linear_eq_zero_lem_336]; exact h.2

theorem abs_lt_lem_446 (τ : MatrixLinearNs2372.ArtinGaloisNs1088 g) : MatrixLinearNs2372.artinGaloisDef_132 (-(τ.map conj)) = -(sumDef_8 ℝ g * MatrixLinearNs2372.artinGaloisDef_132 τ * sumDef_8 ℝ g) := by
  unfold MatrixLinearNs2372.artinGaloisDef_132; rw [core_arithmetic_eq_lem_6970, matrix_linear_eq_zero_lem_336]
  unfold sumDef_8
  ext (i | i) (j | j) <;> simp [diagonal_mul, mul_diagonal]

theorem matrix_linear_prop_of_matrix_lem_262 {N : ℕ} {A B : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ} (h : MatrixLinearNs2372.TensorLiouvilleNs68 N A B) (X Y : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ) :
    MatrixLinearNs2372.TensorLiouvilleNs68 N (X * A * Y) (X * B * Y) := by
  intro i j
  have e : X * A * Y - X * B * Y = X * (A - B) * Y := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  simp only [mul_apply]
  apply Finset.dvd_sum; intro k _
  apply Dvd.dvd.mul_right
  apply Finset.dvd_sum; intro l _
  exact Dvd.dvd.mul_left (h l k) _

theorem matrix_eq_lem_980 {N : ℕ} {A B : MatrixLinearNs2372.AbelianHeightsNs14 g ℤ} (h : MatrixLinearNs2372.TensorLiouvilleNs68 N A B) : MatrixLinearNs2372.TensorLiouvilleNs68 N (-A) (-B) := by
  intro i j
  rw [show -A - -B = -(A - B) by abel, Matrix.neg_apply]
  exact (dvd_neg).mpr (h i j)

theorem core_arithmetic_eq_lem_12484 (N : ℕ) (v : MatrixLinearNs2372.artinGaloisDef_1040 g → ℤ) :
    (fun i => (((sumDef_8 ℤ g *ᵥ v) i : ℤ) : ℚ) / (N : ℚ)) = IsMatrixLinearLePred (fun i => ((v i : ℤ) : ℚ) / (N : ℚ)) := by
  funext i; cases i <;> simp [IsMatrixLinearLePred, sumDef_8, mulVec_diagonal, neg_div]

theorem core_arithmetic_eq_lem_21050 {σ σ₀ : ℂ ≃+* ℂ} (hc : ∀ z, σ₀ z = conj (σ (conj z))) {τ : MatrixLinearNs2372.ArtinGaloisNs1088 g}
    {u : ℕ → MatrixLinearNs2372.AbelianHeightsNs14 g ℤ} (m : MatrixLinearNs2372.SchemesCurvesNs244 σ₀ τ τ u) :
    MatrixLinearNs2372.SchemesCurvesNs244 σ (-(τ.map conj)) (-(τ.map conj)) (fun N => sumDef_8 ℤ g * u N * sumDef_8 ℤ g) where
  src := core_arithmetic_mem_lem_148 m.src
  tgt := core_arithmetic_mem_lem_148 m.src
  core_arithmetic_ne_zero_lem_468 N N' h0 hd := matrix_linear_prop_of_matrix_lem_262 (m.core_arithmetic_ne_zero_lem_468 N N' h0 hd) _ _
  mul N hN := by
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    obtain ⟨k, hk, hk'⟩ := m.mul N hN
    refine ⟨k, ?_, ?_⟩
    · rw [hs, core_arithmetic_eq_lem_24398 (by simp), map_inv₀, hk, map_inv₀, core_arithmetic_eq_lem_24398 (by simp), inv_inv]
    · have e1 : (sumDef_8 ℤ g * u N * sumDef_8 ℤ g)ᵀ * J (Fin g) ℤ * (sumDef_8 ℤ g * u N * sumDef_8 ℤ g) =
          -(sumDef_8 ℤ g * ((u N)ᵀ * J (Fin g) ℤ * u N) * sumDef_8 ℤ g) := by
        rw [transpose_mul, transpose_mul, core_arithmetic_eq_lem_12968]
        have e2 : sumDef_8 ℤ g * ((u N)ᵀ * sumDef_8 ℤ g) * J (Fin g) ℤ * (sumDef_8 ℤ g * u N * sumDef_8 ℤ g) =
            sumDef_8 ℤ g * (u N)ᵀ * (sumDef_8 ℤ g * J (Fin g) ℤ * sumDef_8 ℤ g) * u N * sumDef_8 ℤ g := by
          simp only [Matrix.mul_assoc]
        rw [e2, matrix_abs_lt_lem_18]
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      have matrix_linear_eq_lem_9940 : -(sumDef_8 ℤ g * (k • J (Fin g) ℤ) * sumDef_8 ℤ g) = k • J (Fin g) ℤ := by
        rw [Matrix.mul_smul, Matrix.smul_mul, matrix_abs_lt_lem_18, smul_neg, neg_neg]
      rw [e1, ← matrix_linear_eq_lem_9940]
      exact matrix_eq_lem_980 (matrix_linear_prop_of_matrix_lem_262 hk' _ _)
  val := by
    obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := m.val
    refine ⟨conj κ, by simpa using hκ, fun N N' hN' hd y => ?_⟩
    have hs : ∀ w, σ w = conj (σ₀ (conj w)) := fun w => by
      rw [hc, Complex.conj_conj, Complex.conj_conj]
    have hy : y = sumDef_8 ℤ g *ᵥ (sumDef_8 ℤ g *ᵥ y) := by rw [mulVec_mulVec, core_arithmetic_lt_lem_512, one_mulVec]
    have hu : (sumDef_8 ℤ g * u N' * sumDef_8 ℤ g) *ᵥ y = sumDef_8 ℤ g *ᵥ (u N' *ᵥ (sumDef_8 ℤ g *ᵥ y)) := by
      rw [mulVec_mulVec, mulVec_mulVec]
    have l1 : (fun i => ((y i : ℤ) : ℚ) / (N : ℚ)) = IsMatrixLinearLePred (fun i => (((sumDef_8 ℤ g *ᵥ y) i : ℤ) : ℚ) / (N : ℚ)) := by
      conv_lhs => rw [hy]
      exact core_arithmetic_eq_lem_12484 N _
    rw [hu, core_arithmetic_eq_lem_12484, l1, matrix_eq_lem_468, hs, Complex.conj_conj, core_arithmetic_eq_lem_15176 N N' hN' hd, map_mul, matrix_eq_lem_468]

theorem matrix_eq_lem_990 {κ ι μ : Type} [Fintype ι] (n : ℕ+) (a : Matrix κ ι TorsionPoints.CoreArithmeticNs2548) (b : Matrix ι μ TorsionPoints.CoreArithmeticNs2548) :
    TorsionPoints.matrix_linear_exists_lem_470 n (a * b) = TorsionPoints.matrix_linear_exists_lem_470 n a * TorsionPoints.matrix_linear_exists_lem_470 n b := by
  ext i j; simp [TorsionPoints.matrix_linear_exists_lem_470, mul_apply]

theorem matrix_zmod_eq_lem_28 {κ ι : Type} (n : ℕ+) (a : Matrix κ ι ℤ) : TorsionPoints.matrix_linear_exists_lem_470 n (IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 a) = IsAbsPropPred2 (ZMod n) a := by
  ext i j; simp [TorsionPoints.matrix_linear_exists_lem_470, IsAbsPropPred2]

end TorsionPoints.P.CoreArithmeticNs2002

open Matrix ComplexConjugate TorsionPoints.P.CoreArithmeticNs2002 in
theorem TorsionPoints.P.core_arithmetic_eq_lem_20388 : TorsionPoints.IsMatrixLinearEqPred32 := by
  intro k ι _ _ L c hc hL
  obtain ⟨h, τ, E, φ, hh, hτ, hE, matrix_eq_zero_lem_168, hj, hm⟩ := hL
  refine ⟨h, -(τ.map conj), -E, fun i => φ i * sumDef_8 ℤ h, hh, core_arithmetic_mem_lem_148 hτ, by rw [transpose_neg, hE], ?_, ?_, ?_⟩
  · have e : ∀ i, (TorsionPoints.IsAbsPropPred2 ℚ (φ i * sumDef_8 ℤ h))ᵀ * -E * TorsionPoints.IsAbsPropPred2 ℚ (φ i * sumDef_8 ℤ h) =
        -(sumDef_8 ℚ h * ((TorsionPoints.IsAbsPropPred2 ℚ (φ i))ᵀ * E * TorsionPoints.IsAbsPropPred2 ℚ (φ i)) * sumDef_8 ℚ h) := by
      intro i; rw [TorsionPoints.matrix_eq_lem_372, core_arithmetic_lt_lem_540, transpose_mul, core_arithmetic_eq_lem_12968]
      simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_neg_distrib, ← Finset.sum_mul, ← Finset.mul_sum, matrix_eq_zero_lem_168,
      matrix_abs_lt_lem_18, neg_neg]
  · intro i
    dsimp only
    rw [show (L.IsPolynomialRingsExistsPred102 c).j = -L.j from rfl]
    rw [TorsionPoints.matrix_eq_lem_372, core_arithmetic_lt_lem_540, abs_lt_lem_446, neg_neg]
    have e := hj i
    calc TorsionPoints.IsAbsPropPred2 ℝ (φ i) * sumDef_8 ℝ h * (sumDef_8 ℝ h * MatrixLinearNs2372.artinGaloisDef_132 τ * sumDef_8 ℝ h)
        = -(TorsionPoints.IsAbsPropPred2 ℝ (φ i) * -MatrixLinearNs2372.artinGaloisDef_132 τ) * sumDef_8 ℝ h := by
          rw [Matrix.mul_neg, neg_neg]
          simp only [← Matrix.mul_assoc]
          rw [Matrix.mul_assoc (TorsionPoints.IsAbsPropPred2 ℝ (φ i)) (sumDef_8 ℝ h) (sumDef_8 ℝ h), core_arithmetic_lt_lem_512, Matrix.mul_one]
      _ = -L.j * (TorsionPoints.IsAbsPropPred2 ℝ (φ i) * sumDef_8 ℝ h) := by
          rw [e]; simp only [Matrix.neg_mul, Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, ⟨u', artin_galois_eq_lem_782, hrd⟩, hu⟩ := hm (c σ)
    refine ⟨TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 (sumDef_8 ℤ h) * u * TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 (sumDef_8 ℤ h), ⟨fun N => sumDef_8 ℤ h * u' N * sumDef_8 ℤ h, core_arithmetic_eq_lem_21050 (hc σ) artin_galois_eq_lem_782, ?_⟩, ?_⟩
    · intro N
      rw [matrix_eq_lem_990, matrix_eq_lem_990, matrix_zmod_eq_lem_28, hrd N]
      dsimp only
      rw [TorsionPoints.matrix_eq_lem_372, TorsionPoints.matrix_eq_lem_372]
    · intro i
      dsimp only
      rw [show (L.IsPolynomialRingsExistsPred102 c).ρ σ = L.ρ (c σ) from rfl]
      rw [TorsionPoints.matrix_eq_lem_372, core_arithmetic_lt_lem_540]
      simp only [← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (TorsionPoints.IsAbsPropPred2 TorsionPoints.CoreArithmeticNs2548 (φ i)) (sumDef_8 TorsionPoints.CoreArithmeticNs2548 h) (sumDef_8 TorsionPoints.CoreArithmeticNs2548 h), core_arithmetic_lt_lem_512, Matrix.mul_one, hu i]
