import Proofs.ComplexAnalytic.MixedShimuraNormMatrixDet

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.CoreArithmeticNs2366
open Matrix Complex PureShimura MixedShimura
open MatrixLinearNs2372 (artinGaloisDef_1040 AbelianHeightsNs14 ArtinGaloisNs1088 PolynomialRingsNs660 matrixDef_106)
open OptimalSubvarieties (matrix_linear_eq_lem_9940 low)
variable {g r : ℕ}

def η (g r : ℕ) : Fin (g + r) → ℤ := Fin.append (fun _ => 0) fun _ => 1
def ω (g r : ℕ) : artinGaloisDef_1040 (g + r) → ℤ := Sum.elim (η g r) fun i => -η g r i
theorem mvpolyPolyAbsDef_18 (i : Fin g) : η g r (Fin.castAdd r i) = 0 := Fin.append_left _ _ i
theorem core_arithmetic_eq_lem_13336 (j : Fin r) : η g r (Fin.natAdd g j) = 1 := Fin.append_right _ _ j
theorem core_arithmetic_eq_lem_18426 (i : Fin (g + r)) : ω g r (.inl i) = η g r i := rfl
theorem core_arithmetic_eq_zero_lem_940 (i : Fin (g + r)) : ω g r (.inr i) = -η g r i := rfl
theorem abs_eq_zero_lem_310 (i : artinGaloisDef_1040 g) : ω g r (matrix_linear_eq_lem_9940 g r (.inl i)) = 0 := by
  rcases i with i | i
  exacts [mvpolyPolyAbsDef_18 i, neg_eq_zero.2 (mvpolyPolyAbsDef_18 i)]
theorem core_arithmetic_eq_lem_11754 (j : Fin r) : ω g r (matrix_linear_eq_lem_9940 g r (.inr (.inl j))) = 1 := core_arithmetic_eq_lem_13336 j
theorem core_arithmetic_eq_lem_10590 (j : Fin r) : ω g r (matrix_linear_eq_lem_9940 g r (.inr (.inr j))) = -1 := congrArg Neg.neg (core_arithmetic_eq_lem_13336 j)
theorem sum_iff_lem_14 : -OptimalSubvarieties.IsConvexMeasureLtPred g r = diagonal fun a => (ω g r a : ℚ) := by
  ext a b
  obtain ⟨a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a
  obtain ⟨b, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective b
  rw [diagonal_apply]
  rcases a with a | a | a <;> rcases b with b | b | b <;> simp [OptimalSubvarieties.IsConvexMeasureLtPred, OptimalSubvarieties.linearRecurrenceDef, OptimalSubvarieties.core_arithmetic_eq_lem_17920, abs_eq_zero_lem_310, core_arithmetic_eq_lem_11754, core_arithmetic_eq_lem_10590, one_apply]
  split_ifs <;> simp

section
variable {K : Type} [Field K] {s t : K}
def complexAnalyticDef_2 (t : K) : AbelianHeightsNs14 (g + r) K := diagonal fun a => t ^ ω g r a
theorem core_arithmetic_eq_lem_22820 (h : s * t = 1) : (complexAnalyticDef_2 s : AbelianHeightsNs14 (g + r) K) * complexAnalyticDef_2 t = 1 := by
  simp only [complexAnalyticDef_2, diagonal_mul_diagonal, ← mul_zpow, h, _root_.one_zpow, diagonal_one]
def val_lt_lem_128 (t : K) : AbelianHeightsNs14 (g + r) K →ₗ[K] AbelianHeightsNs14 (g + r) K := LinearMap.mulLeftRight K (complexAnalyticDef_2 t, complexAnalyticDef_2 t⁻¹)
theorem core_arithmetic_eq_lem_9248 (A : AbelianHeightsNs14 (g + r) K) : val_lt_lem_128 t A = complexAnalyticDef_2 t * A * complexAnalyticDef_2 t⁻¹ := LinearMap.mulLeftRight_apply _ _ _
theorem matrix_eq_zero_lem_168 : (complexAnalyticDef_2 t : AbelianHeightsNs14 (g + r) K) * J _ K = J _ K * complexAnalyticDef_2 t⁻¹ := by
  ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [complexAnalyticDef_2, J, core_arithmetic_eq_lem_18426, core_arithmetic_eq_zero_lem_940, one_apply, e]
theorem polynomial_rings_le_of_mvpoly_poly_lem_152 (j : Fin r) : complexAnalyticDef_2 t *ᵥ low K g j = t • low K g j := funext fun a => by
  rw [complexAnalyticDef_2, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  by_cases e : a = .inl (Fin.natAdd g j)
  · rw [e, core_arithmetic_eq_lem_18426, core_arithmetic_eq_lem_13336, zpow_one]
  · rw [low, Pi.single_eq_of_ne e, mul_zero, mul_zero]
variable (h : t ≠ 0)
include h
theorem core_arithmetic_eq_lem_24244 (A : AbelianHeightsNs14 (g + r) K) (a b) : val_lt_lem_128 t A a b = t ^ (ω g r a - ω g r b) * A a b := by
  rw [core_arithmetic_eq_lem_9248, complexAnalyticDef_2, complexAnalyticDef_2, mul_diagonal, diagonal_mul, zpow_sub₀ h, _root_.inv_zpow, div_eq_mul_inv, mul_right_comm]
theorem matrix_eq_lem_942 (A C : AbelianHeightsNs14 (g + r) K) : val_lt_lem_128 t (A * C) = val_lt_lem_128 t A * val_lt_lem_128 t C := by
  simp only [core_arithmetic_eq_lem_9248, mul_assoc]
  rw [← mul_assoc (complexAnalyticDef_2 t⁻¹) (complexAnalyticDef_2 t), core_arithmetic_eq_lem_22820 (inv_mul_cancel₀ h), one_mul]
theorem artin_galois_mem_lem_802 (A : AbelianHeightsNs14 (g + r) K) : val_lt_lem_128 t⁻¹ (val_lt_lem_128 t A) = A := Matrix.ext fun a b => by
  rw [core_arithmetic_eq_lem_24244 (inv_ne_zero h), core_arithmetic_eq_lem_24244 h, ← mul_assoc, ← mul_zpow, inv_mul_cancel₀ h, _root_.one_zpow, one_mul]
end

theorem matrix_linear_eq_of_matrix_lem_4 {t : ℚ} (h : t ≠ 0) {A : AbelianHeightsNs14 (g + r) ℚ} (p : OptimalSubvarieties.IsTensorLiouvilleExistsPred10 A) : OptimalSubvarieties.IsTensorLiouvilleExistsPred10 (val_lt_lem_128 t A) := by
  obtain ⟨a, c, b⟩ := p
  refine ⟨?_, c, fun j => ?_⟩
  · have u : ∀ s : ℚ, (complexAnalyticDef_2 s : AbelianHeightsNs14 (g + r) ℚ)ᵀ = complexAnalyticDef_2 s := fun s => diagonal_transpose _
    have v := matrix_eq_zero_lem_168 (g := g) (r := r) (t := t⁻¹)
    have := congrArg (fun X => complexAnalyticDef_2 t⁻¹ * X * complexAnalyticDef_2 t⁻¹) a
    rw [inv_inv] at v
    simp only [mul_add, add_mul, mul_zero, zero_mul] at this
    rw [PolynomialRingsNs660, core_arithmetic_eq_lem_9248, transpose_mul, transpose_mul, u, u, ← this, mul_assoc, mul_assoc, matrix_eq_zero_lem_168, ← mul_assoc (J _ ℚ), ← mul_assoc (J _ ℚ), ← v]
    simp only [mul_assoc]
  · rw [core_arithmetic_eq_lem_9248, ← mulVec_mulVec, ← mulVec_mulVec, polynomial_rings_le_of_mvpoly_poly_lem_152, mulVec_smul, b, mulVec_smul, mulVec_smul, polynomial_rings_le_of_mvpoly_poly_lem_152, smul_comm c, inv_smul_smul₀ h]
theorem matrix_eq_lem_2062 {t : ℚ} (h : t ≠ 0) (A : AbelianHeightsNs14 (g + r) ℚ) : OptimalSubvarieties.toC (val_lt_lem_128 t A) = val_lt_lem_128 (t : ℂ) (OptimalSubvarieties.toC A) := Matrix.ext fun a b => by
  rw [core_arithmetic_eq_lem_24244 (Rat.cast_ne_zero.2 h), OptimalSubvarieties.toC, OptimalSubvarieties.toC, map_apply, map_apply, core_arithmetic_eq_lem_24244 h]
  push_cast
  rfl

section
variable {s t : ℂ} {T : ArtinGaloisNs1088 (g + r)}
def matrix_linear_eq_of_mvpoly_poly_lem_4 (t : ℂ) (T : ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 (g + r) := of fun i j => t ^ η g r i * T i j * t ^ η g r j
theorem polynomial_rings_eq_lem_7350 (h : s * t = 1) : matrix_linear_eq_of_mvpoly_poly_lem_4 s (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) = T := Matrix.ext fun i j => by
  have e : ∀ k : ℤ, s ^ k * t ^ k = 1 := fun k => by rw [← mul_zpow, h, _root_.one_zpow]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, of_apply]
  linear_combination (T i j * (s ^ η g r j * t ^ η g r j)) * e (η g r i) + T i j * e (η g r j)
theorem coreArithmeticDef_1216 (m : T ∈ OptimalSubvarieties.absDef_574 g r) : matrix_linear_eq_of_mvpoly_poly_lem_4 t T ∈ OptimalSubvarieties.absDef_574 g r := ⟨Matrix.ext fun i j => by
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_4, transpose_apply, of_apply, m.1.apply i j]
  ring, by
  rw [show (matrix_linear_eq_of_mvpoly_poly_lem_4 t T).submatrix (Fin.castAdd r) (Fin.castAdd r) = T.submatrix (Fin.castAdd r) (Fin.castAdd r) from
    Matrix.ext fun i j => by simp [matrix_linear_eq_of_mvpoly_poly_lem_4, mvpolyPolyAbsDef_18]]
  exact m.2⟩
variable (h : t ≠ 0)
include h
theorem artinGaloisDef_26 (a j) : matrixDef_106 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) a j = t ^ ω g r a * matrixDef_106 T a j * t ^ η g r j := by
  rcases a with i | i
  · rfl
  · by_cases e : i = j <;> simp [matrixDef_106, core_arithmetic_eq_zero_lem_940, one_apply, e, zpow_ne_zero _ h]
theorem core_arithmetic_eq_lem_4196 (u : star t = t) : OptimalSubvarieties.matrixLinearDef_1292 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) = val_lt_lem_128 t (OptimalSubvarieties.matrixLinearDef_1292 T) := by
  have f : OptimalSubvarieties.matrixLinearDef_1116 (matrix_linear_eq_of_mvpoly_poly_lem_4 t T) = complexAnalyticDef_2 t * OptimalSubvarieties.matrixLinearDef_1116 T * complexAnalyticDef_2 t := by
    ext a (j | j)
    · rw [complexAnalyticDef_2, mul_diagonal, diagonal_mul]
      exact artinGaloisDef_26 h a j
    · rw [complexAnalyticDef_2, mul_diagonal, diagonal_mul, core_arithmetic_eq_zero_lem_940]
      refine Fin.addCases (fun j => ?_) (fun j => ?_) j
      · simp only [OptimalSubvarieties.matrixLinearDef_1116, fromCols_apply_inr, of_apply, Fin.addCases_left]
        rw [artinGaloisDef_26 h, star_mul', star_mul', star_zpow₀, star_zpow₀, u, mvpolyPolyAbsDef_18, neg_zero]
      · have := congrFun (polynomial_rings_le_of_mvpoly_poly_lem_152 (g := g) (t := t) j) a
        rw [complexAnalyticDef_2, mulVec_diagonal] at this
        simp only [OptimalSubvarieties.matrixLinearDef_1116, fromCols_apply_inr, of_apply, Fin.addCases_right]
        rw [this, core_arithmetic_eq_lem_13336, Pi.smul_apply, smul_eq_mul, _root_.zpow_neg_one, mul_right_comm, mul_inv_cancel₀ h, one_mul]
  have c : (complexAnalyticDef_2 t : AbelianHeightsNs14 (g + r) ℂ) * fromBlocks (I • 1) 0 0 (-I • 1) = fromBlocks (I • 1) 0 0 (-I • 1) * complexAnalyticDef_2 t := by
    ext (i | i) (j | j) <;> by_cases e : i = j <;> simp [complexAnalyticDef_2, one_apply, e, mul_comm]
  have i := core_arithmetic_eq_lem_22820 (g := g) (r := r) (mul_inv_cancel₀ h)
  rw [OptimalSubvarieties.matrixLinearDef_1292, OptimalSubvarieties.matrixLinearDef_1292, f, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv i, core_arithmetic_eq_lem_9248, mul_assoc _ (complexAnalyticDef_2 t), c]
  simp only [mul_assoc]
  rw [← mul_assoc (complexAnalyticDef_2 t) (complexAnalyticDef_2 t⁻¹), i, one_mul]
end

variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲) {t : ℚ} (h : t ≠ 0)
include h in
theorem mvpoly_poly_eq_zero_of_prime_val_lem {k : ℕ} {x : IsPolynomialRingsEqPred490 n ℚ} (m : x ∈ matrixLinearDef_1292 D.L D.w ℚ k) : val_lt_lem_128 t (e.ρ x) = e.ρ (t ^ k • x) := Matrix.ext fun a b => by
  have q := (e.matrix_linear_le_of_matrix_lem_2 D.w).2.2 x
  rw [show ad D.L ℚ D.w *ᵥ x = _ from m, map_smul, e.inj.2.2.1, sum_iff_lem_14] at q
  replace q := congrFun (congrFun q a) b
  rw [Matrix.sub_apply, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul] at q
  rw [core_arithmetic_eq_lem_24244 h, map_smul, Matrix.smul_apply, smul_eq_mul]
  by_cases z : e.ρ x a b = 0
  · rw [z, mul_zero, mul_zero]
  · rw [show ω g r a - ω g r b = k from Int.cast_injective (α := ℚ) (mul_right_cancel₀ z (by push_cast; linear_combination -q)),
      zpow_natCast]
def submodule_eq_lem_242 (i : t⁻¹.den = 1) : CoreArithmeticNs40 D μ₀ r B 𝔲 where
  ρ := val_lt_lem_128 t ∘ₗ e.ρ
  α := e.α
  σ μ := (matrix_linear_eq_of_mvpoly_poly_lem_4 t (e.σ μ).1, (e.σ μ).2)
  IsMatrixSumEqPred2 := ⟨e.IsMatrixSumEqPred2.1, fun A => (e.IsMatrixSumEqPred2.2 A).trans ⟨fun ⟨x, m, q⟩ => have m' := D.u.smul_mem (t ^ 2)⁻¹ m
    ⟨_, m', q.trans (((mvpoly_poly_eq_zero_of_prime_val_lem e h (D.low m')).trans (by rw [smul_inv_smul₀ (pow_ne_zero 2 h)])).symm)⟩,
    fun ⟨x, m, q⟩ => ⟨_, D.u.smul_mem (t ^ 2) m, q.trans (mvpoly_poly_eq_zero_of_prime_val_lem e h (D.low m))⟩⟩⟩
  matrix_linear_le_of_matrix_lem_2 x := ⟨matrix_linear_eq_of_matrix_lem_4 h (e.matrix_linear_le_of_matrix_lem_2 x).1, (e.matrix_linear_le_of_matrix_lem_2 x).2.1, fun y => by
    simp only [LinearMap.comp_apply]
    rw [(e.matrix_linear_le_of_matrix_lem_2 x).2.2, map_sub, matrix_eq_lem_942 h, matrix_eq_lem_942 h]⟩
  inj := ⟨e.inj.1, fun x p => e.inj.2.1 x (by rw [← artin_galois_mem_lem_802 h (e.ρ x), show val_lt_lem_128 t (e.ρ x) = 0 from p, map_zero]), by
    rw [LinearMap.comp_apply, e.inj.2.2.1, sum_iff_lem_14]
    ext a b
    rw [core_arithmetic_eq_lem_24244 h]
    by_cases z : a = b <;> simp [z], e.inj.2.2.2⟩
  pt μ x := by
    have h' : (t : ℂ) ≠ 0 := Rat.cast_ne_zero.2 h
    have k : val_lt_lem_128 (t : ℂ) ((2 * I) • ∑ i, μ i • OptimalSubvarieties.toC (e.ρ (Pi.single i 1))) =
        (2 * I) • ∑ i, μ i • OptimalSubvarieties.toC ((val_lt_lem_128 t ∘ₗ e.ρ) (Pi.single i 1)) := by
      simp only [map_smul, map_sum, LinearMap.comp_apply, matrix_eq_lem_2062 h]
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨a, b, c⟩ := (e.pt μ _).1 ⟨m, rfl⟩
      exact ⟨⟨coreArithmeticDef_1216 a.1, a.2⟩, b, (core_arithmetic_eq_lem_4196 h' (star_ratCast t)).trans ((congrArg _ c).trans k)⟩
    · rintro ⟨a, b, c⟩
      obtain ⟨m, q⟩ := (e.pt μ (matrix_linear_eq_of_mvpoly_poly_lem_4 (t : ℂ)⁻¹ x.1, x.2)).2 ⟨⟨coreArithmeticDef_1216 a.1, a.2⟩, b,
        (core_arithmetic_eq_lem_4196 (inv_ne_zero h') (by rw [star_inv₀, star_ratCast])).trans (by rw [c, ← k, artin_galois_mem_lem_802 h'])⟩
      exact ⟨m, by rw [← q]; exact Prod.ext (polynomial_rings_eq_lem_7350 (mul_inv_cancel₀ h')).symm rfl⟩
  col := ((MulAction.bijective₀ (α := artinGaloisDef_1040 g → ℚ) h).bijOn_univ.comp e.col).congr fun v _ => funext fun i => by
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, LinearMap.comp_apply, core_arithmetic_eq_lem_24244 h, abs_eq_zero_lem_310, core_arithmetic_eq_lem_10590, Finset.mul_sum]
    simp
  polynomial_rings_ne_zero_of_matrix_abs_lem s m p j := by
    have := e.polynomial_rings_ne_zero_of_matrix_abs_lem (t ^ 2 • s) (show _ *ᵥ _ = _ by rw [mulVec_smul, show _ *ᵥ s = _ from m, smul_comm]) (fun a b => mvpoly_poly_eq_zero_of_prime_val_lem e h m ▸ p a b) j
    rw [show s j = ((t⁻¹.num ^ 2 * ((t ^ 2 • s) j).num : ℤ) : ℚ) by
      push_cast
      rw [(Rat.den_eq_one_iff _).1 i, (Rat.den_eq_one_iff _).1 this, Pi.smul_apply, smul_eq_mul]
      field_simp]
    exact Rat.den_intCast _

end MixedShimuraBounds.Q.CoreArithmeticNs2366
