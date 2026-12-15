import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Star
import Mathlib.Topology.Separation.CompletelyRegular
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearEq

section

section
open ExplicitBounds.PolynomialRingsNs24
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure PolynomialRingsNs1338 (E : ℚ → k) (θ : WittSubspaceStruct296 n → k) : Prop where
  matrixDef_210 : ArtinGaloisNs1016 2 E θ
  norm_sum_exists_of_card_lem : ∀ a : Fin 4 → WittSubspaceStruct296 n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : CoreArithmeticStruct10 n 2, E (wittSubspaceDef_194 (wittSubspaceDef_624 b) (∑ j, a j)) * ∏ i,
      θ (a i + wittSubspaceDef_624 b)

def CombinatoricsGraphNs654 (a : WittSubspaceStruct296 n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ submoduleMatrixPrimeDef n

def IsCombinatoricsGraphExistsPred44 (θ : WittSubspaceStruct296 n → k) : Prop :=
  ∀ a, CombinatoricsGraphNs654 a → ∃ b, 2 • b ∈ submoduleMatrixPrimeDef n ∧ θ (a + b) ≠ 0

def IsCombinatoricsGraphExistsPred14 (P : CoreArithmeticStruct10 n r → Prop) : Prop :=
  ∀ b : CoreArithmeticStruct10 n r, ∃ b', 4 • (wittSubspaceDef_624 b' - wittSubspaceDef_624 b) ∈ submoduleMatrixPrimeDef n ∧
  P b'

def IsMatrixPrimeExistsPred8 {R : Type} [CommRing R] (e : R →+* ℂ) (y : CoreArithmeticStruct10 n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ ComplexAnalyticNs12 Ω ∧ ∀ b,
    matrixDef_518 Ω (wittSubspaceDef_998 (wittSubspaceDef_624 b)) = c * e (y b)

def IsPrimePropPred2 {p : ℕ} [Fact p.Prime] (ε : artinGaloisDef_782 →+* PadicAlgCl p) (y : CoreArithmeticStruct10 n r →
    artinGaloisDef_782) : Prop :=
  IsCombinatoricsGraphExistsPred14 fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

section
variable {l : ℕ} (m : Fin l → CoreArithmeticStruct10 (Fin g) r) (f : Fin l → Fin g → ℤ)

def sumDef_488 (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def sumDef_2 (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with sumDef_488 m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def IsSumProdEqZeroPred (ζ : k) (D : ℕ) (N : ℕ∞) (y : CoreArithmeticStruct10 (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → CoreArithmeticStruct10 (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * sumDef_2 m ζ M = 0) → ∑ m, x m * ∏ j,
      y (m j) = 0

def IsMatrixExistsPred2 (g r : ℕ) : CoreArithmeticStruct10 (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : WittSubspaceStruct296 n → k} {a a' b b' : WittSubspaceStruct296 n}

theorem combinatorics_graph_exists_lem_390 (E : ℚ →
    k) {β : WittSubspaceStruct296 n} (h : 4 • β ∈ submoduleMatrixPrimeDef n) : ∃ (i : CoreArithmeticStruct10 n 4) (t : ℚ),
    ∀ θ, ArtinGaloisNs1016 2 E θ → ∀ A, matrixLinearDef_910 E θ A β = E t * matrixLinearDef_910 E θ A
      (wittSubspaceDef_624 i) := by
  obtain ⟨z, hz⟩ := matrix_linear_iff_lem_1168.1 h
  obtain ⟨i, hl, -⟩ := matrix_linear_mem_lem_2218 four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = wittSubspaceDef_624 i + l := ⟨β - wittSubspaceDef_624 i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + wittSubspaceDef_194 (wittSubspaceDef_624 i) l, fun θ h A => ?_⟩
  rw [matrixLinearDef_910, matrixLinearDef_910, ← add_assoc, h.convex_measure_exists_lem_240 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [matrix_linear_eq_lem_10550, map_add, LinearMap.add_apply, matrix_linear_eq_lem_3696 l A]
  congr 2
  ring

theorem combinatorics_graph_mem_lem_298 {β : WittSubspaceStruct296 n} (h : 2 • β ∈ submoduleMatrixPrimeDef n) :
    4 • β ∈ submoduleMatrixPrimeDef n := matrix_linear_mem_lem_1838 h

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : WittSubspaceStruct296 n →
    k}
  {u u' φ : AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {m m' q : ℕ}
variable (h : PolynomialRingsNs1338 E θ) (t : (2 : k) ≠ 0) (s : IsWittSubspaceExistsPred124 2 θ)
include h
include s

theorem combinatorics_graph_exists_lem_188 (a : WittSubspaceStruct296 n) : ∃ i, wittSubspaceDef_944 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := combinatorics_graph_exists_lem_390 E (combinatorics_graph_mem_lem_298 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.matrixDef_210 (4 • a)).symm.trans_ne
    (mul_ne_zero (sum_prod_ne_zero_lem_4 h.matrixDef_210 _) o))⟩

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : WittSubspaceStruct296 n → k} {a a' b b' : WittSubspaceStruct296 n}

theorem CombinatoricsGraphNs654.mvpoly_poly_eq_lem_14 (h : CombinatoricsGraphNs654 a) : CombinatoricsGraphNs654 (-a) :=
  h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422

end

end

end

section

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def matrixDef_330 (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : CoreArithmeticStruct10 (Fin g) r) : ℂ :=
  matrixDef_518 Ω (wittSubspaceDef_998 (wittSubspaceDef_624 b))

def IsAbsExistsPred338 (g r : ℕ) : Set (CoreArithmeticStruct10 (Fin g) r → ℂ) :=
  {y | ∃ (Ω : _) (c : ℂ), ComplexAnalyticNs12 Ω ∧ c ≠ 0 ∧ y = c • matrixDef_330 r Ω}

structure MatrixLinearNs2884 (M : End ℂ (CoreArithmeticStruct10 (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (CoreArithmeticStruct10 (Fin g) r)) (ε : CoreArithmeticStruct10 (Fin g) r → ℂ),
    (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (wittSubspaceDef_624 b' - wittSubspaceDef_624 b) ∈ submoduleMatrixPrimeDef _ →
      4 • (wittSubspaceDef_624 (π b') - wittSubspaceDef_624 (π b)) ∈ submoduleMatrixPrimeDef _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ IsAbsExistsPred338 g r, M y ∈ IsAbsExistsPred338 g r

def IsMatrixMatrixLePred4 (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  ComplexAnalyticNs12 Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def MatrixLinearNs64 (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  IsMatrixMatrixLePred4 (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def TorusFourierNs18 (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, ComplexAnalyticNs12 Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = wittSubspaceDef_304 (t / r ^ 2) ^ N * φ (wittSubspaceDef_304 (t / r ^ 2))

abbrev PolynomialRingsNs42 (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def matrixDef_682 (u : PolynomialRingsNs42 g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def mvpolyPolyDef_974 (r : ℕ) (u : PolynomialRingsNs42 g) : CoreArithmeticStruct10 (Fin g) r → ℂ :=
  Complex.exp u.1 • matrixDef_330 r (matrixDef_682 u)

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem has_sum_prod_eq_lem_2 {α : Type} {l : ℕ} {a : Fin l → α → ℝ} {s : Fin l → ℝ} (h : ∀ j,
    HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    have e : ((fun f : Fin (l + 1) → α => ∏ j, a j (f j)) ∘ Fin.consEquiv fun _ => α) =
        fun p => a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j) := funext fun p => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact this

theorem has_sum_eq_lem_34 (K : ℕ) (c : ℤ) :
    HasSum (fun k : ℤ => 3 * ((K : ℝ) / (K + 1)) ^ (k + c).natAbs) (3 * (2 * K + 1)) := by
  have k₀ : (0 : ℝ) < K + 1 := by positivity
  have a := hasSum_geometric_of_lt_one (r := (K : ℝ) / (K + 1)) (by positivity) (by
    rw [div_lt_one k₀]; linarith)
  have b : HasSum (fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      ((1 - (K : ℝ) / (K + 1))⁻¹ + (1 - (K : ℝ) / (K + 1))⁻¹ * (K / (K + 1))) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      (by simpa only [Int.natAbs_natCast] using a) (by
      have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [e, pow_succ] using a.mul_right ((K : ℝ) / (K + 1)))
  refine HasSum.mul_left _ ?_
  have e : (1 - (K : ℝ) / (K + 1))⁻¹ = K + 1 := by
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ k₀.ne', show (K : ℝ) + 1 + K = 2 * K + 1 by ring] at b
  have := (Equiv.addRight c).hasSum_iff.2 b
  simpa only [Function.comp_def, Equiv.coe_addRight] using this

theorem exp_le_lem_330 {K : ℕ} (z : K ≠ 0) (k : ℤ) (a : ℝ) :
    Real.exp (-((k + a) * (k + a) / K)) ≤ 3 * ((K : ℝ) / (K + 1)) ^ (k + round a).natAbs := by
  have k₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have k₀ : (0 : ℝ) < K := by linarith
  have b : Real.exp (-(1 / K)) ≤ (K : ℝ) / (K + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have c : (((k + round a).natAbs : ℕ) : ℝ) - 1 ≤ (k + a) * (k + a) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, ← abs_mul_abs_self (k + a)]
    have u := abs_sub_round a
    have v := abs_sub (k + a) (a - round a)
    rw [show k + a - (a - round a) = (k : ℝ) + round a by ring] at v
    nlinarith [sq_nonneg (|k + a| - 1 / 2)]
  generalize (k + round a).natAbs = N at c ⊢
  calc _ ≤ Real.exp (1 + N * -(1 / K)) := by
        rw [Real.exp_le_exp]
        have := div_le_div_of_nonneg_right c k₀.le
        have d : 1 / (K : ℝ) ≤ 1 := by rwa [div_le_one k₀]
        rw [sub_div] at this
        rw [mul_neg, mul_one_div]
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        gcongr
        exact Real.exp_one_lt_three.le

theorem exp_norm_le_lem_100 {K : ℕ} (h : IsMatrixMatrixLePred4 K Ω) (a : MatrixStruct42 (Fin g))
    {μ : ℝ} (m : ∀ l : Fin g → ℤ,
    μ ≤ ((fun i => (l i : ℝ)) + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ ((fun i => (l i : ℝ)) + a.1)) :
    ‖matrixDef_518 Ω a‖ ≤ Real.exp (-μ) * (8 * K + 8) ^ g := by
  have z : Fin g → K ≠ 0 := fun i e => by
    have := h.2 (Pi.single i 1)
    simp [e] at this
    linarith
  rw [matrixDef_518, matrixSumMatrixDef_28, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((has_sum_prod_eq_lem_2 fun j =>
    has_sum_eq_lem_34 K (round (a.1 j))).mul_left (Real.exp (-μ)))
    fun l => ?_).trans ?_
  · set x : Fin g → ℝ := fun i => l i with hx
    have e : (fun i => (l i : ℂ)) = matrixDef_856 x := by funext i; simp [matrixDef_856, hx]
    have e₂ : (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a + matrixDef_856 x ⬝ᵥ
      (Ω *ᵥ matrixDef_856 x + 2 • matrixDef_640 Ω a)).im =
        (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      rw [← matrix_linear_eq_lem_6370, ← matrix_linear_eq_lem_6356, matrix_linear_eq_lem_12696]
      simp only [matrixDef_640, two_smul, mulVec_add, dotProduct_add, add_dotProduct,
        matrix_linear_eq_of_matrix_lem_204 h.1.1 (matrixDef_856 a.1) (matrixDef_856 x),
        matrix_linear_eq_lem_8152, Complex.add_im, Complex.ofReal_im]
      ring
    rw [e, ← matrix_linear_eq_lem_13108, diff_exp_norm_eq_lem, e₂]
    have m₁ := m l
    rw [← hx] at m₁
    have m₂ := h.2 (x + a.1)
    have m₃ : 0 ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      simpa using h.1.2.posSemidef.dotProduct_mulVec_nonneg (x + a.1)
    have m₄ : (x + a.1) ⬝ᵥ (x + a.1) / K ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) :=
      div_le_of_le_mul₀ (by positivity) m₃ (by rwa [mul_comm])
    calc _ ≤ Real.exp (-μ + -((x + a.1) ⬝ᵥ (x + a.1) / K)) := by
          rw [Real.exp_le_exp]
          nlinarith [Real.two_le_pi]
      _ ≤ _ := by
          rw [Real.exp_add, dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
          gcongr with i
          exact exp_le_lem_330 (z i) (l i) (a.1 i)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    linarith [K.cast_nonneg (α := ℝ)]

theorem norm_le_lem_136 {K : ℕ} (h : IsMatrixMatrixLePred4 K Ω) :
    ‖matrixDef_330 r Ω‖ ≤ (8 * K + 8) ^ g := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simpa [matrixDef_330] using exp_norm_le_lem_100 h (wittSubspaceDef_998 (wittSubspaceDef_624 b))
    (μ := 0) fun l => h.1.2.posSemidef.dotProduct_mulVec_nonneg _

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def matrixDetDef_56 (l : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℝ :=
  .of fun i j => 2 * (l i j : ℝ) + if j = i then 1 else 0

theorem matrix_det_eq_lem_126 (l : Fin g → Fin g → ℤ) : IsUnit (matrixDetDef_56 l).det := by
  let Z : Matrix (Fin g) (Fin g) ℤ := .of fun i j => 2 * l i j + if j = i then 1 else 0
  have h1 : matrixDetDef_56 l = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [matrixDetDef_56, Z]
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix Z = 1 := by
    ext i j
    have : (2 : ZMod 2) = 0 := rfl
    simp [Z, Matrix.one_apply, this, eq_comm]
  have h3 : Z.det ≠ 0 := by
    intro h
    have := (Int.castRingHom (ZMod 2)).map_det Z
    rw [h2, h] at this
    simp at this
  rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero]
  simpa using h3

theorem abs_sum_le_of_matrix_lem_26 {Y : Matrix (Fin g) (Fin g) ℝ} (s : Y.IsSymm) (p : ∀ x,
    0 ≤ x ⬝ᵥ Y *ᵥ x) {u v : Fin g → ℝ} {B : ℝ}
    (hu : u ⬝ᵥ Y *ᵥ u ≤ B) (core_arithmetic_eq_lem_15176 : v ⬝ᵥ Y *ᵥ v ≤ B) : |u ⬝ᵥ Y *ᵥ v| ≤ B := by
  have c : v ⬝ᵥ Y *ᵥ u = u ⬝ᵥ Y *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  have a := p (u + v)
  have b := p (u - v)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    c] at a b
  rw [abs_le]
  constructor <;> linarith

theorem combinatorics_graph_le_lem_2196 (s : ComplexAnalyticNs12 Ω) : (Ω.map Complex.im).IsSymm := s.1.map _

theorem combinatorics_graph_le_lem_1234 (s : ComplexAnalyticNs12 Ω) (x : Fin g → ℝ) :
    0 ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x := by
  simpa using s.2.posSemidef.dotProduct_mulVec_nonneg x

theorem matrix_abs_exists_lem_6 (g K : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ Ω : Matrix (Fin g) (Fin g) ℂ, IsMatrixMatrixLePred4 K Ω →
    (∀ i, ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ B) → ∀ i j, |(Ω i j).im| ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * B)
  let S : Finset (Fin g → Fin g → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let f : (Fin g → Fin g → ℤ) × Fin g × Fin g → ℝ := fun p =>
    ∑ b, (∑ a, |(matrixDetDef_56 p.1)⁻¹ p.2.1 a| * B) * |(matrixDetDef_56 p.1)⁻¹ p.2.2 b|
  obtain ⟨C, hC⟩ := ((S ×ˢ Finset.univ).finite_toSet.image f).bddAbove
  refine ⟨C, fun Ω h H i j => ?_⟩
  choose l hl using H
  have hl' : ∀ i, matrixDetDef_56 l i ⬝ᵥ Ω.map Complex.im *ᵥ matrixDetDef_56 l i ≤ B := hl
  have hS : l ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a b
    have h1 := (h.2 (matrixDetDef_56 l a)).trans (mul_le_mul_of_nonneg_left (hl' a) (Nat.cast_nonneg K))
    have h2 : matrixDetDef_56 l a b * matrixDetDef_56 l a b ≤ matrixDetDef_56 l a ⬝ᵥ matrixDetDef_56 l a :=
      Finset.single_le_sum (f := fun b => matrixDetDef_56 l a b * matrixDetDef_56 l a b) (fun _ _ =>
        mul_self_nonneg _)
        (Finset.mem_univ b)
    have h3 : matrixDetDef_56 l a b * matrixDetDef_56 l a b ≤ N := h2.trans (h1.trans hN)
    simp only [matrixDetDef_56, of_apply] at h3
    split_ifs at h3
    · have : (2 * l a b + 1) * (2 * l a b + 1) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
    · have : (2 * l a b + 0) * (2 * l a b + 0) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
  refine le_trans ?_ (hC ⟨(l, i, j), by simp [hS], rfl⟩)
  set Y := Ω.map Complex.im with hY
  have e : Y = (matrixDetDef_56 l)⁻¹ * (matrixDetDef_56 l * Y * (matrixDetDef_56 l)ᵀ) * ((matrixDetDef_56 l)⁻¹)ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ (matrix_det_eq_lem_126 l),
      Matrix.one_mul, Matrix.mul_assoc,
      ← transpose_mul, nonsing_inv_mul _ (matrix_det_eq_lem_126 l), transpose_one, Matrix.mul_one]
  have q : ∀ a b, |(matrixDetDef_56 l * Y * (matrixDetDef_56 l)ᵀ) a b| ≤ B := fun a b => by
    have : (matrixDetDef_56 l * Y * (matrixDetDef_56 l)ᵀ) a b = matrixDetDef_56 l a ⬝ᵥ Y *ᵥ matrixDetDef_56 l b := by
      rw [Matrix.mul_assoc]; rfl
    rw [this]
    exact abs_sum_le_of_matrix_lem_26 (combinatorics_graph_le_lem_2196 h.1) (combinatorics_graph_le_lem_1234 h.1) (hl' a)
      (hl' b)
  have : (Ω i j).im = Y i j := rfl
  rw [this, e, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, transpose_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (q a b) (abs_nonneg _)

theorem combinatorics_graph_le_of_exp_norm_lem (d : 8 ∣ r) (z : r ≠ 0) {K : ℕ}
    (h : IsMatrixMatrixLePred4 K Ω) {η μ : ℝ}
    (m : Real.exp (-μ) * (8 * K + 8) ^ g < η) (k : IsCombinatoricsGraphExistsPred14 fun b =>
      η ≤ ‖matrixDef_330 r Ω b‖) (i : Fin g) :
    ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ 64 * μ := by
  obtain ⟨t, rfl⟩ := d
  have t0 : 0 < t := by omega
  obtain ⟨b, hb, hη⟩ :=
    k (fun j => if j = i then ⟨t, by omega⟩ else ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
  have h1 : ∀ j, ∃ n : ℤ, 8 * (wittSubspaceDef_998 (wittSubspaceDef_624 b)).1 j = 2 *
    (n : ℝ) + if j = i then 1 else 0 := fun j => by
    obtain ⟨n, hn⟩ := hb.1 j (Set.mem_univ _)
    refine ⟨n, ?_⟩
    have artin_galois_eq_lem_1714 : (t : ℚ) ≠ 0 := by positivity
    have : 8 * (wittSubspaceDef_624 b).1 j = 2 * (n : ℚ) + if j = i then 1 else 0 := by
      simp only [zsmul_eq_mul, mul_one, Prod.smul_fst, Prod.fst_sub, Pi.smul_apply,
        Pi.sub_apply] at hn
      rw [hn]
      generalize (wittSubspaceDef_624 b).1 j = x
      simp only [wittSubspaceDef_624]
      split_ifs
      · simp; field_simp; ring
      · simp; ring
    have h2 := congrArg (Rat.cast : ℚ → ℝ) this
    simp only [wittSubspaceDef_998]
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  choose n hn using h1
  by_contra H
  push Not at H
  refine absurd (hη.trans (exp_norm_le_lem_100 h (wittSubspaceDef_998 (wittSubspaceDef_624 b))
    (μ := μ) fun l => ?_)) (not_le.2 m)
  have := (H fun j => 4 * l j + n j).le
  have e : (fun j => 2 * ((4 * l j + n j : ℤ) : ℝ) + if j = i then 1 else 0) =
      (8 : ℝ) • ((fun i => (l i : ℝ)) + (wittSubspaceDef_998 (wittSubspaceDef_624 b)).1) := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, hn]
    push_cast
    ring
  rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  linarith

theorem compact_matrix_norm_le_lem (g : ℕ) (d : 8 ∣ r) (z : r ≠ 0) {η : ℝ} (e : 0 < η) :
    ∃ C : Set (Matrix (Fin g) (Fin g) ℂ),
    IsCompact C ∧ (∀ Ω ∈ C, ComplexAnalyticNs12 Ω) ∧ ∀ Ω, MatrixLinearNs64 Ω → (IsCombinatoricsGraphExistsPred14 fun b =>
      η ≤ ‖matrixDef_330 r Ω b‖) → Ω ∈ C := by
  set K := 2 * (g + 1) ^ g
  obtain ⟨μ, m⟩ : ∃ μ : ℝ, Real.exp (-μ) * (8 * K + 8) ^ g < η := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((8 * K + 8 : ℝ) ^ g)).eventually
      (gt_mem_nhds (by simpa using e))
    exact this.exists
  obtain ⟨C, hC⟩ := matrix_abs_exists_lem_6 g K (64 * μ)
  refine ⟨{Ω | (∀ i j, Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)) ∧ Ωᵀ = Ω ∧
    ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}, ?_, ?_, ?_⟩
  · have c : IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | ∀ i j,
      Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)} :=
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
        isCompact_closedBall (0 : ℂ) (1 + C)
    refine c.inter_right (IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_)
    have : IsClosed (⋂ x : Fin g → ℝ,
        {Ω : Matrix (Fin g) (Fin g) ℂ | x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}) :=
      isClosed_iInter fun x => isClosed_le continuous_const (by
        simp only [dotProduct, mulVec, map_apply]
        fun_prop)
    rw [← Set.ofPred_forall] at this
    exact this
  · rintro Ω ⟨-, s, p⟩
    have s' : Ω.IsSymm := s
    refine ⟨s', Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact s'.map _
    · have h1 : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hx
      simp only [star_trivial]
      exact pos_of_mul_pos_left (h1.trans_le ((p x).trans_eq (mul_comm _ _))) (Nat.cast_nonneg K)
  · intro Ω h k
    refine ⟨fun i j => ?_, h.1.1.1, h.1.2⟩
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (h.2 i j) (hC Ω h.1 (combinatorics_graph_le_of_exp_norm_lem d z h.1 m k) i j))

end ExplicitBounds.TorusFourierNs22.ArtinGaloisNs1422.Cone

end

end

end
