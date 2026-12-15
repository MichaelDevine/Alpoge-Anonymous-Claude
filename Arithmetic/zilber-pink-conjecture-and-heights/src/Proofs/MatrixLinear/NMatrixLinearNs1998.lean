import Proofs.MatrixLinear.ProjectiveVarietiesSchemesCurvesNs32
import Proofs.CombinatoricsGraph.ArtinGaloisNs1354LogHeightEq
import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.CoreArithmetic.MixedShimuraBoundsAbsLe1170
import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.ProjectiveVarieties.N
open Matrix Complex PureShimura PureShimura.L MixedShimura.S AddSubgroup Kronecker
open MatrixLinearNs2372 (artinGaloisDef_1040 PolynomialRingsNs660 AbelianHeightsNs14 artinGaloisDef_132 combinatoricsGraphDef_32 IsMultiplicativeSpectrumPoint)
open OptimalSubvarieties (linearRecurrenceDef matrixLinearDef_962 core_arithmetic_eq_lem_17920 matrix_linear_eq_lem_9940 MatrixLinearNs2262 MatrixLinearNs1734 tau_2 matrixMatrixDef_14 MatrixLinearNs1276 IsMatrixLinearMemPred2)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
open PureShimuraBounds (AbelianHeightsNs252)
open PureShimuraBounds.B (CombinatoricsGraphNs332 MatrixLinearNs206)

class MatrixLinearNs1998 (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def MatrixLinearNs466 {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, AbelianHeightsNs252 (E ν Ω) (A x y)
def CoreArithmeticNs1946 (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [abs_lt_lem_418 : Fact (ContainsSpecialLinear Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem CoreArithmeticNs1946.mono (h : CoreArithmeticNs1946 ν Ω P) (l : ν ≤ ν' := by omega) : CoreArithmeticNs1946 ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l Ω)).trans e)
theorem CoreArithmeticNs1946.ex (h : CoreArithmeticNs1946 ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (Le.core_arithmetic_eq_lem_178 (.coreArithmeticDef_56 le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem matrix_linear_lt_lem_232 (h : CoreArithmeticNs1946 ν Ω P) (h' : CoreArithmeticNs1946 ν Ω Q) : CoreArithmeticNs1946 ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem matrix_linear_le_lem_1470 (h : CoreArithmeticNs1946 ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : CoreArithmeticNs1946 ν Ω Q := fun M o e => i M o (h M o e)
theorem matrix_linear_le_lem_980 {P : a → ℕ → Prop} (h : ∀ i, CoreArithmeticNs1946 ν Ω (P i)) : CoreArithmeticNs1946 ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem polynomial_rings_le_lem_14 : 2 ≤ E ν Ω := le_trans (by norm_num) (abs_lt_lem_418.1.E ν)
namespace MatrixLinearNs466
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem artinGaloisDef_8 (h : MatrixLinearNs466 ν Ω A) : MatrixLinearNs206 0 (E ν Ω) A := fun x y => .coreArithmeticDef_56 (h x y) le_rfl
theorem mono (h : MatrixLinearNs466 ν Ω A) (l : ν ≤ ν' := by omega) : MatrixLinearNs466 ν' Ω A := fun x y => PureShimuraBounds.B.artin_galois_le_lem_3564 (h x y) (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 l Ω)
theorem mvpoly_poly_eq_lem_4 (h : MatrixLinearNs466 ν Ω A) : MatrixLinearNs466 ν Ω Aᵀ := fun x y => h y x
theorem mvpoly_poly_eq_lem_14 (h : MatrixLinearNs466 ν Ω A) : MatrixLinearNs466 ν Ω (-A) := fun x y => (h.artinGaloisDef_8 x y).mvpoly_poly_eq_lem_14.core_arithmetic_eq_zero_lem_8 (abs_lt_lem_418.1.E ν)
theorem mvpoly_poly_eq_lem_20 : MatrixLinearNs466 ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans polynomial_rings_le_lem_14⟩
theorem mvpoly_poly_eq_lem [DecidableEq a] : MatrixLinearNs466 ν Ω (1 : Matrix a a ℚ) := fun x y => (MatrixLinearNs206.mvpoly_poly_eq_lem (j := 0) x y).core_arithmetic_eq_zero_lem_8 (abs_lt_lem_418.1.E ν)
theorem add (h : MatrixLinearNs466 ν Ω A) (h' : MatrixLinearNs466 ν Ω A') : MatrixLinearNs466 (ν + 1) Ω (A + A') := fun x y => (h.artinGaloisDef_8.add h'.artinGaloisDef_8 x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem core_arithmetic_prop_lem_12 (h : MatrixLinearNs466 ν Ω A) (h' : MatrixLinearNs466 ν Ω A') : MatrixLinearNs466 (ν + 1) Ω (A - A') := fun x y => (h.artinGaloisDef_8.core_arithmetic_prop_lem_12 h'.artinGaloisDef_8 x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem smul (h : AbelianHeightsNs252 (E ν Ω) q) (h' : MatrixLinearNs466 ν Ω A) : MatrixLinearNs466 (ν + 1) Ω (q • A) := fun x y => (MatrixLinearNs206.smul (.coreArithmeticDef_56 h le_rfl) h'.artinGaloisDef_8 x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem tensorKronecker {C : Matrix c d ℚ} (h : MatrixLinearNs466 ν Ω A) (h' : MatrixLinearNs466 ν Ω C) : MatrixLinearNs466 (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.artinGaloisDef_8 x.1 y.1).mul (h'.artinGaloisDef_8 x.2 y.2)).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem core_arithmetic_eq_lem_17920 {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : MatrixLinearNs466 ν Ω A) (h' : MatrixLinearNs466 ν Ω B) (k : MatrixLinearNs466 ν Ω C) (k' : MatrixLinearNs466 ν Ω Y) :
    MatrixLinearNs466 ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem polynomial_rings_eq_lem_4394 {C : Matrix c b ℚ} (h : MatrixLinearNs466 ν Ω A) (k : MatrixLinearNs466 ν Ω C) : MatrixLinearNs466 ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem polynomialRingsDef_988 {g : ℕ} : MatrixLinearNs466 ν Ω (-J (Fin g) ℚ) := mvpoly_poly_eq_lem_14 (core_arithmetic_eq_lem_17920 mvpoly_poly_eq_lem_20 mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_14 mvpoly_poly_eq_lem mvpoly_poly_eq_lem_20)
variable [Fintype b] [MatrixLinearNs1998 Ω b]
theorem suppSumDef [DecidableEq b] (h : ∀ k i, AbelianHeightsNs252 (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : MatrixLinearNs466 ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : MatrixLinearNs466 ν Ω A) (h' : MatrixLinearNs466 ν Ω C) : MatrixLinearNs466 (ν + 1) Ω (A * C) := fun x y =>
  (MatrixLinearNs206.mul (abs_lt_lem_418.1.E ν) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le) h.artinGaloisDef_8 h'.artinGaloisDef_8 x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem core_arithmetic_prop_lem_8 {f : b → Matrix a c ℚ} (h : ∀ i, MatrixLinearNs466 ν Ω (f i)) : MatrixLinearNs466 (ν + 1) Ω (∑ i, f i) := fun x y =>
  (MatrixLinearNs206.core_arithmetic_prop_lem_8 (abs_lt_lem_418.1.E ν) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le) (fun i => (h i).artinGaloisDef_8) x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem mvpoly_poly_tot_deg_le_lem_20 {C : Matrix b b ℚ} (h : MatrixLinearNs466 ν Ω C) : AbelianHeightsNs252 (E (ν + 1) Ω) C.trace :=
  (CombinatoricsGraphNs332.core_arithmetic_prop_lem_8 (abs_lt_lem_418.1.E ν) (.coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le)) fun i => h.artinGaloisDef_8 i i).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem core_arithmetic_eq_lem_90 [DecidableEq b] {C : Matrix b b ℚ} (h : MatrixLinearNs466 ν Ω C) : MatrixLinearNs466 (ν + 1) Ω C⁻¹ := fun x y =>
  (PureShimuraBounds.B.ArtinGaloisNs1354.combinatorics_graph_eq_lem_72 (abs_lt_lem_418.1.E ν) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le) h.artinGaloisDef_8 x y).matrix_linear_eq_lem_192 abs_lt_lem_418.1
theorem cont_eq_lem_10 [Fintype a] [MatrixLinearNs1998 Ω a] (h : MatrixLinearNs466 ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ MatrixLinearNs466 (ν + 1) Ω C :=
  PureShimuraBounds.B.ArtinGaloisNs1354.matrix_linear_prop_of_mvpoly_poly_lem_16 a b _ A (abs_lt_lem_418.1.E ν) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν MatrixLinearNs1998.le) h
end MatrixLinearNs466
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem matrix_linear_eq_of_matrix_lem_172 {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, MatrixLinearNs466 ν Ω X) → MatrixLinearNs466 ν Ω (f X)) : CoreArithmeticNs1946 (ν + 1) Ω fun M => ∀ X, ArtinGaloisNs846 M X → ArtinGaloisNs846 N (f X) := by
  classical
  refine matrix_linear_le_lem_1470 (matrix_linear_le_lem_980 (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (CombinatoricsGraphNs332.computable_eq_lem_50 (j := 0) _ CombinatoricsGraphNs332.mvpoly_poly_eq_lem).core_arithmetic_eq_zero_lem_8 (abs_lt_lem_418.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (.mul (.coreArithmeticDef_56 u) (.coreArithmeticDef_56 n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [MatrixLinearNs1998 Ω a]
theorem matrix_eq_lem_826 {K e : Matrix a a ℚ} (submoduleMatrixSubmoduleDef : MatrixLinearNs466 ν Ω K) (polynomial_rings_eq_lem_2330 : MatrixLinearNs466 ν Ω e) : CoreArithmeticNs1946 (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → ArtinGaloisNs846 M (g - 1) → ArtinGaloisNs846 1 g' →
    gᵀ * K * g = K → (mvpolyPolyMvpolyDef_106 ℝ K * θ').PosDef → mvpolyPolyMvpolyDef_106 ℝ e * θ = θ * mvpolyPolyMvpolyDef_106 ℝ e → mvpolyPolyMvpolyDef_106 ℝ e * θ' = θ' * mvpolyPolyMvpolyDef_106 ℝ e → mvpolyPolyMvpolyDef_106 ℝ g * θ = θ' * mvpolyPolyMvpolyDef_106 ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (PureShimuraBounds.B.abs_exists_lem_40 (MatrixLinearNs466.mvpoly_poly_tot_deg_le_lem_20 (ν := ν + 4) (((submoduleMatrixSubmoduleDef.core_arithmetic_eq_lem_90.mul polynomial_rings_eq_lem_2330.mvpoly_poly_eq_lem_4.mono).mul submoduleMatrixSubmoduleDef.mono).mul polynomial_rings_eq_lem_2330.mono)))
    push_cast; linarith, CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (.add (.add (.mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl)) .abelian_heights_le_lem_14) .abelian_heights_le_lem_14)⟩
  obtain ⟨N, hN, ArtinGaloisNs2240, l⟩ := CoreArithmeticNs1946.ex (matrix_linear_eq_of_matrix_lem_172 (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (submoduleMatrixSubmoduleDef.core_arithmetic_eq_lem_90.mono.mul (x _).mvpoly_poly_eq_lem_4).mul submoduleMatrixSubmoduleDef.mono)
  refine matrix_linear_le_lem_1470 (matrix_linear_eq_of_matrix_lem_172 (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN ArtinGaloisNs2240
    fun X x => ((x _).mul polynomial_rings_eq_lem_2330.mono).core_arithmetic_prop_lem_12 (polynomial_rings_eq_lem_2330.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : ArtinGaloisNs846 N (g * e * g' - e) := by
    convert (h _ m).artin_galois_iff_lem_86 m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : mvpolyPolyMvpolyDef_106 ℝ g * mvpolyPolyMvpolyDef_106 ℝ g' = 1 := by rw [← matrix_eq_lem_2100, i, matrix_eq_lem_1778]
  have x : mvpolyPolyMvpolyDef_106 ℝ (g * e * g') * θ' = θ' * mvpolyPolyMvpolyDef_106 ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [matrix_eq_lem_2100, matrix_eq_lem_2100, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (mvpolyPolyMvpolyDef_106 ℝ g'), ← mul_assoc (mvpolyPolyMvpolyDef_106 ℝ g'), this, one_mul]
  have IsCoreArithmeticLePred110 : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, matrix_mem_of_det_lem p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← IsCoreArithmeticLePred110]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := norm_integral_eq_of_measurable_lem (x := y + e) p (by rw [show mvpolyPolyMvpolyDef_106 ℝ (y + e) = mvpolyPolyMvpolyDef_106 ℝ y + mvpolyPolyMvpolyDef_106 ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases norm_integral_eq_of_measurable_lem (x := y - e) p (by rw [show mvpolyPolyMvpolyDef_106 ℝ (y - e) = mvpolyPolyMvpolyDef_106 ℝ y - mvpolyPolyMvpolyDef_106 ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).artin_galois_iff_lem_86 d.mvpoly_poly_eq_lem i i
  have polynomial_rings_not_lem_24 : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have convexMeasureDef_106 : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at polynomial_rings_not_lem_24 ⊢
    linarith
  rw [← hj] at z convexMeasureDef_106
  simp only [zsmul_eq_mul, Nat.cast_succ] at z convexMeasureDef_106
  have linear_recurrence_eq_lem_476 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right linear_recurrence_eq_lem_476).1 z)
  nlinarith
theorem matrix_eq_lem_1004 [MatrixLinearNs1998 Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (submoduleMatrixSubmoduleDef : MatrixLinearNs466 ν Ω K) (coreArithmeticDef_2880 : MatrixLinearNs466 ν Ω A) :
    CoreArithmeticNs1946 (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → ArtinGaloisNs846 M (g - 1) → ArtinGaloisNs846 1 g' → gᵀ * K * g = K → (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef → (mvpolyPolyMvpolyDef_106 ℝ K * θ').PosDef → θ * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t →
      θ' * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t' → mvpolyPolyMvpolyDef_106 ℝ g * θ = θ' * mvpolyPolyMvpolyDef_106 ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, IsCoreArithmeticEqPred2394, coreArithmeticDef_2886, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ MatrixLinearNs466 (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((coreArithmeticDef_2880.mvpoly_poly_eq_lem_4.mul submoduleMatrixSubmoduleDef).mul coreArithmeticDef_2880.mono).cont_eq_lem_10
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (PureShimuraBounds.B.ArtinGaloisNs1354.log_height_eq_lem_14 ⟨polynomial_rings_le_lem_14, one_le_two.trans polynomial_rings_le_lem_14⟩) (z.add z.mvpoly_poly_eq_lem_4), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (mvpolyPolyMvpolyDef_106 ℝ K * θ).PosDef → θ * mvpolyPolyMvpolyDef_106 ℝ A = mvpolyPolyMvpolyDef_106 ℝ A * t → A * C * Aᵀ * K * A = A ∧
      mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K) * θ = θ * mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : mvpolyPolyMvpolyDef_106 ℝ K⁻¹ * mvpolyPolyMvpolyDef_106 ℝ K = 1 := by rw [← matrix_eq_lem_2100, matrix_mem_of_det_lem p, matrix_eq_lem_1778]
    have hC := congrArg (mvpolyPolyMvpolyDef_106 ℝ) hC
    have hK := congrArg (mvpolyPolyMvpolyDef_106 ℝ) hK
    have IsCoreArithmeticEqPred2394 := congrArg (mvpolyPolyMvpolyDef_106 ℝ) IsCoreArithmeticEqPred2394
    suffices mvpolyPolyMvpolyDef_106 ℝ (A * C * Aᵀ * K * A) = mvpolyPolyMvpolyDef_106 ℝ A ∧ _ from ⟨matrix_eq_lem_618 this.1, this.2⟩
    simp only [matrix_eq_lem_2100, matrix_eq_lem_2386] at *
    generalize mvpolyPolyMvpolyDef_106 ℝ K = K, mvpolyPolyMvpolyDef_106 ℝ A = A, mvpolyPolyMvpolyDef_106 ℝ C = C, mvpolyPolyMvpolyDef_106 ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_eq_lem_776 fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, IsCoreArithmeticEqPred2394, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have matrix_linear_eq_lem_9940 := congrArg transpose (congrArg (K * ·) e2)
    have s := matrix_eq_lem_1912 p
    simp only [transpose_mul, hK, IsCoreArithmeticEqPred2394, transpose_transpose, Matrix.mul_assoc] at matrix_linear_eq_lem_9940 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at matrix_linear_eq_lem_9940
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) matrix_linear_eq_lem_9940
  refine matrix_linear_le_lem_1470 (matrix_eq_lem_826 submoduleMatrixSubmoduleDef.mono (((coreArithmeticDef_2880.mono.mul coreArithmeticDef_2886).mul coreArithmeticDef_2880.mvpoly_poly_eq_lem_4.mono).mul submoduleMatrixSubmoduleDef.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ μ' : IsPolynomialRingsEqPred490 n ℂ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
structure CoreArithmeticNs3798 (Ω : ℕ) : Prop where
  ρ : ∀ i ν, MatrixLinearNs466 ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, MatrixLinearNs466 ν Ω e.α
  w : ∀ ν, MatrixLinearNs466 ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, MatrixLinearNs466 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : MatrixLinearNs466 2 Ω (matrix_linear_mem_lem_2370 B.D.L ℚ)
theorem sum_eq_lem_570 (v : IsPolynomialRingsEqPred490 n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem matrix_linear_eq_lem_5416 {x} (h : MatrixLinearNs466 ν Ω (e.ρ x)) : MatrixLinearNs466 ν Ω (core_arithmetic_eq_lem_60 e x) ∧ MatrixLinearNs466 ν Ω (coreArithmeticDef_584 e x) ∧ MatrixLinearNs466 ν Ω (mvpolyPolyIdealDef_138 e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (matrix_linear_eq_lem_9940 g r (.inl i)) (matrix_linear_eq_lem_9940 g r (.inr (.inr j))), fun i j => h (matrix_linear_eq_lem_9940 g r (.inr (.inl i))) (matrix_linear_eq_lem_9940 g r (.inr (.inr j)))⟩
variable [MatrixLinearNs1998 Ω (Fin n)] [MatrixLinearNs1998 Ω (Fin B.D.n)] [MatrixLinearNs1998 Ω (Fin r)] [MatrixLinearNs1998 Ω (artinGaloisDef_1040 g)] [MatrixLinearNs1998 Ω (artinGaloisDef_1040 (g + r))] [MatrixLinearNs1998 Ω (Fin r × Fin n)]
  [MatrixLinearNs1998 Ω (artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ Fin B.D.n)] [MatrixLinearNs1998 Ω (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n)] (ζ : CoreArithmeticNs3798 e Ω)
include ζ
theorem CoreArithmeticNs3798.rw {X : CoreArithmeticNs1920 n ℚ} (h : MatrixLinearNs466 ν Ω X) : MatrixLinearNs466 (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [sum_eq_lem_570]; exact .core_arithmetic_prop_lem_8 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem CoreArithmeticNs3798.core_arithmetic_eq_lem_154 (j ν) : MatrixLinearNs466 ν Ω (core_arithmetic_eq_lem_154 e j) := .suppSumDef fun k i => by rw [matrix_iff_lem_28]; exact (matrix_linear_eq_lem_5416 (ζ.ρ k ν)).2.1 i j
theorem CoreArithmeticNs3798.polynomial_rings_le_lem_12 : MatrixLinearNs466 2 Ω (CombinatoricsGraphNs6 e) := .suppSumDef fun k i => by
  rw [matrix_eq_lem_1846, ← neg_neg (J _ ℚ)]; exact (matrix_linear_eq_lem_5416 (ζ.ρ k 1)).1.mul MatrixLinearNs466.polynomialRingsDef_988.mvpoly_poly_eq_lem_14 i.2 i.1
theorem CoreArithmeticNs3798.submoduleAbsDef_2 : MatrixLinearNs466 4 Ω (PolynomialRingsNs244 D ℚ) := by
  have w : MatrixLinearNs466 2 Ω (W D ℚ) := .core_arithmetic_prop_lem_8 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [PolynomialRingsNs244, ← one_add_one_eq_two]
  exact w.mono.mul ((MatrixLinearNs466.mvpoly_poly_eq_lem.add .mvpoly_poly_eq_lem).core_arithmetic_prop_lem_12 w)
theorem matrix_linear_eq_lem_276 : CoreArithmeticNs1946 6 Ω fun M => ∀ β β' δ γ, MatrixLinearNs100 e β δ γ → β * β' = 1 → ArtinGaloisNs846 M (β - 1) → ArtinGaloisNs846 2⁻¹ β' → ArtinGaloisNs846 M (δ - 1) → ArtinGaloisNs846 1 γ := by
  obtain ⟨l, hl, sl⟩ := (MatrixLinearNs466.polynomial_rings_eq_lem_4394 (A := of fun (p : artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).cont_eq_lem_10
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, sum_eq_lem_570 e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have core_arithmetic_le_lem_4728 : l * A = 1 := matrix_eq_lem_776 fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, ArtinGaloisNs2240, h1⟩ := (matrix_linear_eq_of_matrix_lem_172 (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans polynomial_rings_le_lem_14) fun X x => sl.mul (x _)).ex
  refine matrix_linear_le_lem_1470 (matrix_linear_lt_lem_232 (matrix_linear_eq_of_matrix_lem_172 (f := fun X : CoreArithmeticNs1920 B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (CoreArithmeticNs1418.up ArtinGaloisNs2240)
    fun X x => (x _).mul (ζ.α _)) (matrix_linear_le_lem_980 fun k => matrix_linear_eq_of_matrix_lem_172
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (CoreArithmeticNs1418.matrix_linear_eq_lem_192 abs_lt_lem_418.1 (.mul (.coreArithmeticDef_56 ArtinGaloisNs2240) .abelian_heights_le_lem_14)) fun X x => ((x _).mul (ζ.ρ k _)).core_arithmetic_prop_lem_12 ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices ArtinGaloisNs846 (1 : ℕ) (γ - 1) by simpa using this.mvpoly_poly_eq_lem.add matrix_linear_le_lem_66
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : CoreArithmeticStruct268) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D)
include a
theorem schemesCurvesDef_242 : ∃ F, MatrixLinearNs2386 e F ∧ ∀ j, MatrixLinearNs466 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := artinGaloisDef_752 e a
  obtain ⟨C, h, s⟩ := MatrixLinearNs466.cont_eq_lem_10 (A := of fun i (p : Fin r × Fin n) => core_arithmetic_eq_lem_154 e p.1 i p.2) fun i p => ζ.core_arithmetic_eq_lem_154 p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (artinGaloisDef_1040 g) ℚ, (of fun i (p : Fin r × Fin n) => core_arithmetic_eq_lem_154 e p.1 i p.2) * X = ∑ j, core_arithmetic_eq_lem_154 e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.submoduleAbsDef_2.mul fun k i => s _ _
include h₀
theorem matrix_linear_exists_lem_818 : CoreArithmeticNs1946 19 Ω fun M => ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ (γ : IsMultiplicativeSpectrumPoint g) δ, PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ → MatrixLinearNs2372.TensorLiouvilleNs68 M γ.1 1 → MatrixLinearNs774 M δ.1 1 →
    mvpolyPolyMvpolyDef_106 ℝ (combinatoricsGraphDef_32 γ.1) * artinGaloisDef_132 (tau_2 (e.σ μ).1) = artinGaloisDef_132 (tau_2 (e.σ μ').1) * mvpolyPolyMvpolyDef_106 ℝ (combinatoricsGraphDef_32 γ.1) → (e.σ μ').2 = arithmeticAction δ (e.σ μ).2 → ∀ x,
      (∃ y, core_arithmetic_eq_lem_60 e y = combinatoricsGraphDef_32 γ.1 * core_arithmetic_eq_lem_60 e x * (combinatoricsGraphDef_32 γ.1)⁻¹ ∧ e.α *ᵥ y = submoduleDef_162 δ *ᵥ e.α *ᵥ x) ∧ combinatoricsGraphDef_32 γ.1 * coreArithmeticDef_584 e x ∈ LinearMap.range (coreArithmeticDef_584 e) := by
  obtain ⟨F, hF, sF⟩ := schemesCurvesDef_242 ζ a
  refine matrix_linear_le_lem_1470 (matrix_linear_lt_lem_232 (matrix_eq_lem_1004 (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-matrix_linear_mem_lem_2370 B.D.L ℚ)) ?_
    (.core_arithmetic_eq_lem_17920 (MatrixLinearNs466.polynomialRingsDef_988.tensorKronecker .polynomialRingsDef_988) .mvpoly_poly_eq_lem_20 .mvpoly_poly_eq_lem_20 ζ.k.mvpoly_poly_eq_lem_14) (ζ.polynomial_rings_le_lem_12.polynomial_rings_eq_lem_4394 (ζ.α 2)))
    (matrix_linear_le_lem_980 fun i => matrix_linear_le_lem_980 fun j => matrix_eq_lem_826 (ν := 10) .polynomialRingsDef_988 ((ζ.core_arithmetic_eq_lem_154 i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, matrix_eq_zero_lem_248, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.val_fld_4024 g).2.1 γ).1
  have s' : (combinatoricsGraphDef_32 γ.1)ᵀ * -J (Fin g) ℚ * combinatoricsGraphDef_32 γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : ArtinGaloisNs846 M (combinatoricsGraphDef_32 γ.1 - 1) := matrix_linear_prop_of_matrix_lem_290 p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (combinatoricsGraphDef_32 γ.1 ⊗ₖ combinatoricsGraphDef_32 γ.1) 0 0 (submoduleDef_162 δ)) (fromBlocks (combinatoricsGraphDef_32 γ⁻¹.1 ⊗ₖ combinatoricsGraphDef_32 γ⁻¹.1) 0 0 (submoduleDef_162 δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (matrix_linear_eq_lem_11394 γ).1, (core_arithmetic_eq_lem_376 δ).1, -SymplecticGroup.coe_inv]) (matrix_linear_prop_of_matrix_lem_140 p (polynomial_rings_eq_lem_6602 _) (matrix_linear_prop_of_matrix_lem_290 q))
      (.core_arithmetic_eq_lem_17920 (((polynomial_rings_eq_lem_6602 _).tensorKronecker (polynomial_rings_eq_lem_6602 _)).mono 1 (by simp)) matrix_eq_lem_2054 matrix_eq_lem_2054 (polynomial_rings_eq_lem_6602 _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (matrix_linear_mem_lem_2736 d).matrix_linear_mem_lem_2370 (core_arithmetic_eq_lem_376 δ).1])
      (matrix_linear_eq_lem_10754 e a h₀ m rfl).1 (matrix_linear_eq_lem_10754 e a h₀ m' rfl).1 (matrix_linear_eq_lem_10754 e a h₀ m rfl).2 (matrix_linear_eq_lem_10754 e a h₀ m' rfl).2 (by
        simp only [matrix_linear_eq_of_matrix_lem_780, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction, ← matrix_eq_lem_2276, (matrix_linear_iff_lem_194.1 (matrix_linear_mem_lem_2736 d)).matrixDef_210 (g' := mvpolyPolyMvpolyDef_106 ℝ (submoduleDef_162 δ⁻¹)) (by rw [← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 δ).1, matrix_eq_lem_1778]), mul_assoc, ← matrix_eq_lem_2100,
          (core_arithmetic_eq_lem_376 δ).2, matrix_eq_lem_1778, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, matrix_eq_lem_1846, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + core_arithmetic_eq_lem_60 e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.matrix_eq_lem_1490 a).2 fun i j => h' i j _ _ _ _ (matrix_linear_eq_lem_11394 γ).1 p (polynomial_rings_eq_lem_6602 _) s' (matrix_mem_lem_96 e a m') (hF.matrix_linear_mem_lem_1578 a h₀ m i j) (hF.matrix_linear_mem_lem_1578 a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((linear_recurrence_iff_lem_94 e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem matrix_linear_exists_lem_524 : CoreArithmeticNs1946 19 Ω fun M => ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ (β : IsMultiplicativeSpectrumPoint (g + r)) δ, MatrixLinearNs1276 β → PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ →
    MatrixLinearNs2372.TensorLiouvilleNs68 M (OptimalSubvarieties.artin_galois_mem_lem_1100 β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (matrix_linear_eq_lem_9940 g r (.inl i)) (.inr (Fin.natAdd g j))) → MatrixLinearNs774 M δ.1 1 →
      e.σ μ' = (MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1, arithmeticAction δ (e.σ μ).2) → ∃ γ, ArtinGaloisNs846 1 γ ∧ MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) γ := by
  refine matrix_linear_le_lem_1470 (matrix_linear_lt_lem_232 (matrix_linear_lt_lem_232 (matrix_linear_exists_lem_818 ζ a h₀) (matrix_linear_eq_lem_276 ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos polynomial_rings_le_lem_14).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 matrix_linear_eq_lem_12938 w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.val_fld_346 g r).2.2.1 β p
  have s := ((a.G.f.val_fld_4024 g).2.1 γ).1
  have hb : ArtinGaloisNs846 M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (IsMatrixCardAbsExistsPred _ _) e2).trans (matrix_linear_eq_lem_11410 ..)]
    exact matrix_linear_eq_of_matrix_lem_1442 (Z := β.1.submatrix _ _) c2
  have hc := polynomial_rings_eq_lem_6602 c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = linearRecurrenceDef t A v S) (i : PolynomialRingsNs660 A) => core_arithmetic_eq_lem_304 e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (matrix_linear_eq_lem_11394 β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (matrix_linear_mem_lem_1110 a p (polynomial_rings_nonempty_lem e m).1.1).2
      simp only [matrix_eq_lem_744, matrix_eq_lem_1770, show MatrixLinearNs2372.arithmeticAction β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (polynomial_rings_nonempty_lem e m).2.2, (polynomial_rings_nonempty_lem e m').2.2, matrix_linear_eq_of_matrix_lem_386] at this
      rwa [← e2, ← u]) (val_lt_lem_128 a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) matrix_linear_eq_lem_12938 (matrix_eq_zero_lem_182 fun φ => by
    rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_exists_lem_46 e a m, matrix_exists_lem_46 e a m', show core_arithmetic_eq_lem_60 e (φ ∘ IsCardProdExistsPred12 μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (sum_eq_lem_32 e a h₀ _)
      (matrix_linear_exists_lem_734 e a _).2.1).1, inv_eq_right_inv (matrix_linear_eq_lem_11394 γ).1, mul_assoc, (matrix_linear_eq_lem_11394 γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (coreArithmeticDef_584 e), core_arithmetic_eq_lem_60 e x * v ∈ LinearMap.range (coreArithmeticDef_584 e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← IsIntegralExistsPred e a h₀ x (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (polynomial_rings_eq_lem_3520 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (coreArithmeticDef_584 e), ∀ v' ∈ LinearMap.range (coreArithmeticDef_584 e), matrixLinearDef_962 v v' ∈ LinearMap.range (mvpolyPolyIdealDef_138 e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← core_arithmetic_eq_lem_9548 e a h₀ (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 x)).1 (matrix_linear_eq_zero_lem_806 (prod_eq_lem_6 y)).1, (polynomial_rings_eq_lem_3520 e a y).2.1, (polynomial_rings_eq_lem_3520 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := matrix_eq_lem_888 e a
  obtain ⟨-, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [PolynomialRingsNs660])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (matrix_linear_eq_zero_lem_1312 _).2.1, smul_zero, mul_one, smul_smul] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have coreArithmeticDef_2492 : b ∈ LinearMap.range (coreArithmeticDef_584 e) := by
    rw [← sub_eq_iff_eq_add'.2 linear_recurrence_eq_lem_486]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (mvpolyPolyIdealDef_138 e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at linear_recurrence_eq_lem_500
    rw [← sub_eq_iff_eq_add'.2 linear_recurrence_eq_lem_500]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ coreArithmeticDef_2492 _ (h _).2)))
  rw [← (polynomial_rings_eq_lem_3520 e a z).2.2] at hz
  have log_sum_prod_exists_lem := log_sum_prod_exists_lem (D := D) z
  generalize BinaryPolynomial D ℚ *ᵥ z = z at hz log_sum_prod_exists_lem
  obtain ⟨u, hu⟩ := matrix_linear_eq_zero_of_matrix_lem_102 e (β := OptimalSubvarieties.combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b 0) (δ := submoduleDef_162 δ) fun x => by
    obtain ⟨⟨y, core_arithmetic_le_lem_1694, y2⟩, h_val_hyp_172⟩ := h x
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := add_mem (sub_mem h_val_hyp_172 (r1 y _ coreArithmeticDef_2492)) (Submodule.smul_mem _ (-absDef_436 D ℚ x) coreArithmeticDef_2492)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ coreArithmeticDef_2492 _ h_val_hyp_172)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ coreArithmeticDef_2492 _ (r1 y _ coreArithmeticDef_2492)))
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := mk e a (-absDef_436 D ℚ x) y v t
    exact ⟨u, by rw [sum_eq_lem_32 e a h₀ x, val_lt_lem_128 a s _ _ _ _ _ (matrix_linear_exists_lem_734 e a x).2.1, u1, core_arithmetic_eq_lem_15176, ht, core_arithmetic_le_lem_1694, smul_zero, add_zero], core_arithmetic_eq_lem_20322.trans y2⟩
  have matrix_linear_eq_lem_9940 : OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 0 (mvpolyPolyIdealDef_138 e z) * OptimalSubvarieties.combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b 0 = combinatoricsGraphDef_32 β.1 := by
    rw [(((a.l.val_fld_346 g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [matrixLinearDef_962]
  have core_arithmetic_le_lem_4728 : ArtinGaloisNs846 2⁻¹ (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) (mvpolyPolyIdealDef_138 e z) - 1) :=
    matrix_linear_prop_lem_1692 (by simpa using matrix_eq_lem_2054) matrix_eq_lem_2054 (by simpa using matrix_eq_lem_2054) (by simpa [hz] using hc.matrix_linear_le_lem_2338 2⁻¹)
  have IsPolynomialRingsIffPred36 : ArtinGaloisNs846 1 (ad D.L ℚ z) := by
    have := e.polynomial_rings_ne_zero_of_matrix_abs_lem z log_sum_prod_exists_lem fun i j => by
      obtain ⟨k, hk⟩ := core_arithmetic_le_lem_4728 i j
      rw [coreArithmeticDef_14 e a log_sum_prod_exists_lem, show linearRecurrenceDef 0 0 0 (mvpolyPolyIdealDef_138 e z) i j = (OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 (0 : MatrixLinearNs2262 g r ℚ) (mvpolyPolyIdealDef_138 e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective i
        obtain ⟨j, rfl⟩ := (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [OptimalSubvarieties.combinatorics_graph_eq_lem_20, linearRecurrenceDef, core_arithmetic_eq_lem_17920, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (matrix_linear_le_lem_66.add IsPolynomialRingsIffPred36).artin_galois_iff_lem_86 (h' _ (combinatoricsGraphDef_32 β⁻¹.1 * OptimalSubvarieties.combinatorics_graph_eq_lem_20 1 0 (mvpolyPolyIdealDef_138 e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, matrix_linear_eq_lem_9940, (matrix_linear_eq_lem_11394 β).2]))
    (matrix_linear_prop_lem_1692 (matrix_linear_prop_of_matrix_lem_290 (e1 ▸ c1)) hb ((hb.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 (polynomial_rings_eq_lem_6602 _)) (matrix_eq_lem_2054.core_arithmetic_prop_lem_12 ((((hb.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).mul hb).matrix_linear_le_lem_2338 _).mono k ?_)))
    ((polynomial_rings_eq_lem_6602 _).artin_galois_le_lem_818 ?_) (matrix_linear_prop_of_matrix_lem_290 matrix_linear_eq_lem_12938)), by simpa [matrix_linear_eq_lem_9940] using (matrix_mem_lem_144 e a h₀ log_sum_prod_exists_lem).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using core_arithmetic_le_lem_4728.add (matrix_linear_le_lem_66.mono 2 (by simp))
theorem matrix_linear_exists_lem_822 : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : matrixLinearDef_768 n, IsMatrixLinearEqPred634 D μ₀ (γ.1.map Int.cast) → IsMatrixLinearEqPred634 D μ₀ (γ⁻¹.1.map Int.cast) → MatrixLinearNs774 N γ.1 1 →
    ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧ MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ) := by
  obtain ⟨F, hF, sF⟩ := schemesCurvesDef_242 ζ a
  obtain ⟨s, hs, matrixLinearDef_1370⟩ := (ζ.α 0).cont_eq_lem_10
  replace hs : e.α * s = 1 := (coeffSumDef_2 e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (core_arithmetic_eq_lem_154 e j * F j)ᵀ * -J (Fin g) ℚ * (core_arithmetic_eq_lem_154 e j * F j) = K
  have submoduleMatrixSubmoduleDef : MatrixLinearNs466 9 Ω K := hK ▸ MatrixLinearNs466.core_arithmetic_prop_lem_8 fun j => (((ζ.core_arithmetic_eq_lem_154 j _).mul (sF j)).mvpoly_poly_eq_lem_4.mul .polynomialRingsDef_988).mul ((ζ.core_arithmetic_eq_lem_154 j _).mul (sF j).mono)
  have pd : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (mvpolyPolyMvpolyDef_106 ℝ K * artinGaloisDef_132 (tau_2 (e.σ μ).1)).PosDef := fun μ m => by
    convert tot_deg_sum_prod_mem_lem (matrix_mem_lem_96 e a m) (E := fun j => mvpolyPolyMvpolyDef_106 ℝ (core_arithmetic_eq_lem_154 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show mvpolyPolyMvpolyDef_106 ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change mvpolyPolyMvpolyDef_106 ℝ _ * _ = _
    rw [matrix_eq_lem_2100 _ (core_arithmetic_eq_lem_154 e j * F j), matrix_eq_lem_2100 _ (-J _ ℚ), matrix_eq_lem_2386, mul_assoc, hF.matrix_linear_mem_lem_1578 a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) => mvpoly_poly_ne_zero_lem_320 (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : AbelianHeightsNs14 g ℚ)])
    (by simp) (pd μ m) (matrix_mem_lem_96 e a m)
  obtain ⟨M, hM, MvpolyPolyIdealStruct146, h⟩ := (matrix_eq_lem_826 (ν := 11) submoduleMatrixSubmoduleDef.mono (submoduleMatrixSubmoduleDef.core_arithmetic_eq_lem_90.mul .polynomialRingsDef_988)).ex
  have mvpolyPolyDef_976 : IsLinearMap ℚ (submoduleZmodDef_2 e F) := ⟨by simp [submoduleZmodDef_2, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [submoduleZmodDef_2, Finset.smul_sum]⟩
  obtain ⟨N, hN, ArtinGaloisNs2240, ⟨h1, h2⟩, h3, h4⟩ := CoreArithmeticNs1946.ex (ν := 22) (matrix_linear_lt_lem_232 (matrix_linear_lt_lem_232 (matrix_linear_eq_of_matrix_lem_172 mvpolyPolyDef_976 hM MvpolyPolyIdealStruct146 fun X x => .core_arithmetic_prop_lem_8 fun j =>
    ((ζ.core_arithmetic_eq_lem_154 j _).mul (x _)).mul (sF j).mono) (matrix_linear_eq_of_matrix_lem_172 (f := fun X : CoreArithmeticNs1920 n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans polynomial_rings_le_lem_14) fun X x => ((ζ.α _).mul (x _)).mul matrixLinearDef_1370.mono)) (matrix_linear_lt_lem_232
    (matrix_linear_eq_of_matrix_lem_172 (f := fun X : CoreArithmeticNs1920 n ℚ => coreArithmeticDef_584 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos polynomial_rings_le_lem_14
      fun X x => (matrix_linear_eq_lem_5416 (ζ.rw (x 18))).2.1)
    (matrix_linear_eq_of_matrix_lem_172 (f := fun X : CoreArithmeticNs1920 n ℚ => mvpolyPolyIdealDef_138 e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos polynomial_rings_le_lem_14
      fun X x => (matrix_linear_eq_lem_5416 (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, ArtinGaloisNs2240, fun γ A A' c => ?_⟩
  have q := matrix_linear_prop_lem_860 e a h₀ A
  have q' := matrix_linear_prop_lem_860 e a h₀ A'
  obtain ⟨i, i'⟩ := core_arithmetic_eq_lem_376 γ
  have c : ArtinGaloisNs846 N (submoduleDef_162 γ - 1) := matrix_linear_prop_of_matrix_lem_290 c
  have c' : ArtinGaloisNs846 N (submoduleDef_162 γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.artin_galois_iff_lem_86 (B := submoduleDef_162 γ⁻¹) (polynomial_rings_eq_lem_6602 _)).mvpoly_poly_eq_lem_14
  generalize submoduleDef_162 γ = u, submoduleDef_162 γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, ArtinGaloisNs846 N (X - 1) → ArtinGaloisNs846 M (submoduleZmodDef_2 e F X - 1) ∧ ArtinGaloisNs846 1 (submoduleZmodDef_2 e F X) ∧ ArtinGaloisNs846 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mvpolyPolyDef_976.map_sub, show submoduleZmodDef_2 e F 1 = 1 by simpa [submoduleZmodDef_2] using hF.1] at this
    exact ⟨this, by simpa using this.mvpoly_poly_eq_lem.add matrix_linear_le_lem_66, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).mvpoly_poly_eq_lem.add matrix_linear_le_lem_66⟩
  have combinatoricsGraphDef_306 : IsCardProdExistsPred12 (mvpolyPolyMvpolyDef_106 ℂ u *ᵥ μ₀) = mvpolyPolyMvpolyDef_106 ℝ u *ᵥ IsCardProdExistsPred12 μ₀ := matrix_linear_iff_lem_192 fun φ => by
    rw [matrix_linear_eq_zero_lem_1356]
    exact .trans (by rw [mulVec_smul]; rfl) (matrix_linear_eq_zero_lem_1356 (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : submoduleZmodDef_2 e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.convexMeasureDef_680 a h₀ q
    have k' := mul_eq_one_comm.1 (matrix_mem_of_det_lem (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.matrixLinearDef_1624 a q' y).2 o, (hF.matrixLinearDef_1624 a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (matrix_eq_zero_lem_182 fun φ => by rw [matrix_eq_lem_744, matrix_eq_lem_1770, matrix_exists_lem_46 e a m, matrix_exists_lem_46 e a q.mem, combinatoricsGraphDef_306, matrix_linear_eq_zero_lem_1356, hF.absDef_14 a h₀ q i])
    linear_combination (norm := noncomm_ring) (submoduleZmodDef_2 e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (submoduleZmodDef_2 e F u)ᵀ * k' * J (Fin g) ℚ * submoduleZmodDef_2 e F u)
  have b := (h3 _ c).mvpoly_poly_eq_lem_14
  have d := (h4 _ c).matrix_linear_le_lem_2338 (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)).2.1, sub_zero] at b
  rw [(core_arithmetic_eq_lem_304 e a (core_arithmetic_prop_of_inj_lem_8 e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := matrix_linear_eq_lem_6710 (by simpa using ArtinGaloisNs846.add (matrix_linear_prop_lem_1692 (h1 _ c).1.mvpoly_poly_eq_lem b.mvpoly_poly_eq_lem ((b.mvpoly_poly_eq_lem.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).core_arithmetic_prop_lem_12 ((((b.mvpoly_poly_eq_lem_4.artin_galois_iff_lem_86 matrix_linear_eq_lem_5636).artin_galois_iff_lem_86 b.mvpoly_poly_eq_lem).matrix_linear_le_lem_2338 _).mono 1 (by simp)))) matrix_linear_le_lem_66)
    ((((a.l.val_fld_346 g r).1 ℚ).1 _).2 ⟨_, sp, -coreArithmeticDef_584 e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • mvpolyPolyIdealDef_138 e (u *ᵥ D.w), (matrix_linear_exists_lem_734 e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := matrix_linear_eq_lem_13412 (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.polynomial_rings_exists_lem_10 e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) u := ⟨e2 ▸ q.polynomial_rings_exists_lem_10 e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, artin_galois_eq_lem_3544 (fun x => matrix_eq_lem_776 fun y => ?_) (polynomial_rings_nonempty_lem e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← matrix_linear_exists_lem_424, ← R.polynomial_rings_exists_lem_10, q.hm.matrix_linear_le_of_matrix_lem_2]
  · convert (polynomial_rings_nonempty_lem e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction, ← matrix_eq_lem_2276, ← mulVec_smul, ← sumDef_444 e m, ← sumDef_444 e q.mem, combinatoricsGraphDef_306, mulVec_mulVec, ← matrix_eq_lem_2100, R.1]
omit ζ a h₀ in
theorem card_exists_lem_118 {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem card_zmod_exists_lem_14 (n N : ℕ) : Nat.card (CoreArithmeticNs1920 n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem card_prop_lem_64 (x : CoreArithmeticStruct38) {M c 𝒯} (hM : 0 < M) (G : OptimalSubvarieties.CoreArithmeticNs3170 g M c 𝒯) (val_iff_lem_160 : (E 19 Ω).factorial ∣ M) {S : Finset (IsMultiplicativeSpectrumPoint (g + r))}
    (hS : ∀ γ, MatrixLinearNs1276 γ → ∃ γ' ∈ S, MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M) :
    e.IsComplexAnalyticIffPred M (polynomialRingsDef_1168 e M) ∧ MixedShimuraBounds.WittSubspaceNs16 D μ₀ (polynomialRingsDef_1168 e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, ArtinGaloisNs2240, l⟩ := matrix_linear_exists_lem_822 ζ a h₀
  have d := matrix_linear_exists_lem_524 ζ a h₀ M hM val_iff_lem_160
  have b := a.b.val_fld_5832 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M → MatrixLinearNs1276 β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ β ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M, ∀ δ ∈ B.D.core_arithmetic_eq_of_matrix_lem_476 M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.polynomial_rings_prop_of_mvpoly_poly_lem_702 β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := artinGaloisDef_752 e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.polynomial_rings_prop_of_mvpoly_poly_lem_702 β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, ∀ μ' ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, e.σ μ' ∈ CoreArithmeticNs3622.abelian_heights_le_lem_94 M {e.σ μ} ↔ ∃ γ ∈ polynomialRingsDef_1168 e M, μ' = mvpolyPolyMvpolyDef_106 ℂ (submoduleDef_162 γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.val_fld_346 g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.val_fld_4024 _).1]
        rw [← ((a.l.val_fld_5166 g r _ (polynomial_rings_nonempty_lem e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (matrix_linear_eq_lem_11394 β).2, ((a.G.f.val_fld_4024 _).2.2.1 _).1])
        (by simp only [w, arithmeticAction]; rw [mulVec_mulVec, (matrix_linear_eq_lem_8980 δ).2, one_mulVec]))
      have := R.mul R'
      rw [(matrix_linear_eq_lem_11394 β).1, (core_arithmetic_eq_lem_376 δ).1] at this
      obtain ⟨γ, rfl⟩ := matrix_linear_eq_lem_13412 i i' this.mvpoly_poly_eq_lem
      have v := R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, matrix_linear_eq_lem_12552 e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun primeDef_258 : MixedShimuraBounds.WittSubspaceNs16 D μ₀ (polynomialRingsDef_1168 e M) _ => ⟨⟨⟨primeDef_258.1, primeDef_258.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, primeDef_258⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.polynomial_rings_eq_lem_90 a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := card_exists_lem_118 (Q := fun γ => ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧
      MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)) (fun γ _ => artinGaloisDef_1108 (ZMod N) γ) fun γ i γ' i' h => l _ (matrix_linear_prop_lem_500 i i') (by simpa using matrix_linear_prop_lem_500 i' i) (combinatorics_graph_eq_of_coprime_lem_2 h)
    choose β δ p1 p2 core_arithmetic_ne_zero_lem_70 using fun (γ : matrixLinearDef_768 n) (h : ∃ (β : IsMultiplicativeSpectrumPoint (g + r)) (δ : matrixLinearDef_768 B.D.n), MatrixLinearNs1276 β ∧ PureShimura.IsMatrixLinearEqPred634 B.D.L B.D.y₀ δ ∧
      MatrixLinearNs100 e (combinatoricsGraphDef_32 β.1) (submoduleDef_162 δ) (submoduleDef_162 γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := card_exists_lem_118 (Q := (· ∈ polynomialRingsDef_1168 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), artinGaloisDef_1108 (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, combinatorics_graph_eq_of_coprime_lem_2 (congrArg Prod.snd h)⟩, by
        rw [matrix_linear_eq_lem_1886, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _, show submoduleDef_162 _ = _ from matrix_eq_lem_940 _ _]
        exact ((core_arithmetic_ne_zero_lem_70 γ i).core_arithmetic_eq_lem_90 (matrix_linear_eq_lem_11394 _).2 (core_arithmetic_eq_lem_376 _).2 (core_arithmetic_eq_lem_376 _).1).mul (core_arithmetic_ne_zero_lem_70 γ' i')⟩
    rw [Nat.card_prod, card_zmod_exists_lem_14, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((card_zmod_exists_lem_14 _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [matrix_eq_lem_2276]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [sum_eq_zero_lem_176, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      sum_eq_zero_lem_176, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (matrix_linear_iff_lem_1022 e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, matrix_linear_eq_zero_lem_320 e a m h₀ (matrix_linear_exists_lem_330 o), ← matrix_eq_lem_2276]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, matrix_linear_eq_zero_lem_320 e a m h₀ (matrix_linear_exists_lem_330 o), ← matrix_eq_lem_2276] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.polynomial_rings_eq_lem_5700 a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← matrix_eq_lem_2100, (core_arithmetic_eq_lem_376 γ).2, matrix_eq_lem_1778, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (matrix_linear_iff_lem_1022 e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end MixedShimura.ProjectiveVarieties.N
namespace MixedShimuraBounds.CoreArithmeticNs2842
open Matrix PureShimura MixedShimura MixedShimura.ProjectiveVarieties MixedShimura.ProjectiveVarieties.N
open PureShimuraBounds (PolynomialRingsNs712 MatrixLinearNs1734)
open MatrixLinearNs2372 (artinGaloisDef_1040)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le)
def MeasurableSubmoduleStruct4 : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (MatrixLinearNs2372.IsMultiplicativeSpectrumPoint (g + r)),
  G.card ≤ (Fintype.card (MatrixLinearNs2372.MatrixLinearNs1568 g M)).factorial * (4 * M) ^ Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ∧
    ∀ γ, OptimalSubvarieties.MatrixLinearNs1276 γ → ∃ γ' ∈ G, OptimalSubvarieties.MatrixLinearNs1276 γ' ∧ γ'⁻¹ * γ ∈ OptimalSubvarieties.artin_galois_eq_lem_4852 g r M
theorem matrix_linear_eq_of_matrix_lem_1238 (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : MatrixLinearNs1734 R A) (ν : ℕ) : N.MatrixLinearNs466 ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h i j
  have := (norm_le_lem_130 R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, core_arithmetic_ne_zero_lem_70, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact PureShimuraBounds.B.artin_galois_le_lem_3564 ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R))
theorem matrix_linear_lt_lem_162 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (go : OptimalSubvarieties.IsMatrixExistsPred246 9) (cos : MeasurableSubmoduleStruct4) : IsPolynomialRingsEqPred1054 fun _ D μ₀ _ _ _ _ e => ∀ R, IsMatrixExistsPred86 e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.IsComplexAnalyticIffPred M (polynomialRingsDef_1168 e M) ∧ WittSubspaceNs16 D μ₀ (polynomialRingsDef_1168 e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, matrixDef_284, h_step_hyp_61294, -⟩, matrixDef_32, ⟨⟨b, ⟨h_step_hyp_61794, h_eq_hyp_1060⟩, -⟩, -⟩, sα, h_eq_hyp_4360, -⟩ M hM val_iff_lem_160
  replace b : ContainsSpecialLinear R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans matrixDef_32
  have r1 : r ≤ R := le_add_self.trans matrixDef_32
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → MatrixLinearNs1998 (E 1 R) a := fun a _ h =>
    ⟨h.trans (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (.add (.mul (.add (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 le_rfl)) (.add (.coreArithmeticDef_56 le_rfl) (.coreArithmeticDef_56 le_rfl))) (.coreArithmeticDef_56 le_rfl)))⟩
  have ArtinGaloisNs1956 : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (artinGaloisDef_1040 g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (artinGaloisDef_1040 (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (artinGaloisDef_1040 g × artinGaloisDef_1040 g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) h_step_hyp_61794)
  have core_arithmetic_eq_of_matrix_lem_184 : ∀ {m} {L : MatrixMatrixSumStruct m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.MatrixLinearNs466 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    PureShimuraBounds.B.artin_galois_le_lem_3564 (PureShimuraBounds.B.finrank_le_of_norm_lem_4 (h i j k) (lt_of_lt_of_le (by norm_num) b)) (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)
  rw [← CoreArithmeticNs1418.abs_le_lem_1444 19 1] at val_iff_lem_160
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.up (CoreArithmeticNs1418.matrix_linear_le_lem_1746 9 (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (.add (.coreArithmeticDef_56 g1) .abelian_heights_le_lem_14))))).trans val_iff_lem_160⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos polynomial_rings_le_lem_14).trans val_iff_lem_160)
  obtain ⟨h, i, T, convexMeasureDef_830, hT⟩ := card_prop_lem_64 (e := e) ⟨fun i => matrix_linear_eq_of_matrix_lem_1238 norm_le_lem_130 (h_eq_hyp_4360 i), matrix_linear_eq_of_matrix_lem_1238 norm_le_lem_130 sα, fun ν i _ => PureShimuraBounds.B.artin_galois_le_lem_3564 (h_step_hyp_61294 i) (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 ν (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 1 R)),
    core_arithmetic_eq_of_matrix_lem_184 matrixDef_284, fun i j => by
      convert ((core_arithmetic_eq_of_matrix_lem_184 h_eq_hyp_1060 i).mul (core_arithmetic_eq_of_matrix_lem_184 h_eq_hyp_1060 j)).mvpoly_poly_tot_deg_le_lem_20 using 1
      simp [matrix_linear_mem_lem_2370, trace, mul_apply]⟩ a h₀ x hM G val_iff_lem_160 hS
  refine ⟨h, i, T, convexMeasureDef_830.trans ?_, hT⟩
  have k : Fintype.card (OptimalSubvarieties.tensorLiouvilleDef_74 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .coreArithmeticDef_56 (CoreArithmeticNs1418.core_arithmetic_le_lem_5026 _ le_add_self)
  rw [CoreArithmeticNs1418.abs_le_lem_1444]
  exact CoreArithmeticNs1418.matrix_linear_eq_lem_192 (b.mono le_self_add) (.mul (.pow (.pow (.coreArithmeticDef_56 (CoreArithmeticNs1418.matrix_linear_le_lem_1746 _ le_self_add)) (u nR)) (u nR)) (.mul (.core_arithmetic_le_lem_78 cS
    (.mul (.core_arithmetic_eq_lem_178 (.pow m (.add (u g1) (u g1)))) (.pow (.mul .abelian_heights_le_lem_14 m) (.mul (.add (.mul (u r1) (u r1)) .abelian_heights_le_lem_14) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u h_step_hyp_61794)) (u h_step_hyp_61794))))
theorem matrix_linear_eq_lem_2760 (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (norm_le_lem_130 : PureShimuraBounds.K.IsNormAbsNeZeroPred) (go : OptimalSubvarieties.IsMatrixExistsPred246 9) (cos : MeasurableSubmoduleStruct4) (F : ℕ → ℕ) (f : PolynomialRingsNs712 F) : IsPolynomialRingsExistsPred502 F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM val_iff_lem_160 =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := matrix_linear_lt_lem_162 a x norm_le_lem_130 go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (core_arithmetic_le_lem_354 (m := 0) f b le_rfl)).trans val_iff_lem_160)
  ⟨_, h, i, T, c.trans (core_arithmetic_le_lem_354 (m := 0) f (le_add_right b) le_rfl), t⟩
end MixedShimuraBounds.CoreArithmeticNs2842
