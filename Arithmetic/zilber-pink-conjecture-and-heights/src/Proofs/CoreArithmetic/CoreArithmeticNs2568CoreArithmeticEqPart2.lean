import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs2568MatrixLinearNs1928

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem core_arithmetic_eq_lem_18266 {q : CoreArithmeticNs1920 n ℂ} (hq : qᴴ = q) (h_step_hyp_62604 : q * q = q) (A : CoreArithmeticNs1920 n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * h_step_hyp_62604 * Aᴴ

theorem core_arithmetic_eq_lem_21804 {p : CoreArithmeticNs1920 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : CoreArithmeticNs1920 n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem core_arithmetic_eq_lem_17264 {p q : CoreArithmeticNs1920 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_hyp_62604 : q * q = q) (N : CoreArithmeticNs1920 n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * h_step_hyp_62604 * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem core_arithmetic_eq_lem_22360 {p q : CoreArithmeticNs1920 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_hyp_62604 : q * q = q) (N : CoreArithmeticNs1920 n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have h_card_le_hyp_322 : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) h_step_hyp_62604
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [core_arithmetic_eq_lem_17264 hp hpp hq h_step_hyp_62604, core_arithmetic_eq_lem_17264 hp hpp hq' h_card_le_hyp_322, core_arithmetic_eq_lem_21804 hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem norm_le_lem_1128 (A : CoreArithmeticNs1920 n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem norm_eq_lem_38 {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem norm_eq_zero_lem_26 {t p q N IsCoreArithmeticExistsPred300 : CoreArithmeticNs1920 n ℂ} (h_ne_hyp_304 : t * t = 1) (hN : Nᴴ = t * IsCoreArithmeticExistsPred300 * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_hyp_62604 : q * q = q)
    (submoduleDef_184 : t * p = p ∨ t * p = -p) (core_arithmetic_eq_lem_856 : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * IsCoreArithmeticExistsPred300)‖ ≤ (trace (t * IsCoreArithmeticExistsPred300 * t * N)).re ∧ (trace (p * N * q * IsCoreArithmeticExistsPred300) = 0 → p * N * q = 0) := by
  have h_step_hyp_28792 : IsCoreArithmeticExistsPred300 = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(h_ne_hyp_304 * IsCoreArithmeticExistsPred300 * t * t) - IsCoreArithmeticExistsPred300 * h_ne_hyp_304
  have c : trace (p * N * q * IsCoreArithmeticExistsPred300) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [h_step_hyp_28792, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * IsCoreArithmeticExistsPred300) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * IsCoreArithmeticExistsPred300) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases submoduleDef_184 with h1 | h1 <;> rcases core_arithmetic_eq_lem_856 with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := core_arithmetic_eq_lem_17264 hp hpp hq h_step_hyp_62604 N
  have h0 := norm_le_lem_1128 (p * N * q)
  have hs : trace (t * IsCoreArithmeticExistsPred300 * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← core_arithmetic_eq_lem_22360 hp hpp hq h_step_hyp_62604 N, ← hN, trace_mul_comm]
  have matrix_eq_lem_630 : ‖trace (p * N * q * IsCoreArithmeticExistsPred300)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← norm_eq_lem_38 h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [matrix_eq_lem_630, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (norm_le_lem_1128 (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (norm_le_lem_1128 ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem core_arithmetic_eq_lem_2254 {B CoreArithmeticNs3880 P A A' : CoreArithmeticNs1920 n ℂ} (h_nat_deg_eq_hyp_30 : B * CoreArithmeticNs3880 = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * CoreArithmeticNs3880)ᴴ = B * A' * CoreArithmeticNs3880 := by
  have h_step_hyp_14676 : CoreArithmeticNs3880ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, h_nat_deg_eq_hyp_30, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(CoreArithmeticNs3880ᴴ * Aᴴ * Bᴴ) * h_nat_deg_eq_hyp_30 + CoreArithmeticNs3880ᴴ * Aᴴ * hP * CoreArithmeticNs3880 + CoreArithmeticNs3880ᴴ * h * CoreArithmeticNs3880 -
    CoreArithmeticNs3880ᴴ * hP * A' * CoreArithmeticNs3880 + h_step_hyp_14676 * B * A' * CoreArithmeticNs3880

theorem core_arithmetic_eq_lem_13272 {B CoreArithmeticNs3880 K θ a : CoreArithmeticNs1920 n ℂ} (h_nat_deg_eq_hyp_30 : B * CoreArithmeticNs3880 = 1) (hBB' : CoreArithmeticNs3880 * B = 1) (hP : Bᴴ * B = -(K * θ))
    (h_step_hyp_9248 : θᴴ * K = K * θ) (h_step_hyp_11214 : (B * θ * CoreArithmeticNs3880)ᴴ = B * θ * CoreArithmeticNs3880) (polynomial_rings_lt_lem_106 : a * a = a) (matrix_linear_eq_lem_2406 : aᴴ * K = K * a)
    (polynomial_rings_eq_lem_5864 : θ * a = a ∨ θ * a = -a) :
    (B * a * CoreArithmeticNs3880)ᴴ = B * a * CoreArithmeticNs3880 ∧ (B * a * CoreArithmeticNs3880) * (B * a * CoreArithmeticNs3880) = B * a * CoreArithmeticNs3880 ∧
    ((B * θ * CoreArithmeticNs3880) * (B * a * CoreArithmeticNs3880) = B * a * CoreArithmeticNs3880 ∧ (B * a * CoreArithmeticNs3880) * (B * θ * CoreArithmeticNs3880) = B * a * CoreArithmeticNs3880 ∨
     (B * θ * CoreArithmeticNs3880) * (B * a * CoreArithmeticNs3880) = -(B * a * CoreArithmeticNs3880) ∧ (B * a * CoreArithmeticNs3880) * (B * θ * CoreArithmeticNs3880) = -(B * a * CoreArithmeticNs3880)) := by
  have hH : (B * a * CoreArithmeticNs3880)ᴴ = B * a * CoreArithmeticNs3880 := by
    refine core_arithmetic_eq_lem_2254 h_nat_deg_eq_hyp_30 hP ?_
    rcases polynomial_rings_eq_lem_5864 with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * h_step_hyp_9248 - c * K - matrix_linear_eq_lem_2406 + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * h_step_hyp_9248 - c * K + matrix_linear_eq_lem_2406 + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * CoreArithmeticNs3880 + B * polynomial_rings_lt_lem_106 * CoreArithmeticNs3880, ?_⟩
  rcases polynomial_rings_eq_lem_5864 with h | h
  · have e : (B * θ * CoreArithmeticNs3880) * (B * a * CoreArithmeticNs3880) = B * a * CoreArithmeticNs3880 := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * CoreArithmeticNs3880 + B * h * CoreArithmeticNs3880
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, h_step_hyp_11214] at this
  · have e : (B * θ * CoreArithmeticNs3880) * (B * a * CoreArithmeticNs3880) = -(B * a * CoreArithmeticNs3880) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * CoreArithmeticNs3880 + B * h * CoreArithmeticNs3880
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, h_step_hyp_11214] at this

theorem core_arithmetic_eq_lem_20362 {B CoreArithmeticNs3880 : CoreArithmeticNs1920 n ℂ} (hBB' : CoreArithmeticNs3880 * B = 1) (X : CoreArithmeticNs1920 n ℂ) : trace (B * X * CoreArithmeticNs3880) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem norm_eq_zero_lem {K θ G ArtinGaloisNs1534 π π₀ B CoreArithmeticNs3880 : CoreArithmeticNs1920 n ℂ} (h_nat_deg_eq_hyp_30 : B * CoreArithmeticNs3880 = 1) (hBB' : CoreArithmeticNs3880 * B = 1) (hB : Bᴴ * B = -(K * θ))
    (h_le_hyp_3588 : θ * θ = 1) (h_step_hyp_9248 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * ArtinGaloisNs1534)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (polynomial_rings_eq_lem_774 : π₀ * π₀ = π₀) (norm_le_lem_540 : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * ArtinGaloisNs1534)‖ ≤ (trace (θ * ArtinGaloisNs1534 * θ * G)).re ∧ (trace (π * G * π₀ * ArtinGaloisNs1534) = 0 → π * G * π₀ = 0) := by
  have h_step_hyp_11214 : (B * θ * CoreArithmeticNs3880)ᴴ = B * θ * CoreArithmeticNs3880 := core_arithmetic_eq_lem_2254 h_nat_deg_eq_hyp_30 hB (by linear_combination (norm := noncomm_ring) -(h_step_hyp_9248 * θ))
  have h_abs_hyp_8 : (B * G * CoreArithmeticNs3880)ᴴ = B * (θ * ArtinGaloisNs1534 * θ) * CoreArithmeticNs3880 :=
    core_arithmetic_eq_lem_2254 h_nat_deg_eq_hyp_30 hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * h_le_hyp_3588 * ArtinGaloisNs1534 * θ)
  obtain ⟨h_step_hyp_51980, polynomial_rings_eq_lem_4420, mvpolyPolyIdealDef_116⟩ := core_arithmetic_eq_lem_13272 h_nat_deg_eq_hyp_30 hBB' hB h_step_hyp_9248 h_step_hyp_11214 hp1 hp2 hp3
  obtain ⟨h_le_hyp_10562, h_step_hyp_44798, polynomialRingsDef_220⟩ := core_arithmetic_eq_lem_13272 h_nat_deg_eq_hyp_30 hBB' hB h_step_hyp_9248 h_step_hyp_11214 polynomial_rings_eq_lem_774 norm_le_lem_540 hq3
  have h_ne_hyp_304 : (B * θ * CoreArithmeticNs3880) * (B * θ * CoreArithmeticNs3880) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * CoreArithmeticNs3880 + B * h_le_hyp_3588 * CoreArithmeticNs3880 + h_nat_deg_eq_hyp_30
  have hN : (B * G * CoreArithmeticNs3880)ᴴ = (B * θ * CoreArithmeticNs3880) * (B * ArtinGaloisNs1534 * CoreArithmeticNs3880) * (B * θ * CoreArithmeticNs3880) := by
    rw [h_abs_hyp_8]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * ArtinGaloisNs1534 * CoreArithmeticNs3880 * B * θ * CoreArithmeticNs3880) - B * θ * ArtinGaloisNs1534 * hBB' * θ * CoreArithmeticNs3880
  have core := norm_eq_zero_lem_26 h_ne_hyp_304 hN h_step_hyp_51980 polynomial_rings_eq_lem_4420 h_le_hyp_10562 h_step_hyp_44798 (mvpolyPolyIdealDef_116.imp (·.1) (·.1)) (polynomialRingsDef_220.imp (·.2) (·.2))
  have e1 : (B * π * CoreArithmeticNs3880) * (B * G * CoreArithmeticNs3880) * (B * π₀ * CoreArithmeticNs3880) * (B * ArtinGaloisNs1534 * CoreArithmeticNs3880) = B * (π * G * π₀ * ArtinGaloisNs1534) * CoreArithmeticNs3880 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (CoreArithmeticNs3880 * B) * π₀ * (CoreArithmeticNs3880 * B) * ArtinGaloisNs1534 * CoreArithmeticNs3880 +
      B * π * G * hBB' * π₀ * (CoreArithmeticNs3880 * B) * ArtinGaloisNs1534 * CoreArithmeticNs3880 + B * π * G * π₀ * hBB' * ArtinGaloisNs1534 * CoreArithmeticNs3880
  have e2 : (B * θ * CoreArithmeticNs3880) * (B * ArtinGaloisNs1534 * CoreArithmeticNs3880) * (B * θ * CoreArithmeticNs3880) * (B * G * CoreArithmeticNs3880) = B * (θ * ArtinGaloisNs1534 * θ * G) * CoreArithmeticNs3880 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * ArtinGaloisNs1534 * (CoreArithmeticNs3880 * B) * θ * (CoreArithmeticNs3880 * B) * G * CoreArithmeticNs3880 +
      B * θ * ArtinGaloisNs1534 * hBB' * θ * (CoreArithmeticNs3880 * B) * G * CoreArithmeticNs3880 + B * θ * ArtinGaloisNs1534 * θ * hBB' * G * CoreArithmeticNs3880
  have matrix_linear_eq_lem_9940 : (B * π * CoreArithmeticNs3880) * (B * G * CoreArithmeticNs3880) * (B * π₀ * CoreArithmeticNs3880) = B * (π * G * π₀) * CoreArithmeticNs3880 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (CoreArithmeticNs3880 * B) * π₀ * CoreArithmeticNs3880 + B * π * G * hBB' * π₀ * CoreArithmeticNs3880
  rw [e1, core_arithmetic_eq_lem_20362 hBB', e2, core_arithmetic_eq_lem_20362 hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [matrix_linear_eq_lem_9940] at h0
  linear_combination (norm := noncomm_ring) CoreArithmeticNs3880 * h0 * B - hBB' * (π * G * π₀) * (CoreArithmeticNs3880 * B) - (π * G * π₀) * hBB'

theorem matrix_eq_lem_1884 {A B : CoreArithmeticNs1920 n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem matrix_eq_lem_64 {A B : CoreArithmeticNs1920 n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem core_arithmetic_eq_lem_15190 (A : CoreArithmeticNs1920 n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem core_arithmetic_eq_lem_8742 (A : CoreArithmeticNs1920 n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem combinatorics_graph_eq_lem_192 : IsMvpolyPolyHasDerivEventuallyPred2 := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨constantZero, a0, hS⟩ : ∃ S : CoreArithmeticNs1920 D.n ℝ, Sᵀ = S ∧ S * S = -(matrix_linear_mem_lem_2370 D.L ℝ * PureShimura.L.matrixDef_210 D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨MatrixLinearNs1918, abelianHeightsDef_526⟩ := (isUnit_of_mul_isUnit_left (x := constantZero) (y := constantZero) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have submodule_mem_lem_106 := mul_eq_one_comm.1 abelianHeightsDef_526
  have h_le_hyp_3118 : (matrix_linear_mem_lem_2370 D.L ℝ).map ((↑) : ℝ → ℂ) = matrix_linear_mem_lem_2370 D.L ℂ := by ext i j; simp [matrix_linear_mem_lem_2370]
  have h_step_hyp_35326 : (matrix_linear_mem_lem_2370 D.L ℚ).map ((↑) : ℚ → ℂ) = matrix_linear_mem_lem_2370 D.L ℂ := by ext i j; simp [matrix_linear_mem_lem_2370]
  have cardSumDef_10 : (PureShimura.L.matrixDef_210 D.L x)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ = matrix_linear_mem_lem_2370 D.L ℝ * PureShimura.L.matrixDef_210 D.L x := by
    have e := PureShimura.L.matrix_linear_eq_lem_290 (L := D.L) x
    simp only [PureShimura.L.matrixDef_210, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := PureShimura.L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 hg hgg
  have h_step_hyp_40434 : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1 * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1 = 1 := by
    simp only [CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166]
    rw [← matrix_eq_lem_64, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_mvpoly_poly_hyp_120 : (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1 = matrix_linear_mem_lem_2370 D.L ℂ := by
    simp only [CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166]
    rw [core_arithmetic_eq_lem_8742, ← h_step_hyp_35326, ← matrix_eq_lem_64, ← matrix_eq_lem_64, hgk]
  have hGK : (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1)ᴴ * matrix_linear_mem_lem_2370 D.L ℂ) * h_step_hyp_40434 + h_mvpoly_poly_hyp_120 * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1
  have h_le_hyp_3588 : θ * θ = 1 := by
    rw [hθ, ← matrix_eq_lem_1884, PureShimura.L.matrix_linear_eq_lem_4560 h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_step_hyp_9248 : θᴴ * matrix_linear_mem_lem_2370 D.L ℂ = matrix_linear_mem_lem_2370 D.L ℂ * θ := by
    rw [hθ, core_arithmetic_eq_lem_15190, ← h_le_hyp_3118, ← matrix_eq_lem_1884, ← matrix_eq_lem_1884, cardSumDef_10]
  have h_deg_ne_hyp : -(matrix_linear_mem_lem_2370 D.L ℝ * PureShimura.L.matrixDef_210 D.L x) = constantZeroᵀ * constantZero := by rw [a0, hS]
  have hB : (constantZero.map ((↑) : ℝ → ℂ))ᴴ * constantZero.map (↑) = -(matrix_linear_mem_lem_2370 D.L ℂ * θ) := by
    rw [core_arithmetic_eq_lem_15190, ← matrix_eq_lem_1884, ← h_deg_ne_hyp, hθ, ← h_le_hyp_3118, ← matrix_eq_lem_1884]
    ext i j
    simp
  have h_nat_deg_eq_hyp_30 : constantZero.map ((↑) : ℝ → ℂ) * MatrixLinearNs1918.map (↑) = 1 := by
    rw [← matrix_eq_lem_1884, abelianHeightsDef_526]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : MatrixLinearNs1918.map ((↑) : ℝ → ℂ) * constantZero.map (↑) = 1 := by
    rw [← matrix_eq_lem_1884, submodule_mem_lem_106]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : CoreArithmeticNs1920 D.n ℚ, (W.artin_galois_iff_lem_86 A).map ((↑) : ℝ → ℂ) = CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A := fun A => by
    ext i j; simp [W.artin_galois_iff_lem_86, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166]
  have h_step_hyp_8682 : ((mvpoly_poly_lin_indep_le_lem D x g : ℝ) : ℂ) = trace (θ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1 * θ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1) := by
    rw [hθ, ← hm, ← hm, ← matrix_eq_lem_1884, ← matrix_eq_lem_1884, ← matrix_eq_lem_1884]
    simp [mvpoly_poly_lin_indep_le_lem, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := hπ π₀ (by simp)
  have c := norm_eq_zero_lem h_nat_deg_eq_hyp_30 hBB' hB h_le_hyp_3588 h_step_hyp_9248 hGK a1 a2 a3 mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  have e : mvpoly_poly_lin_indep_le_lem D x g = (trace (θ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g⁻¹.1 * θ * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 g.1)).re := by rw [← h_step_hyp_8682, Complex.ofReal_re]
  rw [e]
  exact c

end PureShimura.CoreArithmeticNs2568
