import Mathlib
import Proofs.NumberField.NumberFieldMatrixDet60

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix
open scoped ComplexOrder MatrixOrder

section
variable {n : ℕ}

theorem eq_of_complex_lem_777 {q : aux_sym_5046 n ℂ} (hq : qᴴ = q) (h_step_55426 : q * q = q) (A : aux_sym_5046 n ℂ) :
    (A * q) * (A * q)ᴴ = A * q * Aᴴ := by
  rw [conjTranspose_mul, hq]
  linear_combination (norm := noncomm_ring) A * h_step_55426 * Aᴴ

theorem trace_eq_of_complex_lem_3 {p : aux_sym_5046 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (A : aux_sym_5046 n ℂ) :
    trace ((p * A) * (p * A)ᴴ) = trace (p * (A * Aᴴ)) := by
  rw [conjTranspose_mul, hp, show p * A * (Aᴴ * p) = p * (A * Aᴴ) * p by noncomm_ring, trace_mul_cycle, hpp]

theorem trace_eq_of_complex_lem {p q : aux_sym_5046 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_55426 : q * q = q) (N : aux_sym_5046 n ℂ) :
    trace ((p * N * q) * (p * N * q)ᴴ) = trace (p * N * q * Nᴴ) := by
  have e : (p * N * q) * (p * N * q)ᴴ = p * (N * q * Nᴴ) * p := by
    rw [conjTranspose_mul, conjTranspose_mul, hp, hq]
    linear_combination (norm := noncomm_ring) p * N * h_step_55426 * Nᴴ * p
  rw [e, trace_mul_cycle, hpp]
  simp only [mul_assoc]

theorem trace_eq_of_complex_lem_4 {p q : aux_sym_5046 n ℂ} (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_55426 : q * q = q) (N : aux_sym_5046 n ℂ) :
    trace (N * Nᴴ) = trace ((p * N * q) * (p * N * q)ᴴ) + trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) +
      trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
  have hq' : (1 - q)ᴴ = 1 - q := by rw [conjTranspose_sub, conjTranspose_one, hq]
  have h_step_40849 : (1 - q) * (1 - q) = 1 - q := by linear_combination (norm := noncomm_ring) h_step_55426
  have hp' : (1 - p)ᴴ = 1 - p := by rw [conjTranspose_sub, conjTranspose_one, hp]
  have hpp' : (1 - p) * (1 - p) = 1 - p := by linear_combination (norm := noncomm_ring) hpp
  rw [trace_eq_of_complex_lem hp hpp hq h_step_55426, trace_eq_of_complex_lem hp hpp hq' h_step_40849, trace_eq_of_complex_lem_3 hp' hpp', ← trace_add, ← trace_add]
  congr 1
  noncomm_ring

theorem trace_le_of_complex_lem (A : aux_sym_5046 n ℂ) : 0 ≤ trace (A * Aᴴ) := (posSemidef_self_mul_conjTranspose A).trace_nonneg

theorem norm_eq_of_complex_lem_5 {z : ℂ} (h : 0 ≤ z) : ‖z‖ = z.re := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 h
  have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  conv_lhs => rw [e]
  rw [Complex.norm_real, Real.norm_of_nonneg h1]

theorem trace_norm_eq_zero_of_complex_lem_2 {t p q N aux_sym_6224 : aux_sym_5046 n ℂ} (h_step_36891 : t * t = 1) (hN : Nᴴ = t * aux_sym_6224 * t)
    (hp : pᴴ = p) (hpp : p * p = p) (hq : qᴴ = q) (h_step_55426 : q * q = q)
    (aux_sym_5862 : t * p = p ∨ t * p = -p) (aux_sym_626 : q * t = q ∨ q * t = -q) :
    ‖trace (p * N * q * aux_sym_6224)‖ ≤ (trace (t * aux_sym_6224 * t * N)).re ∧ (trace (p * N * q * aux_sym_6224) = 0 → p * N * q = 0) := by
  have h_step_25440 : aux_sym_6224 = t * Nᴴ * t := by
    rw [hN]
    linear_combination (norm := noncomm_ring) -(h_step_36891 * aux_sym_6224 * t * t) - aux_sym_6224 * h_step_36891
  have c : trace (p * N * q * aux_sym_6224) = trace ((t * p) * N * (q * t) * Nᴴ) := by
    rw [h_step_25440, show p * N * q * (t * Nᴴ * t) = (p * N * q * t * Nᴴ) * t by noncomm_ring, trace_mul_comm]
    congr 1
    noncomm_ring
  have key : trace (p * N * q * aux_sym_6224) = trace (p * N * q * Nᴴ) ∨
      trace (p * N * q * aux_sym_6224) = -trace (p * N * q * Nᴴ) := by
    rw [c]
    rcases aux_sym_5862 with h1 | h1 <;> rcases aux_sym_626 with h2 | h2 <;> rw [h1, h2]
    · left; rfl
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · right; rw [← trace_neg]; congr 1; noncomm_ring
    · left; congr 1; noncomm_ring
  have T1 := trace_eq_of_complex_lem hp hpp hq h_step_55426 N
  have h0 := trace_le_of_complex_lem (p * N * q)
  have hs : trace (t * aux_sym_6224 * t * N) = trace ((p * N * q) * (p * N * q)ᴴ) +
      trace ((p * N * (1 - q)) * (p * N * (1 - q))ᴴ) + trace (((1 - p) * N) * ((1 - p) * N)ᴴ) := by
    rw [← trace_eq_of_complex_lem_4 hp hpp hq h_step_55426 N, ← hN, trace_mul_comm]
  have aux_sym_2375 : ‖trace (p * N * q * aux_sym_6224)‖ = (trace ((p * N * q) * (p * N * q)ᴴ)).re := by
    rw [← norm_eq_of_complex_lem_5 h0, T1]
    rcases key with k | k
    · rw [k]
    · rw [k, norm_neg]
  refine ⟨?_, fun z => ?_⟩
  · rw [aux_sym_2375, hs, Complex.add_re, Complex.add_re]
    have a := Complex.nonneg_iff.1 (trace_le_of_complex_lem (p * N * (1 - q)))
    have b := Complex.nonneg_iff.1 (trace_le_of_complex_lem ((1 - p) * N))
    linarith [a.1, b.1]
  · apply trace_mul_conjTranspose_self_eq_zero_iff.1
    rw [T1]
    rcases key with k | k
    · rw [← k, z]
    · rw [← neg_eq_zero, ← k, z]

theorem eq_of_complex_lem_103 {B aux_sym_10649 P A A' : aux_sym_5046 n ℂ} (h_step_45557 : B * aux_sym_10649 = 1) (hP : Bᴴ * B = P) (h : Aᴴ * P = P * A') :
    (B * A * aux_sym_10649)ᴴ = B * A' * aux_sym_10649 := by
  have h_step_12934 : aux_sym_10649ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, h_step_45557, conjTranspose_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  linear_combination (norm := noncomm_ring) -(aux_sym_10649ᴴ * Aᴴ * Bᴴ) * h_step_45557 + aux_sym_10649ᴴ * Aᴴ * hP * aux_sym_10649 + aux_sym_10649ᴴ * h * aux_sym_10649 -
    aux_sym_10649ᴴ * hP * A' * aux_sym_10649 + h_step_12934 * B * A' * aux_sym_10649

theorem eq_of_complex_lem_553 {B aux_sym_10649 K θ a : aux_sym_5046 n ℂ} (h_step_45557 : B * aux_sym_10649 = 1) (hBB' : aux_sym_10649 * B = 1) (hP : Bᴴ * B = -(K * θ))
    (h_step_8129 : θᴴ * K = K * θ) (h_step_9845 : (B * θ * aux_sym_10649)ᴴ = B * θ * aux_sym_10649) (aux_sym_4153 : a * a = a) (aux_sym_2090 : aᴴ * K = K * a)
    (aux_sym_8664 : θ * a = a ∨ θ * a = -a) :
    (B * a * aux_sym_10649)ᴴ = B * a * aux_sym_10649 ∧ (B * a * aux_sym_10649) * (B * a * aux_sym_10649) = B * a * aux_sym_10649 ∧
    ((B * θ * aux_sym_10649) * (B * a * aux_sym_10649) = B * a * aux_sym_10649 ∧ (B * a * aux_sym_10649) * (B * θ * aux_sym_10649) = B * a * aux_sym_10649 ∨
     (B * θ * aux_sym_10649) * (B * a * aux_sym_10649) = -(B * a * aux_sym_10649) ∧ (B * a * aux_sym_10649) * (B * θ * aux_sym_10649) = -(B * a * aux_sym_10649)) := by
  have hH : (B * a * aux_sym_10649)ᴴ = B * a * aux_sym_10649 := by
    refine eq_of_complex_lem_103 h_step_45557 hP ?_
    rcases aux_sym_8664 with h | h
    · have c : aᴴ * θᴴ = aᴴ := by rw [← conjTranspose_mul, h]
      linear_combination (norm := noncomm_ring) aᴴ * h_step_8129 - c * K - aux_sym_2090 + K * h
    · have c : aᴴ * θᴴ = -aᴴ := by rw [← conjTranspose_mul, h, conjTranspose_neg]
      linear_combination (norm := noncomm_ring) aᴴ * h_step_8129 - c * K + aux_sym_2090 + K * h
  refine ⟨hH, by linear_combination (norm := noncomm_ring) B * a * hBB' * a * aux_sym_10649 + B * aux_sym_4153 * aux_sym_10649, ?_⟩
  rcases aux_sym_8664 with h | h
  · have e : (B * θ * aux_sym_10649) * (B * a * aux_sym_10649) = B * a * aux_sym_10649 := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * aux_sym_10649 + B * h * aux_sym_10649
    refine Or.inl ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, hH, h_step_9845] at this
  · have e : (B * θ * aux_sym_10649) * (B * a * aux_sym_10649) = -(B * a * aux_sym_10649) := by
      linear_combination (norm := noncomm_ring) B * θ * hBB' * a * aux_sym_10649 + B * h * aux_sym_10649
    refine Or.inr ⟨e, ?_⟩
    have := congrArg conjTranspose e
    rwa [conjTranspose_mul, conjTranspose_neg, hH, h_step_9845] at this

theorem trace_eq_of_complex_lem_2 {B aux_sym_10649 : aux_sym_5046 n ℂ} (hBB' : aux_sym_10649 * B = 1) (X : aux_sym_5046 n ℂ) : trace (B * X * aux_sym_10649) = trace X := by
  rw [trace_mul_cycle, hBB', one_mul]

theorem trace_norm_eq_zero_of_complex_lem {K θ G aux_sym_5294 π π₀ B aux_sym_10649 : aux_sym_5046 n ℂ} (h_step_45557 : B * aux_sym_10649 = 1) (hBB' : aux_sym_10649 * B = 1) (hB : Bᴴ * B = -(K * θ))
    (h_step_13036 : θ * θ = 1) (h_step_8129 : θᴴ * K = K * θ) (hGK : Gᴴ * K = K * aux_sym_5294)
    (hp1 : π * π = π) (hp2 : πᴴ * K = K * π) (hp3 : θ * π = π ∨ θ * π = -π)
    (aux_sym_1386 : π₀ * π₀ = π₀) (aux_sym_5010 : π₀ᴴ * K = K * π₀) (hq3 : θ * π₀ = π₀ ∨ θ * π₀ = -π₀) :
    ‖trace (π * G * π₀ * aux_sym_5294)‖ ≤ (trace (θ * aux_sym_5294 * θ * G)).re ∧ (trace (π * G * π₀ * aux_sym_5294) = 0 → π * G * π₀ = 0) := by
  have h_step_9845 : (B * θ * aux_sym_10649)ᴴ = B * θ * aux_sym_10649 := eq_of_complex_lem_103 h_step_45557 hB (by linear_combination (norm := noncomm_ring) -(h_step_8129 * θ))
  have h_step_3066 : (B * G * aux_sym_10649)ᴴ = B * (θ * aux_sym_5294 * θ) * aux_sym_10649 :=
    eq_of_complex_lem_103 h_step_45557 hB (by linear_combination (norm := noncomm_ring) -(hGK * θ) + K * h_step_13036 * aux_sym_5294 * θ)
  obtain ⟨h_step_46027, aux_sym_6695, aux_sym_5665⟩ := eq_of_complex_lem_553 h_step_45557 hBB' hB h_step_8129 h_step_9845 hp1 hp2 hp3
  obtain ⟨h_step_37670, h_step_39546, aux_sym_1981⟩ := eq_of_complex_lem_553 h_step_45557 hBB' hB h_step_8129 h_step_9845 aux_sym_1386 aux_sym_5010 hq3
  have h_step_36891 : (B * θ * aux_sym_10649) * (B * θ * aux_sym_10649) = 1 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * θ * aux_sym_10649 + B * h_step_13036 * aux_sym_10649 + h_step_45557
  have hN : (B * G * aux_sym_10649)ᴴ = (B * θ * aux_sym_10649) * (B * aux_sym_5294 * aux_sym_10649) * (B * θ * aux_sym_10649) := by
    rw [h_step_3066]
    linear_combination (norm := noncomm_ring) -(B * θ * hBB' * aux_sym_5294 * aux_sym_10649 * B * θ * aux_sym_10649) - B * θ * aux_sym_5294 * hBB' * θ * aux_sym_10649
  have core := trace_norm_eq_zero_of_complex_lem_2 h_step_36891 hN h_step_46027 aux_sym_6695 h_step_37670 h_step_39546 (aux_sym_5665.imp (·.1) (·.1)) (aux_sym_1981.imp (·.2) (·.2))
  have e1 : (B * π * aux_sym_10649) * (B * G * aux_sym_10649) * (B * π₀ * aux_sym_10649) * (B * aux_sym_5294 * aux_sym_10649) = B * (π * G * π₀ * aux_sym_5294) * aux_sym_10649 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (aux_sym_10649 * B) * π₀ * (aux_sym_10649 * B) * aux_sym_5294 * aux_sym_10649 +
      B * π * G * hBB' * π₀ * (aux_sym_10649 * B) * aux_sym_5294 * aux_sym_10649 + B * π * G * π₀ * hBB' * aux_sym_5294 * aux_sym_10649
  have e2 : (B * θ * aux_sym_10649) * (B * aux_sym_5294 * aux_sym_10649) * (B * θ * aux_sym_10649) * (B * G * aux_sym_10649) = B * (θ * aux_sym_5294 * θ * G) * aux_sym_10649 := by
    linear_combination (norm := noncomm_ring) B * θ * hBB' * aux_sym_5294 * (aux_sym_10649 * B) * θ * (aux_sym_10649 * B) * G * aux_sym_10649 +
      B * θ * aux_sym_5294 * hBB' * θ * (aux_sym_10649 * B) * G * aux_sym_10649 + B * θ * aux_sym_5294 * θ * hBB' * G * aux_sym_10649
  have aux_sym_7858 : (B * π * aux_sym_10649) * (B * G * aux_sym_10649) * (B * π₀ * aux_sym_10649) = B * (π * G * π₀) * aux_sym_10649 := by
    linear_combination (norm := noncomm_ring) B * π * hBB' * G * (aux_sym_10649 * B) * π₀ * aux_sym_10649 + B * π * G * hBB' * π₀ * aux_sym_10649
  rw [e1, trace_eq_of_complex_lem_2 hBB', e2, trace_eq_of_complex_lem_2 hBB'] at core
  refine ⟨core.1, fun z => ?_⟩
  have h0 := core.2 z
  rw [aux_sym_7858] at h0
  linear_combination (norm := noncomm_ring) aux_sym_10649 * h0 * B - hBB' * (π * G * π₀) * (aux_sym_10649 * B) - (π * G * π₀) * hBB'

theorem complex_eq_lem_463 {A B : aux_sym_5046 n ℝ} : (A * B).map ((↑) : ℝ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Complex.ofRealHom)
theorem complex_eq_lem_8 {A B : aux_sym_5046 n ℚ} : (A * B).map ((↑) : ℚ → ℂ) = A.map (↑) * B.map (↑) :=
  Matrix.map_mul (f := Rat.castHom ℂ)
theorem complex_eq_lem_444 (A : aux_sym_5046 n ℝ) : (A.map ((↑) : ℝ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
theorem complex_eq_lem_275 (A : aux_sym_5046 n ℚ) : (A.map ((↑) : ℚ → ℂ))ᴴ = Aᵀ.map (↑) := by
  ext i j; simp [conjTranspose_apply]
end

theorem aux_lem_1330 : auxDef_7544 := by
  intro D g π π₀ θ x hx hg hθ hπ
  dsimp only
  obtain ⟨h3, hpd⟩ : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hx
  obtain ⟨aux_sym_9577, a0, hS⟩ : ∃ S : aux_sym_5046 D.n ℝ, Sᵀ = S ∧ S * S = -(aux_sym_9261 D.L ℝ * aux_sym_6671.L.aux_sym_2332 D.L x) :=
    ⟨CFC.sqrt _, (CFC.sqrt_nonneg _).posSemidef.1, CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg⟩
  obtain ⟨aux_sym_7579, aux_sym_6612⟩ := (isUnit_of_mul_isUnit_left (x := aux_sym_9577) (y := aux_sym_9577) (by rw [hS]; exact hpd.isUnit)).exists_right_inv
  have aux_sym_2837 := mul_eq_one_comm.1 aux_sym_6612
  have h_step_11496 : (aux_sym_9261 D.L ℝ).map ((↑) : ℝ → ℂ) = aux_sym_9261 D.L ℂ := by ext i j; simp [aux_sym_9261]
  have h_step_31141 : (aux_sym_9261 D.L ℚ).map ((↑) : ℚ → ℂ) = aux_sym_9261 D.L ℂ := by ext i j; simp [aux_sym_9261]
  have aux_sym_9582 : (aux_sym_6671.L.aux_sym_2332 D.L x)ᵀ * aux_sym_9261 D.L ℝ = aux_sym_9261 D.L ℝ * aux_sym_6671.L.aux_sym_2332 D.L x := by
    have e := aux_sym_6671.L.aux_eq_lem_351 (L := D.L) x
    simp only [aux_sym_6671.L.aux_sym_2332, pow_two, transpose_add, transpose_one, transpose_smul, transpose_mul, two_smul]
    linear_combination (norm := noncomm_ring) (ad D.L ℝ x)ᵀ * e + (ad D.L ℝ x)ᵀ * e - e * ad D.L ℝ x - e * ad D.L ℝ x
  have hgg : g.1 * g⁻¹.1 = 1 := Units.mul_inv g
  have hgk := aux_sym_6671.L.aux_sym_10576.aux_sym_9261 hg hgg
  have h_step_35702 : aux_sym_10278.aux_sym_9701 g.1 * aux_sym_10278.aux_sym_9701 g⁻¹.1 = 1 := by
    simp only [aux_sym_10278.aux_sym_9701]
    rw [← complex_eq_lem_8, hgg]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_step_41475 : (aux_sym_10278.aux_sym_9701 g.1)ᴴ * aux_sym_9261 D.L ℂ * aux_sym_10278.aux_sym_9701 g.1 = aux_sym_9261 D.L ℂ := by
    simp only [aux_sym_10278.aux_sym_9701]
    rw [complex_eq_lem_275, ← h_step_31141, ← complex_eq_lem_8, ← complex_eq_lem_8, hgk]
  have hGK : (aux_sym_10278.aux_sym_9701 g.1)ᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * aux_sym_10278.aux_sym_9701 g⁻¹.1 := by
    linear_combination (norm := noncomm_ring) -((aux_sym_10278.aux_sym_9701 g.1)ᴴ * aux_sym_9261 D.L ℂ) * h_step_35702 + h_step_41475 * aux_sym_10278.aux_sym_9701 g⁻¹.1
  have h_step_13036 : θ * θ = 1 := by
    rw [hθ, ← complex_eq_lem_463, aux_sym_6671.L.aux_eq_lem_5418 h3]
    exact Matrix.map_one _ (by simp) (by simp)
  have h_step_8129 : θᴴ * aux_sym_9261 D.L ℂ = aux_sym_9261 D.L ℂ * θ := by
    rw [hθ, complex_eq_lem_444, ← h_step_11496, ← complex_eq_lem_463, ← complex_eq_lem_463, aux_sym_9582]
  have h_step_35633 : -(aux_sym_9261 D.L ℝ * aux_sym_6671.L.aux_sym_2332 D.L x) = aux_sym_9577ᵀ * aux_sym_9577 := by rw [a0, hS]
  have hB : (aux_sym_9577.map ((↑) : ℝ → ℂ))ᴴ * aux_sym_9577.map (↑) = -(aux_sym_9261 D.L ℂ * θ) := by
    rw [complex_eq_lem_444, ← complex_eq_lem_463, ← h_step_35633, hθ, ← h_step_11496, ← complex_eq_lem_463]
    ext i j
    simp
  have h_step_45557 : aux_sym_9577.map ((↑) : ℝ → ℂ) * aux_sym_7579.map (↑) = 1 := by
    rw [← complex_eq_lem_463, aux_sym_6612]
    exact Matrix.map_one _ (by simp) (by simp)
  have hBB' : aux_sym_7579.map ((↑) : ℝ → ℂ) * aux_sym_9577.map (↑) = 1 := by
    rw [← complex_eq_lem_463, aux_sym_2837]
    exact Matrix.map_one _ (by simp) (by simp)
  have hm : ∀ A : aux_sym_5046 D.n ℚ, (W.aux_sym_1372 A).map ((↑) : ℝ → ℂ) = aux_sym_10278.aux_sym_9701 A := fun A => by
    ext i j; simp [W.aux_sym_1372, aux_sym_10278.aux_sym_9701]
  have h_step_7629 : ((aux_decl_381 D x g : ℝ) : ℂ) = trace (θ * aux_sym_10278.aux_sym_9701 g⁻¹.1 * θ * aux_sym_10278.aux_sym_9701 g.1) := by
    rw [hθ, ← hm, ← hm, ← complex_eq_lem_463, ← complex_eq_lem_463, ← complex_eq_lem_463]
    simp [aux_decl_381, Matrix.trace]
  obtain ⟨a1, a2, a3⟩ := hπ π (by simp)
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := hπ π₀ (by simp)
  have c := trace_norm_eq_zero_of_complex_lem h_step_45557 hBB' hB h_step_13036 h_step_8129 hGK a1 a2 a3 aux_sym_8407 aux_sym_6691 aux_sym_5404
  have e : aux_decl_381 D x g = (trace (θ * aux_sym_10278.aux_sym_9701 g⁻¹.1 * θ * aux_sym_10278.aux_sym_9701 g.1)).re := by rw [← h_step_7629, Complex.ofReal_re]
  rw [e]
  exact c

end aux_sym_6671.aux_sym_6929
