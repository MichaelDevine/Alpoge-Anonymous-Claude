import Proofs.General.AuxLemmas407
import Proofs.Matrix.MatrixComplexNorm22
import Proofs.Matrix.MatrixComplexContinuousLe

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace aux_sym_5167.AuxNs5459

open MatrixComplexNs7

variable {N : ℕ}

private def complexDef_169 (x v p q : AuxStruct22 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (q - γ • x)) / (aux_sym_1914 x : ℂ) - 2 * (aux_sym_1914 p : ℂ) * (star x ⬝ᵥ v) / (aux_sym_1914 x : ℂ) ^ 2

private def complexDef_61 (x v w p q u : AuxStruct22 N) (γ : ℂ) : ℂ :=
  2 * (star p ⬝ᵥ (u - γ • v)) / (aux_sym_1914 x : ℂ) - 2 * (star p ⬝ᵥ (q - γ • x)) * (star x ⬝ᵥ v) / (aux_sym_1914 x : ℂ) ^ 2 +
    2 * (aux_sym_1914 p : ℂ) * (star x ⬝ᵥ v) ^ 2 / (aux_sym_1914 x : ℂ) ^ 3 - 2 * (aux_sym_1914 p : ℂ) * (star x ⬝ᵥ w) / (aux_sym_1914 x : ℂ) ^ 2

private def complexDef_48 (x v p q : AuxStruct22 N) (γ : ℂ) : ℝ :=
  (aux_sym_1914 (q - γ • x - (star x ⬝ᵥ v / (aux_sym_1914 x : ℂ)) • p) - aux_decl_566 x v * aux_sym_1914 p) / aux_sym_1914 x

private lemma complex_norm_lem_14 (t α β μ ν : ℂ) (P Q V D : ℝ) (hD : 0 < D) :
    P / D + (2 * (t * α).re / D - P * (2 * (t * β).re) / D ^ 2) +
      ((‖t‖ ^ 2 * Q + 2 * (t ^ 2 * μ).re) / D - 2 * (t * α).re * (2 * (t * β).re) / D ^ 2 +
        P * ((2 * (t * β).re) ^ 2 / D ^ 3 - (‖t‖ ^ 2 * V + 2 * (t ^ 2 * ν).re) / D ^ 2)) =
    P / D + (t * (2 * α / (D : ℂ) - 2 * (P : ℂ) * β / (D : ℂ) ^ 2)).re +
      (t ^ 2 * (2 * μ / (D : ℂ) - 2 * α * β / (D : ℂ) ^ 2 + 2 * (P : ℂ) * β ^ 2 / (D : ℂ) ^ 3 -
        2 * (P : ℂ) * ν / (D : ℂ) ^ 2)).re +
      ‖t‖ ^ 2 * ((Q + ‖β / (D : ℂ)‖ ^ 2 * P - 2 * (β / (D : ℂ) * star α).re - (D * V - ‖β‖ ^ 2) / D ^ 2 * P) / D) := by
  have hD' : D ≠ 0 := hD.ne'
  have aux_sym_4050 : ‖t‖ ^ 2 = t.re * t.re + t.im * t.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_step_6493 : ‖β‖ ^ 2 = β.re * β.re + β.im * β.im := by rw [Complex.sq_norm, Complex.normSq_apply]
  have h_step_394 : ‖β / (D : ℂ)‖ ^ 2 = (β.re * β.re + β.im * β.im) / D ^ 2 := by
    rw [norm_div, div_pow, h_step_6493, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [aux_sym_4050, h_step_6493, h_step_394, show t ^ 2 = t * t by ring, show β ^ 2 = β * β by ring, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

private lemma aux_le_lem_3570 (N : ℕ) (M m : ℝ) (hm : 0 < m) : ∃ K s₀ : ℝ, 0 ≤ K ∧ 0 < s₀ ∧
    ∀ (x v w r p q u k : AuxStruct22 N) (γ t : ℂ), ‖x‖ ≤ M → ‖v‖ ≤ M → ‖w‖ ≤ M → ‖r‖ ≤ M → m ≤ aux_sym_1914 x → ‖t‖ ≤ s₀ →
      aux_sym_1914 (p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r)) /
              aux_sym_1914 (x + t • v + t ^ 2 • w + t ^ 3 • r) ≤
        aux_sym_1914 p / aux_sym_1914 x + (t * complexDef_169 x v p q γ).re + (t ^ 2 * complexDef_61 x v w p q u γ).re +
          ‖t‖ ^ 2 * complexDef_48 x v p q γ + K * ‖t‖ ^ 3 * (aux_sym_1914 p + aux_sym_1914 q + aux_sym_1914 u + aux_sym_1914 k + ‖γ‖ ^ 2) := by
  obtain ⟨A, h_step_53407⟩ : ∃ A : ℝ, A = N * M ^ 2 := ⟨_, rfl⟩
  have h_step_37854 : 0 ≤ A := by rw [h_step_53407]; positivity
  obtain ⟨K', τ₀, hK', h_step_13602, h_step_7688⟩ :=
    MatrixComplexNs15.aux_le_lem_1298 (K := 8 * (4 + 10 * A) + 32 * A + 1) hm (by positivity)
  refine ⟨K', min τ₀ 1, hK', lt_min h_step_13602 one_pos, ?_⟩
  intro x v w r p q u k γ t hx aux_sym_6589 hw hr h_step_54988 ht
  have aux_sym_799 : ‖t‖ ≤ 1 := ht.trans (min_le_right _ _)
  have h_step_41871 : ‖t‖ ≤ τ₀ := ht.trans (min_le_left _ _)
  have aux_sym_9449 : 0 ≤ ‖t‖ := norm_nonneg t
  have hnx : aux_sym_1914 x ≤ A := h_step_53407 ▸ le_of_norm_lem_5 hx
  have h_step_48919 : aux_sym_1914 v ≤ A := h_step_53407 ▸ le_of_norm_lem_5 aux_sym_6589
  have h_step_36821 : aux_sym_1914 w ≤ A := h_step_53407 ▸ le_of_norm_lem_5 hw
  have hnr : aux_sym_1914 r ≤ A := h_step_53407 ▸ le_of_norm_lem_5 hr
  have hnum : p + t • q + t ^ 2 • u + t ^ 3 • k - (t * γ) • (x + t • v + t ^ 2 • w + t ^ 3 • r) =
      p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r) := by
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hnum]
  set G := ‖γ‖ ^ 2 with hG
  set S := aux_sym_1914 p + aux_sym_1914 q + aux_sym_1914 u + aux_sym_1914 k + G with hS
  have h_step_41509 : 0 ≤ G := sq_nonneg _
  have hp0 := aux_sym_6697 p
  have aux_sym_2439 := aux_sym_6697 q
  have hu0 := aux_sym_6697 u
  have aux_sym_6142 := aux_sym_6697 k
  have hS0 : 0 ≤ S := by positivity
  have h_step_5078 : G * A ≤ A * S := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) h_step_37854
  have hγx : aux_sym_1914 (γ • x) ≤ G * A := by rw [aux_eq_lem_2454]; exact mul_le_mul_of_nonneg_left hnx h_step_41509
  have h_step_35519 : aux_sym_1914 (γ • v) ≤ G * A := by rw [aux_eq_lem_2454]; exact mul_le_mul_of_nonneg_left h_step_48919 h_step_41509
  have h_step_49650 : aux_sym_1914 (γ • w) ≤ G * A := by rw [aux_eq_lem_2454]; exact mul_le_mul_of_nonneg_left h_step_36821 h_step_41509
  have h_step_13777 : aux_sym_1914 ((t * γ) • r) ≤ G * A := by
    rw [aux_eq_lem_2454, norm_mul, mul_pow]
    have : ‖t‖ ^ 2 ≤ 1 := by nlinarith
    calc ‖t‖ ^ 2 * G * aux_sym_1914 r ≤ 1 * G * A :=
          mul_le_mul (mul_le_mul_of_nonneg_right this h_step_41509) hnr (aux_sym_6697 r) (by positivity)
      _ = G * A := by ring
  have h1 : aux_sym_1914 (q - γ • x) ≤ 2 * aux_sym_1914 q + 2 * (G * A) := by linarith [aux_le_lem_1588 q (γ • x)]
  have h2 : aux_sym_1914 (u - γ • v) ≤ 2 * aux_sym_1914 u + 2 * (G * A) := by linarith [aux_le_lem_1588 u (γ • v)]
  have h3 : aux_sym_1914 (k - γ • w - (t * γ) • r) ≤ 4 * aux_sym_1914 k + 6 * (G * A) := by
    linarith [aux_le_lem_1588 (k - γ • w) ((t * γ) • r), aux_le_lem_1588 k (γ • w)]
  have h_step_109 : 0 ≤ A * S := mul_nonneg h_step_37854 hS0
  have h_step_14496 : aux_sym_1914 p + aux_sym_1914 (q - γ • x) + aux_sym_1914 (u - γ • v) + aux_sym_1914 (k - γ • w - (t * γ) • r) ≤ (4 + 10 * A) * S := by
    have e : (4 + 10 * A) * S = 4 * S + 10 * (A * S) := by ring
    rw [e]; linarith
  have h_step_50008 : aux_sym_1914 p + aux_sym_1914 (q - γ • x) ≤ (4 + 10 * A) * S := by
    linarith [aux_sym_6697 (u - γ • v), aux_sym_6697 (k - γ • w - (t * γ) • r)]
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = 8 * (4 + 10 * A) + 32 * A + 1 := ⟨_, rfl⟩
  rw [← hK₀] at h_step_7688
  have hCS : 0 ≤ (4 + 10 * A) * S := by positivity
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℝ, N₃ = aux_sym_1914 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) -
      (aux_sym_1914 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
        (‖t‖ ^ 2 * aux_sym_1914 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re)) := ⟨_, rfl⟩
  have aux_sym_2971 := MatrixComplexNs15.norm_le_of_complex_lem_130 p (q - γ • x) (u - γ • v) (k - γ • w - (t * γ) • r) t aux_sym_799
  rw [← hN₃] at aux_sym_2971
  obtain ⟨d₃, hd₃⟩ : ∃ d₃ : ℝ, d₃ = aux_sym_1914 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (aux_sym_1914 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * aux_sym_1914 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re)) := ⟨_, rfl⟩
  have aux_sym_1682 := MatrixComplexNs15.norm_le_of_complex_lem_130 x v w r t aux_sym_799
  rw [← hd₃] at aux_sym_1682
  have aux_sym_8919 : ∀ z : ℂ, ∀ a b : AuxStruct22 N, ∀ j : ℕ, |2 * (z ^ j * (star a ⬝ᵥ b)).re| ≤ 2 * ‖z‖ ^ j * (aux_sym_1914 a + aux_sym_1914 b) := by
    intro z a b j
    rw [abs_mul, abs_two, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 2)
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (norm_le_lem_98 a b) (by positivity)
  have h_step_36103 := aux_sym_8919 t p (q - γ • x) 1
  have h_step_32956 := aux_sym_8919 t p (u - γ • v) 2
  have h_step_32895 := aux_sym_8919 t x v 1
  have h_step_17138 := aux_sym_8919 t x w 2
  simp only [pow_one] at h_step_36103 h_step_32895
  have aux_sym_393 : 0 ≤ ‖t‖ ^ 3 := by positivity
  have h_step_36891 : 0 ≤ ‖t‖ ^ 2 := by positivity
  have hx0 := aux_sym_6697 x
  have aux_sym_10642 := aux_sym_6697 v
  obtain ⟨aux_sym_2308, h_step_19333⟩ : ∃ aux_sym_2308 : ℝ, aux_sym_2308 = (4 + 10 * A) * S := ⟨_, rfl⟩
  rw [← h_step_19333] at h_step_14496 h_step_50008 hCS
  have hK1 : 8 * aux_sym_2308 ≤ K₀ * S := by
    have e : K₀ * S = 8 * aux_sym_2308 + 32 * (A * S) + S := by rw [hK₀, h_step_19333]; ring
    rw [e]; linarith
  have h_step_18602 : 2 * aux_sym_2308 ≤ K₀ * S := by linarith
  have hK2 : 4 * A ≤ K₀ := by rw [hK₀]; linarith
  have hp1 : aux_sym_1914 p ≤ K₀ * S := by linarith
  have h_step_18057 : aux_sym_1914 p + aux_sym_1914 (q - γ • x) + aux_sym_1914 (u - γ • v) ≤ aux_sym_2308 := by
    linarith [aux_sym_6697 (k - γ • w - (t * γ) • r)]
  have hm1 := mul_le_mul_of_nonneg_left h_step_50008 aux_sym_9449
  have h_step_16459 := mul_le_mul_of_nonneg_left h_step_18602 aux_sym_9449
  have aux_sym_3668 := mul_le_mul_of_nonneg_left h_step_18057 h_step_36891
  have h_step_41796 := mul_le_mul_of_nonneg_left h_step_18602 h_step_36891
  have aux_sym_1236 := mul_le_mul_of_nonneg_left h_step_14496 aux_sym_393
  have h_step_4495 := mul_le_mul_of_nonneg_left hK1 aux_sym_393
  have hxv : aux_sym_1914 x + aux_sym_1914 v ≤ 2 * A := by linarith
  have aux_sym_1538 := mul_le_mul_of_nonneg_left hxv aux_sym_9449
  have h_step_47959 := mul_le_mul_of_nonneg_left hK2 aux_sym_9449
  have hxw : aux_sym_1914 v + 2 * (aux_sym_1914 x + aux_sym_1914 w) ≤ 5 * A := by linarith
  have aux_sym_5488 := mul_le_mul_of_nonneg_left hxw h_step_36891
  have h_step_54728 : 5 * A * ‖t‖ ^ 2 ≤ K₀ * ‖t‖ ^ 2 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) h_step_36891
  have h_step_48312 : aux_sym_1914 x + aux_sym_1914 v + aux_sym_1914 w + aux_sym_1914 r ≤ 4 * A := by linarith
  have h_step_56180 := mul_le_mul_of_nonneg_left h_step_48312 aux_sym_393
  have h_step_18527 : 32 * A * ‖t‖ ^ 3 ≤ K₀ * ‖t‖ ^ 3 := mul_le_mul_of_nonneg_right (by rw [hK₀]; linarith) aux_sym_393
  obtain ⟨hpos, aux_sym_7917⟩ := h_step_7688 (aux_sym_1914 p) (2 * (t * (star p ⬝ᵥ (q - γ • x))).re)
    (‖t‖ ^ 2 * aux_sym_1914 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) N₃
    (aux_sym_1914 x) (2 * (t * (star x ⬝ᵥ v)).re) (‖t‖ ^ 2 * aux_sym_1914 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) d₃ S ‖t‖ hS0 aux_sym_9449 h_step_41871 h_step_54988
    (by rw [abs_of_nonneg hp0]; exact hp1)
    (by refine h_step_36103.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_step_36891, abs_of_nonneg (aux_sym_6697 _)]
      have := mul_nonneg h_step_36891 hp0
      have := mul_nonneg h_step_36891 (aux_sym_6697 (q - γ • x))
      linarith)
    (by refine aux_sym_2971.trans ?_; linarith)
    (by refine h_step_32895.trans ?_; linarith)
    (by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg h_step_36891, abs_of_nonneg aux_sym_10642]
      linarith)
    (by refine aux_sym_1682.trans ?_; linarith)
  have hsum : aux_sym_1914 p + 2 * (t * (star p ⬝ᵥ (q - γ • x))).re +
      (‖t‖ ^ 2 * aux_sym_1914 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) + N₃ =
      aux_sym_1914 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) := by
    rw [hN₃]; ring
  have h_step_49687 : aux_sym_1914 x + 2 * (t * (star x ⬝ᵥ v)).re + (‖t‖ ^ 2 * aux_sym_1914 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) + d₃ =
      aux_sym_1914 (x + t • v + t ^ 2 • w + t ^ 3 • r) := by
    rw [hd₃]; ring
  rw [hsum, h_step_49687] at aux_sym_7917
  have hx' : 0 < aux_sym_1914 x := hm.trans_le h_step_54988
  have h_step_21305 : complexDef_48 x v p q γ = (aux_sym_1914 (q - γ • x) + ‖star x ⬝ᵥ v / (aux_sym_1914 x : ℂ)‖ ^ 2 * aux_sym_1914 p -
      2 * (star x ⬝ᵥ v / (aux_sym_1914 x : ℂ) * star (star p ⬝ᵥ (q - γ • x))).re -
      (aux_sym_1914 x * aux_sym_1914 v - ‖star x ⬝ᵥ v‖ ^ 2) / aux_sym_1914 x ^ 2 * aux_sym_1914 p) / aux_sym_1914 x := by
    rw [complexDef_48, norm_eq_of_complex_lem_26]; rfl
  rw [complexDef_169, complexDef_61, h_step_21305, ← complex_norm_lem_14 t _ _ _ _ _ _ _ _ hx']
  have := le_abs_self (aux_sym_1914 (p + t • (q - γ • x) + t ^ 2 • (u - γ • v) + t ^ 3 • (k - γ • w - (t * γ) • r)) /
      aux_sym_1914 (x + t • v + t ^ 2 • w + t ^ 3 • r) -
      (aux_sym_1914 p / aux_sym_1914 x + (2 * (t * (star p ⬝ᵥ (q - γ • x))).re / aux_sym_1914 x - aux_sym_1914 p * (2 * (t * (star x ⬝ᵥ v)).re) / aux_sym_1914 x ^ 2) +
        ((‖t‖ ^ 2 * aux_sym_1914 (q - γ • x) + 2 * (t ^ 2 * (star p ⬝ᵥ (u - γ • v))).re) / aux_sym_1914 x -
          2 * (t * (star p ⬝ᵥ (q - γ • x))).re * (2 * (t * (star x ⬝ᵥ v)).re) / aux_sym_1914 x ^ 2 +
          aux_sym_1914 p * ((2 * (t * (star x ⬝ᵥ v)).re) ^ 2 / aux_sym_1914 x ^ 3 -
            (‖t‖ ^ 2 * aux_sym_1914 v + 2 * (t ^ 2 * (star x ⬝ᵥ w)).re) / aux_sym_1914 x ^ 2))))
  linarith


private lemma norm_le_lem_159 (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 := by
        gcongr with i; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private lemma le_of_complex_dist_lem_2 {n : ℕ} {C : Cone N n} {T : ℝ} {X : ℂ → AuxStruct22 N} {B L}
    (h : C.auxDef_5547 T X B L) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 / ((N + 1) * max T 1) ^ 2 ≤ aux_sym_1914 (X z) := by
  have h1 : L z 0 ⬝ᵥ X z = 1 := by simpa using (h.1 z hz).2 0 0
  have hL : ‖L z‖ ≤ T := h.2.2.2.2.1 z hz
  have h_step_14704 : ∀ i, ‖L z 0 i‖ ≤ T := fun i => ((norm_le_pi_norm (L z 0) i).trans (norm_le_pi_norm (L z) 0)).trans hL
  have hle : 1 ≤ N * T * ‖X z‖ := by
    calc (1 : ℝ) = ‖L z 0 ⬝ᵥ X z‖ := by simp [h1]
      _ ≤ ∑ i, ‖L z 0 i * X z i‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin N, T * ‖X z‖ := by
          gcongr with i
          rw [norm_mul]
          exact mul_le_mul (h_step_14704 i) (norm_le_pi_norm (X z) i) (norm_nonneg _) ((norm_nonneg _).trans (h_step_14704 i))
      _ = N * T * ‖X z‖ := by simp [mul_assoc]
  have hc : 0 < ((N : ℝ) + 1) * max T 1 := by positivity
  have h_step_38920 : (N : ℝ) * T ≤ (N + 1) * max T 1 := by
    have : T ≤ max T 1 := le_max_left _ _
    have : (1 : ℝ) ≤ max T 1 := le_max_right _ _
    nlinarith [(N.cast_nonneg : (0 : ℝ) ≤ N)]
  have hX : 1 ≤ (N + 1) * max T 1 * ‖X z‖ := by
    nlinarith [norm_nonneg (X z)]
  have hX' : 1 / ((N + 1) * max T 1) ≤ ‖X z‖ := by
    rw [div_le_iff₀ hc]; linarith
  calc 1 / ((N + 1) * max T 1) ^ 2 = (1 / ((N + 1) * max T 1)) ^ 2 := by rw [one_div_pow]
    _ ≤ ‖X z‖ ^ 2 := by gcongr
    _ ≤ aux_sym_1914 (X z) := norm_le_lem_191 _

private lemma continuous_of_complex_lem_25 {f : ℂ → AuxStruct22 N} {z : ℂ} (hf : ContinuousAt f z) :
    ContinuousAt (fun x => aux_sym_1914 (f x)) z :=
  continuous_lem_26.continuousAt.comp hf

private lemma continuous_of_complex_lem_35 {f g : ℂ → AuxStruct22 N} {z : ℂ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) : ContinuousAt (fun x => star (f x) ⬝ᵥ g x) z := by
  unfold dotProduct
  refine tendsto_finsetSum _ fun i _ => ?_
  exact (((continuous_apply i).continuousAt.comp hf).star).mul ((continuous_apply i).continuousAt.comp hg)

private lemma deriv_continuous_of_complex_lem_4 {X V W : ℂ → AuxStruct22 N} {a : ℂ → ℂ} (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1914 (X z)) :
    ContinuousOn (fun z => complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z))
      (closedBall 0 1) ∧
    ContinuousOn (fun z => complexDef_48 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (closedBall 0 1) ∧
    ContinuousOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (closedBall 0 1) := by
  have key : ∀ z ∈ closedBall (0 : ℂ) 1,
      ContinuousAt (fun z => complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) z ∧
      ContinuousAt (fun z => complexDef_48 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) z ∧
      ContinuousAt (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) z := by
    intro z hz
    have h0 : aux_sym_1914 (X z) ≠ 0 := (h_step_54353 z hz).ne'
    have h_step_51736 : (aux_sym_1914 (X z) : ℂ) ≠ 0 := by exact_mod_cast h0
    have aux_sym_8599 : ContinuousAt X z := (hX z hz).continuousAt
    have aux_sym_3048 : ContinuousAt V z := (hV z hz).continuousAt
    have aux_sym_3954 : ContinuousAt W z := (hW z hz).continuousAt
    have h_step_11956 : ContinuousAt (deriv X) z := (hX z hz).deriv.continuousAt
    have h_step_4368 : ContinuousAt (deriv V) z := (hV z hz).deriv.continuousAt
    have h_step_10565 : ContinuousAt (deriv W) z := (hW z hz).deriv.continuousAt
    have ca' : ContinuousAt (deriv a) z := (ha z hz).deriv.continuousAt
    have aux_sym_10766 := continuous_of_complex_lem_25 aux_sym_8599
    have h_step_18419 := continuous_of_complex_lem_25 h_step_11956
    have h_step_33583 := continuous_of_complex_lem_35 aux_sym_8599 aux_sym_3048
    have h_step_55523 := continuous_of_complex_lem_35 aux_sym_8599 aux_sym_3954
    have d1 := continuous_of_complex_lem_35 h_step_11956 (h_step_4368.sub (ca'.smul aux_sym_8599))
    have d2 := continuous_of_complex_lem_35 h_step_11956 (h_step_10565.sub (ca'.smul aux_sym_3048))
    have cn : ContinuousAt (fun x => (aux_sym_1914 (X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp aux_sym_10766
    have cp : ContinuousAt (fun x => (aux_sym_1914 (deriv X x) : ℂ)) z := Complex.continuous_ofReal.continuousAt.comp h_step_18419
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold complexDef_169
      exact ((continuousAt_const.mul d1).div cn h_step_51736).sub
        (((continuousAt_const.mul cp).mul h_step_33583).div (cn.pow 2) (pow_ne_zero 2 h_step_51736))
    · unfold complexDef_61
      exact ((((continuousAt_const.mul d2).div cn h_step_51736).sub
        (((continuousAt_const.mul d1).mul h_step_33583).div (cn.pow 2) (pow_ne_zero 2 h_step_51736))).add
        (((continuousAt_const.mul cp).mul (h_step_33583.pow 2)).div (cn.pow 3) (pow_ne_zero 3 h_step_51736))).sub
        (((continuousAt_const.mul cp).mul h_step_55523).div (cn.pow 2) (pow_ne_zero 2 h_step_51736))
    · unfold complexDef_48 aux_decl_566
      refine ContinuousAt.div ?_ aux_sym_10766 h0
      refine ContinuousAt.sub ?_ (ContinuousAt.mul ?_ h_step_18419)
      · exact continuous_of_complex_lem_25 ((h_step_4368.sub (ca'.smul aux_sym_8599)).sub ((h_step_33583.div cn h_step_51736).smul h_step_11956))
      · exact ((aux_sym_10766.mul (continuous_of_complex_lem_25 aux_sym_3048)).sub (h_step_33583.norm.pow 2)).div (aux_sym_10766.pow 2) (pow_ne_zero 2 h0)
    · exact h_step_18419.div aux_sym_10766 h0
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2.1.continuousWithinAt,
    fun z hz => (key z hz).2.2.1.continuousWithinAt, fun z hz => (key z hz).2.2.2.continuousWithinAt⟩

private lemma integrable_dist_of_complex_lem {E : Type} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ContinuousOn f (closedBall 0 1)) : IntegrableOn f (ball 0 1) :=
  (hf.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall

private lemma integrable_deriv_of_complex_lem_9 {f : ℂ → AuxStruct22 N} (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    IntegrableOn (fun z => aux_sym_1914 (deriv f z)) (ball 0 1) ∧ IntegrableOn (fun z => ‖deriv f z‖ ^ 2) (ball 0 1) := by
  have c : ContinuousOn (deriv f) (closedBall 0 1) := hf.deriv.continuousOn
  exact ⟨integrable_dist_of_complex_lem (continuous_lem_26.comp_continuousOn c),
    integrable_dist_of_complex_lem ((continuous_norm.comp_continuousOn c).pow 2)⟩

private lemma integral_complex_le_lem_2 {T : ℝ} {f : ℂ → AuxStruct22 N} (hf : integralComplexDerivDef_12 T f) :
    ∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv f z) ≤ N * T := by
  obtain ⟨h1, h2⟩ := integrable_deriv_of_complex_lem_9 hf.1
  calc ∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv f z) ≤ ∫ z in ball (0 : ℂ) 1, (N : ℝ) * ‖deriv f z‖ ^ 2 :=
        integral_mono h1 (h2.const_mul _) fun z => norm_le_lem_159 _
    _ = N * ∫ z in ball (0 : ℂ) 1, ‖deriv f z‖ ^ 2 := integral_const_mul _ _
    _ ≤ N * T := mul_le_mul_of_nonneg_left hf.2.2 (Nat.cast_nonneg _)

private lemma of_complex_lem_310 (b : ℝ) (h_step_35232 h_step_39615 : ℂ) (s : ℝ) :
    Real.circleAverage (fun t => b + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re) 0 s = b := by
  set g : ℂ → ℂ := fun t => (b : ℂ) + t * h_step_35232 + t ^ 2 * h_step_39615 with hg
  have hd : Differentiable ℂ g := by fun_prop
  have e : (fun t : ℂ => b + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re) = Complex.reCLM ∘ g := by
    funext t; simp [g]
  rw [e, ContinuousLinearMap.circleAverage_comp_comm _ (hd.continuous.continuousOn.circleIntegrable'),
    hd.diffContOnCl.circleAverage]
  simp [g]

private lemma deriv_eq_of_complex_dist_lem_3 {X V W R Y : ℂ → AuxStruct22 N} (t : ℂ) (hX : AnalyticOnNhd ℂ X (closedBall 0 1))
    (hV : AnalyticOnNhd ℂ V (closedBall 0 1)) (hW : AnalyticOnNhd ℂ W (closedBall 0 1))
    (hR : AnalyticOnNhd ℂ R (closedBall 0 1))
    (hY : ∀ z ∈ closedBall (0 : ℂ) 1, Y z = X z + t • V z + t ^ 2 • W z + t ^ 3 • R z) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    deriv Y z = deriv X z + t • deriv V z + t ^ 2 • deriv W z + t ^ 3 • deriv R z := by
  have aux_sym_1439 : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have heq : Y =ᶠ[𝓝 z] fun z => X z + t • V z + t ^ 2 • W z + t ^ 3 • R z := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hY w (ball_subset_closedBall hw)
  rw [heq.deriv_eq]
  exact ((((hX z aux_sym_1439).differentiableAt.hasDerivAt.add ((hV z aux_sym_1439).differentiableAt.hasDerivAt.const_smul t)).add
    ((hW z aux_sym_1439).differentiableAt.hasDerivAt.const_smul (t ^ 2))).add
      ((hR z aux_sym_1439).differentiableAt.hasDerivAt.const_smul (t ^ 3))).deriv

private lemma integral_complex_lem_4 (a : ℂ → ℂ) (Y : ℂ → AuxStruct22 N) (t : ℂ)
    (hY : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ Y z) (ha : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z) :
    aux_sym_1195 (fun z => exp (-t * a z) • Y z) =
      ∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv Y z - (t * deriv a z) • Y z) / aux_sym_1914 (Y z) := by
  unfold aux_sym_1195
  refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
  have h1 : HasDerivAt (fun z => exp (-t * a z)) (exp (-t * a z) * (-t * deriv a z)) z :=
    ((ha z hz).hasDerivAt.const_mul (-t)).cexp
  have hd : HasDerivAt (fun z => exp (-t * a z) • Y z) (exp (-t * a z) • (deriv Y z - (t * deriv a z) • Y z)) z := by
    convert h1.smul (hY z hz).hasDerivAt using 1
    rw [smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul]
    congr 2
    ring
  simp only [hd.deriv, aux_eq_lem_2454]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (exp_ne_zero _)))

private lemma continuous_exp_of_complex_lem {ρ s : ℝ} {Y : ℂ → ℂ → AuxStruct22 N} {a : ℂ → ℂ}
    (hY : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      AnalyticAt ℂ (fun p : ℂ × ℂ => Y p.1 p.2) (t, z) ∧ Y t z ≠ 0)
    (ha : AnalyticOnNhd ℂ a (closedBall 0 1)) (h_step_3054 : s < ρ) :
    ContinuousOn (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) (sphere 0 s) := by
  rcases lt_or_ge s 0 with hs | hs
  · rw [sphere_eq_empty_of_neg hs]
    exact continuousOn_empty _
  set F : ℂ × ℂ → AuxStruct22 N := fun p => Y p.1 p.2 with h_step_29193
  have hsub : ∀ t ∈ sphere (0 : ℂ) s, t ∈ ball (0 : ℂ) ρ := fun t ht => by
    rw [mem_sphere_zero_iff_norm] at ht
    rw [mem_ball_zero_iff]
    linarith
  have aux_sym_2511 : ∀ t ∈ ball (0 : ℂ) ρ, ∀ z ∈ closedBall (0 : ℂ) 1,
      HasDerivAt (Y t) (fderiv ℂ F (t, z) (0, 1)) z := by
    intro t ht z hz
    have h1 : HasDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ), (1 : ℂ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    exact (hY t ht z hz).1.differentiableAt.hasFDerivAt.comp_hasDerivAt z h1
  have hda : ContinuousOn (deriv a) (closedBall 0 1) := ha.deriv.continuousOn
  set G : ℂ × ℂ → ℝ := fun q => aux_sym_1914 (fderiv ℂ F q (0, 1) - (q.1 * deriv a q.2) • F q) / aux_sym_1914 (F q) with h_step_15761
  have hG : ContinuousOn G (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) := by
    intro q hq
    have h1 : q.1 ∈ ball (0 : ℂ) ρ := hsub _ hq.1
    have h2 : q.2 ∈ closedBall (0 : ℂ) 1 := hq.2
    have hA : AnalyticAt ℂ F q := (hY q.1 h1 q.2 h2).1
    have hFc : ContinuousAt F q := hA.continuousAt
    have h_step_41371 : ContinuousAt (fun q => fderiv ℂ F q (0, 1)) q :=
      hA.fderiv.continuousAt.clm_apply continuousAt_const
    have hac : ContinuousWithinAt (fun q : ℂ × ℂ => deriv a q.2) (sphere (0 : ℂ) s ×ˢ closedBall (0 : ℂ) 1) q :=
      (hda q.2 h2).comp continuousAt_snd.continuousWithinAt (fun q hq => hq.2)
    exact (continuous_lem_26.continuousAt.comp_continuousWithinAt (h_step_41371.continuousWithinAt.sub
      ((continuousAt_fst.continuousWithinAt.mul hac).smul hFc.continuousWithinAt))).div
      (continuous_lem_26.continuousAt.comp_continuousWithinAt hFc.continuousWithinAt)
      (aux_ne_zero_lem_310 (hY q.1 h1 q.2 h2).2)
  obtain ⟨Cb, h_step_8670⟩ := ((isCompact_sphere (0 : ℂ) s).prod (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hG
  have heq : EqOn (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) (fun t => ∫ z in ball (0 : ℂ) 1, G (t, z))
      (sphere 0 s) := by
    intro t ht
    have h_step_30321 := hsub t ht
    simp only
    rw [integral_complex_lem_4 a (Y t) t (fun z hz => (aux_sym_2511 t h_step_30321 z (ball_subset_closedBall hz)).differentiableAt)
      (fun z hz => (ha z (ball_subset_closedBall hz)).differentiableAt)]
    refine setIntegral_congr_fun measurableSet_ball (fun z hz => ?_)
    simp only [h_step_15761, h_step_29193, (aux_sym_2511 t h_step_30321 z (ball_subset_closedBall hz)).deriv]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_of_dominated (bound := fun _ => Cb) (fun t ht => ?_) (fun t ht => ?_) ?_ ?_
  · exact (hG.comp (by fun_prop : Continuous fun z : ℂ => (t, z)).continuousOn
      (fun z hz => ⟨ht, ball_subset_closedBall hz⟩)).aestronglyMeasurable measurableSet_ball
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz => h_step_8670 (t, z) ⟨ht, ball_subset_closedBall hz⟩)
  · exact integrableOn_const
  · exact ae_restrict_of_forall_mem measurableSet_ball (fun z hz =>
      hG.comp (by fun_prop : Continuous fun t : ℂ => (t, z)).continuousOn
        (fun t ht => ⟨ht, ball_subset_closedBall hz⟩))

theorem aux_lem_31606 : integralComplexDerivDef_8 := by
  intro N n C ρ T hρ η hη
  set m : ℝ := 1 / ((N + 1) * max T 1) ^ 2 with h_step_11530
  have hm : 0 < m := by
    have : 0 < ((N : ℝ) + 1) * max T 1 := mul_pos (by positivity) (lt_max_of_lt_right one_pos)
    positivity
  obtain ⟨K, s₀, hK, hs₀, h_step_51422⟩ := aux_le_lem_3570 N T m hm
  set Q : ℝ := K * (4 * N * T + T) with hQ
  have hε : 0 < min ρ (min s₀ (η / (|Q| + 1))) := lt_min hρ (lt_min hs₀ (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hε] with s hs
  obtain ⟨hs0, h_step_11817⟩ := hs
  have h_step_3054 : s < ρ := lt_of_lt_of_le h_step_11817 (min_le_left _ _)
  have h_step_12654 : s ≤ s₀ := (lt_of_lt_of_le h_step_11817 ((min_le_right _ _).trans (min_le_left _ _))).le
  have h_step_1917 : s * Q ≤ η := by
    have h1 : s < η / (|Q| + 1) := lt_of_lt_of_le h_step_11817 ((min_le_right _ _).trans (min_le_right _ _))
    have h2 : s * (|Q| + 1) < η := (lt_div_iff₀ (by positivity)).1 h1
    nlinarith [le_abs_self Q, abs_nonneg Q]
  intro X B L V Y a hF hV hY ha h_step_22780
  obtain ⟨h_step_34781, h_step_42629, h_step_16121, h_step_47151⟩ := hF
  obtain ⟨h_step_46113, W, R, h_step_39649, hR⟩ := hY
  have h_step_54353 : ∀ z ∈ closedBall (0 : ℂ) 1, m ≤ aux_sym_1914 (X z) := fun z hz =>
    le_of_complex_dist_lem_2 ⟨h_step_34781, h_step_42629, h_step_16121, h_step_47151⟩ hz
  have h_step_24650 : ∀ z ∈ closedBall (0 : ℂ) 1, 0 < aux_sym_1914 (X z) := fun z hz => hm.trans_le (h_step_54353 z hz)
  have hcont : ContinuousOn (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) (sphere 0 s) :=
    continuous_exp_of_complex_lem (fun t ht z hz => ⟨(h_step_46113 t ht z hz).1, (h_step_46113 t ht z hz).2.1⟩) ha h_step_3054
  have hint : CircleIntegrable (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) 0 s :=
    hcont.circleIntegrable hs0.le
  refine ⟨hint, ?_⟩
  obtain ⟨hc₁, hc₂, hc₃, hc₀⟩ := deriv_continuous_of_complex_lem_4 h_step_42629.1 hV.1 h_step_39649.1 ha h_step_24650
  set h_step_35232 : ℂ := ∫ z in ball (0 : ℂ) 1, complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) with hℓ₁
  set h_step_39615 : ℂ := ∫ z in ball (0 : ℂ) 1,
    complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z) with hℓ₂
  set b : ℝ := aux_sym_1195 X + s ^ 2 * (integralComplexDerivDef_10 X V a + η) with hb
  have aux_sym_5150 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ a z := fun z hz =>
    (ha z (ball_subset_closedBall hz)).differentiableAt
  have hI₁ : IntegrableOn (fun z => complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_dist_of_complex_lem hc₁
  have hI₂ : IntegrableOn
      (fun z => complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)) (ball 0 1) :=
    integrable_dist_of_complex_lem hc₂
  have hI₃ : IntegrableOn (fun z => complexDef_48 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)) (ball 0 1) :=
    integrable_dist_of_complex_lem hc₃
  have hI₀ : IntegrableOn (fun z => aux_sym_1914 (deriv X z) / aux_sym_1914 (X z)) (ball 0 1) :=
    integrable_dist_of_complex_lem hc₀
  have h_step_42568 : IntegrableOn (fun z => ‖deriv a z‖ ^ 2) (ball 0 1) :=
    integrable_dist_of_complex_lem ((ha.deriv.continuousOn).norm.pow 2)
  have key : ∀ t ∈ sphere (0 : ℂ) |s|, (aux_sym_1195 fun z => exp (-t * a z) • Y t z) ≤
      b + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re := by
    intro t ht
    have aux_sym_1270 : ‖t‖ = s := by rwa [mem_sphere_zero_iff_norm, abs_of_pos hs0] at ht
    have h_step_30321 : t ∈ ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, aux_sym_1270]; exact h_step_3054
    obtain ⟨hRb, h_step_5948, -, -⟩ := hR t h_step_30321
    have h_step_53363 : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (Y t) z := fun z hz =>
      ((h_step_46113 t h_step_30321 z (ball_subset_closedBall hz)).1.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
    rw [integral_complex_lem_4 a (Y t) t h_step_53363 aux_sym_5150]
    have hIS := integrable_deriv_of_complex_lem_9 h_step_42629.1
    have h_step_35080 := integrable_deriv_of_complex_lem_9 hV.1
    have h_step_25859 := integrable_deriv_of_complex_lem_9 h_step_39649.1
    have hIR := integrable_deriv_of_complex_lem_9 hRb.1
    have aux_sym_2202 : ∀ z ∈ ball (0 : ℂ) 1, aux_sym_1914 (deriv (Y t) z - (t * deriv a z) • Y t z) / aux_sym_1914 (Y t z) ≤
        aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) + (t * complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
          (t ^ 2 * complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
          ‖t‖ ^ 2 * complexDef_48 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
          K * ‖t‖ ^ 3 * (aux_sym_1914 (deriv X z) + aux_sym_1914 (deriv V z) + aux_sym_1914 (deriv W z) + aux_sym_1914 (deriv (R t) z) +
            ‖deriv a z‖ ^ 2) := by
      intro z hz
      have aux_sym_1439 := ball_subset_closedBall hz
      rw [deriv_eq_of_complex_dist_lem_3 t h_step_42629.1 hV.1 h_step_39649.1 hRb.1 h_step_5948 hz, h_step_5948 z aux_sym_1439]
      exact h_step_51422 _ _ _ _ _ _ _ _ _ _ (h_step_42629.2.1 z aux_sym_1439) (hV.2.1 z aux_sym_1439) (h_step_39649.2.1 z aux_sym_1439) (hRb.2.1 z aux_sym_1439)
        (h_step_54353 z aux_sym_1439) (aux_sym_1270 ▸ h_step_12654)
    have aux_sym_8919 : ∀ (c : ℂ) (f : ℂ → ℂ), IntegrableOn f (ball 0 1) →
        ∫ z in ball (0 : ℂ) 1, (c * f z).re = (c * ∫ z in ball (0 : ℂ) 1, f z).re := by
      intro c f hf
      rw [← integral_const_mul]
      exact integral_re (hf.const_mul c)
    calc (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv (Y t) z - (t * deriv a z) • Y t z) / aux_sym_1914 (Y t z))
        ≤ ∫ z in ball (0 : ℂ) 1, (aux_sym_1914 (deriv X z) / aux_sym_1914 (X z) +
            (t * complexDef_169 (X z) (V z) (deriv X z) (deriv V z) (deriv a z)).re +
            (t ^ 2 * complexDef_61 (X z) (V z) (W z) (deriv X z) (deriv V z) (deriv W z) (deriv a z)).re +
            ‖t‖ ^ 2 * complexDef_48 (X z) (V z) (deriv X z) (deriv V z) (deriv a z) +
            K * ‖t‖ ^ 3 * (aux_sym_1914 (deriv X z) + aux_sym_1914 (deriv V z) + aux_sym_1914 (deriv W z) + aux_sym_1914 (deriv (R t) z) +
              ‖deriv a z‖ ^ 2)) := by
          refine integral_mono_of_nonneg ?_ ?_ ?_
          · exact ae_restrict_of_forall_mem measurableSet_ball fun z _ =>
              div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (Finset.sum_nonneg fun i _ => by positivity)
          · exact ((((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add
              (hI₃.const_mul _)).add ((((((hIS.1.add h_step_35080.1).add h_step_25859.1).add hIR.1).add h_step_42568)).const_mul _))
          · exact ae_restrict_of_forall_mem measurableSet_ball aux_sym_2202
      _ = aux_sym_1195 X + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re + ‖t‖ ^ 2 * integralComplexDerivDef_10 X V a +
            K * ‖t‖ ^ 3 * ((∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) := by
          rw [integral_add, integral_add, integral_add, integral_add, integral_const_mul, integral_const_mul,
            integral_add, integral_add, integral_add, integral_add, aux_sym_8919 t _ hI₁, aux_sym_8919 (t ^ 2) _ hI₂]
          · rfl
          all_goals first
            | exact hI₀ | exact (hI₁.const_mul t).re | exact (hI₂.const_mul (t ^ 2)).re
            | exact hI₃.const_mul _ | exact hIS.1 | exact h_step_35080.1 | exact h_step_25859.1 | exact hIR.1 | exact h_step_42568
            | exact hIS.1.add h_step_35080.1 | exact (hIS.1.add h_step_35080.1).add h_step_25859.1 | exact ((hIS.1.add h_step_35080.1).add h_step_25859.1).add hIR.1
            | exact (((((hIS.1.add h_step_35080.1).add h_step_25859.1).add hIR.1).add h_step_42568)).const_mul _
            | exact hI₀.add (hI₁.const_mul t).re | exact (hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re
            | exact ((hI₀.add (hI₁.const_mul t).re).add (hI₂.const_mul (t ^ 2)).re).add (hI₃.const_mul _)
      _ ≤ b + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re := by
          have h1 := integral_complex_le_lem_2 h_step_42629
          have h2 := integral_complex_le_lem_2 hV
          have h3 := integral_complex_le_lem_2 h_step_39649
          have h4 := integral_complex_le_lem_2 hRb
          rw [aux_sym_1270, hb]
          have h5 : K * s ^ 3 * ((∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv X z)) + (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv V z)) +
              (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv W z)) + (∫ z in ball (0 : ℂ) 1, aux_sym_1914 (deriv (R t) z)) +
              ∫ z in ball (0 : ℂ) 1, ‖deriv a z‖ ^ 2) ≤ K * s ^ 3 * (4 * N * T + T) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          have aux_sym_10106 : K * s ^ 3 * (4 * N * T + T) ≤ s ^ 2 * η := by
            have : K * s ^ 3 * (4 * N * T + T) = s ^ 2 * (s * Q) := by rw [hQ]; ring
            rw [this]; exact mul_le_mul_of_nonneg_left h_step_1917 (by positivity)
          nlinarith
  calc Real.circleAverage (fun t => aux_sym_1195 fun z => exp (-t * a z) • Y t z) 0 s
      ≤ Real.circleAverage (fun t => b + (t * h_step_35232).re + (t ^ 2 * h_step_39615).re) 0 s :=
        Real.circleAverage_mono hint (ContinuousOn.circleIntegrable' (by fun_prop)) key
    _ = b := of_complex_lem_310 b h_step_35232 h_step_39615 s

end aux_sym_5167.AuxNs5459
