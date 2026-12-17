import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs6800

lemma aux_sym_7220 {m : ℕ} (ξ : AuxStruct22 m) : 0 ≤ aux_sym_1914 ξ :=
  Finset.sum_nonneg fun j _ => by positivity

lemma aux_sym_9849 {m : ℕ} (ξ : AuxStruct22 m) (i : Fin m) : ‖ξ i‖ ≤ 1 + aux_sym_1914 ξ := by
  have h1 : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ :=
    Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  nlinarith [norm_nonneg (ξ i), sq_nonneg (‖ξ i‖ - 1)]

lemma mvpoly_norm_le_of_complex_lem_11 {m : ℕ} (Q : MvPolynomial (Fin m) ℂ) : ∃ (K : ℝ) (N : ℕ), 1 ≤ K ∧
    ∀ (ξ ζ : AuxStruct22 m) (d : ℝ), 0 ≤ d → d ≤ 1 → (∀ i, ‖ζ i - ξ i‖ ≤ d) →
      ‖MvPolynomial.eval ζ Q‖ ≤ K * (1 + aux_sym_1914 ξ) ^ N ∧
      ‖MvPolynomial.eval ζ Q - MvPolynomial.eval ξ Q‖ ≤ K * (1 + aux_sym_1914 ξ) ^ N * d := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    refine ⟨‖a‖ + 1, 0, by linarith [norm_nonneg a], fun ξ ζ d hd _ _ => ?_⟩
    simp only [MvPolynomial.eval_C, sub_self, norm_zero, pow_zero, mul_one]
    exact ⟨by linarith, by positivity⟩
  | add p q hp hq =>
    obtain ⟨K1, aux_sym_10678, hK1, h1⟩ := hp
    obtain ⟨K2, N2, hK2, h2⟩ := hq
    refine ⟨K1 + K2, aux_sym_10678 + N2, by linarith, fun ξ ζ d hd aux_sym_1538 hζ => ?_⟩
    obtain ⟨a1, aux_sym_8407⟩ := h1 ξ ζ d hd aux_sym_1538 hζ
    obtain ⟨a2, aux_sym_6691⟩ := h2 ξ ζ d hd aux_sym_1538 hζ
    have ht : 1 ≤ 1 + aux_sym_1914 ξ := by linarith [aux_sym_7220 ξ]
    have e1 : (1 + aux_sym_1914 ξ) ^ aux_sym_10678 ≤ (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) := pow_le_pow_right₀ ht (by omega)
    have e2 : (1 + aux_sym_1914 ξ) ^ N2 ≤ (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) := pow_le_pow_right₀ ht (by omega)
    have n1 : 0 ≤ (1 + aux_sym_1914 ξ) ^ aux_sym_10678 := by positivity
    have aux_sym_6544 : 0 ≤ (1 + aux_sym_1914 ξ) ^ N2 := by positivity
    simp only [map_add]
    constructor
    · calc _ ≤ ‖MvPolynomial.eval ζ p‖ + ‖MvPolynomial.eval ζ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) + K2 * (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) := by
          gcongr
          · exact a1.trans (by gcongr)
          · exact a2.trans (by gcongr)
        _ = _ := by ring
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) +
            (MvPolynomial.eval ζ q - MvPolynomial.eval ξ q)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ +
            ‖MvPolynomial.eval ζ q - MvPolynomial.eval ξ q‖ := norm_add_le _ _
        _ ≤ K1 * (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) * d + K2 * (1 + aux_sym_1914 ξ) ^ (aux_sym_10678 + N2) * d := by
          gcongr
          · exact aux_sym_8407.trans (by gcongr)
          · exact aux_sym_6691.trans (by gcongr)
        _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨K1, aux_sym_10678, hK1, h1⟩ := hp
    refine ⟨3 * K1, aux_sym_10678 + 1, by linarith, fun ξ ζ d hd aux_sym_1538 hζ => ?_⟩
    obtain ⟨a1, aux_sym_8407⟩ := h1 ξ ζ d hd aux_sym_1538 hζ
    obtain ⟨a0, -⟩ := h1 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)
    have ht : 1 ≤ 1 + aux_sym_1914 ξ := by linarith [aux_sym_7220 ξ]
    have hi : ‖ζ i‖ ≤ 2 * (1 + aux_sym_1914 ξ) := by
      have := norm_sub_norm_le (ζ i) (ξ i)
      linarith [aux_sym_9849 ξ i, hζ i]
    have hu : 0 ≤ (1 + aux_sym_1914 ξ) ^ aux_sym_10678 := by positivity
    simp only [map_mul, MvPolynomial.eval_X, pow_succ]
    constructor
    · rw [norm_mul]
      calc _ ≤ (K1 * (1 + aux_sym_1914 ξ) ^ aux_sym_10678) * (2 * (1 + aux_sym_1914 ξ)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + aux_sym_1914 ξ) ^ aux_sym_10678 * (1 + aux_sym_1914 ξ) := by positivity
          nlinarith
    · calc _ = ‖(MvPolynomial.eval ζ p - MvPolynomial.eval ξ p) * ζ i +
            MvPolynomial.eval ξ p * (ζ i - ξ i)‖ := by ring_nf
        _ ≤ ‖MvPolynomial.eval ζ p - MvPolynomial.eval ξ p‖ * ‖ζ i‖ +
            ‖MvPolynomial.eval ξ p‖ * ‖ζ i - ξ i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ (K1 * (1 + aux_sym_1914 ξ) ^ aux_sym_10678 * d) * (2 * (1 + aux_sym_1914 ξ)) +
            (K1 * (1 + aux_sym_1914 ξ) ^ aux_sym_10678) * d := by
          gcongr
          exact hζ i
        _ ≤ _ := by
          have : 0 ≤ K1 * (1 + aux_sym_1914 ξ) ^ aux_sym_10678 * d := by positivity
          nlinarith

def shift {n : ℕ} (ξ : AuxStruct22 (n + 1)) (w : ℂ) : AuxStruct22 (n + 1) := ξ + w • Pi.single 0 1

lemma eq_of_complex_lem_201 {n : ℕ} (ξ : AuxStruct22 (n + 1)) (w : ℂ) : shift ξ w 0 = ξ 0 + w := by
  simp [shift]

lemma eq_of_complex_lem_912 {n : ℕ} (ξ : AuxStruct22 (n + 1)) (w : ℂ) (j : Fin n) : shift ξ w j.succ = ξ j.succ := by
  simp [shift, Fin.succ_ne_zero]

lemma aux_eq_lem_4893 {n : ℕ} (ξ : AuxStruct22 (n + 1)) : shift ξ 0 = ξ := by
  simp [shift]

lemma norm_eq_of_complex_lem_33 {n : ℕ} (ξ : AuxStruct22 (n + 1)) (w : ℂ) : ‖shift ξ w - ξ‖ = ‖w‖ := by
  simp [shift, norm_smul, Pi.norm_single]

lemma complex_deriv_lem_131 {n : ℕ} (ξ : AuxStruct22 (n + 1)) : Differentiable ℂ (shift ξ) :=
  (differentiable_id.smul_const _).const_add ξ

lemma le_of_complex_norm_lem_13 {n : ℕ} (ξ : AuxStruct22 (n + 1)) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    1 + aux_sym_1914 (shift ξ w) ≤ 3 * (1 + aux_sym_1914 ξ) := by
  unfold aux_sym_1914
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [eq_of_complex_lem_201, eq_of_complex_lem_912]
  have hs : 0 ≤ ∑ j : Fin n, ‖ξ j.succ‖ ^ 2 := Finset.sum_nonneg fun j _ => by positivity
  have h1 := norm_add_le (ξ 0) w
  have h2 : ‖ξ 0 + w‖ ^ 2 ≤ 2 * ‖ξ 0‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg (ξ 0 + w), norm_nonneg (ξ 0), norm_nonneg w, sq_nonneg (‖ξ 0‖ - ‖w‖)]
  nlinarith

def mvpolyLogEvalDef {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (x : X) : ℝ :=
  Real.log (aux_sym_5167.aux_sym_7962.aux_sym_273 (fun (_ : Fin 1) (y : X) => MvPolynomial.eval (U.p y) U.Δ) x)

lemma mvpoly_norm_eq_lem_2 {X : Type} {n : ℕ} (U : aux_sym_2191 X n) (x : X) :
    mvpolyLogEvalDef U x = 2 * Real.log ‖MvPolynomial.eval (U.p x) U.Δ‖ := by
  simp only [mvpolyLogEvalDef, aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914, Finset.univ_unique, Finset.sum_singleton,
    Real.log_pow]
  push_cast
  ring

lemma of_mvpoly_eval_lem_15 {X : Type} [TopologicalSpace X] {n : ℕ} (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9)
    (hQ : U.AuxNs3221 fun x => MvPolynomial.eval (U.p x) U.Δ) : U.AuxNs670 (mvpolyLogEvalDef U) := by
  refine ⟨1, fun _ y => MvPolynomial.eval (U.p y) U.Δ, fun _ => hQ, fun x hx => ⟨?_, rfl⟩⟩
  simp only [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914, Finset.univ_unique, Finset.sum_singleton]
  exact pow_pos (norm_pos_iff.2 (hU.2.1 x hx)) 2

end AuxNs6800

theorem AuxNs6800 : auxDef_2367 := by
  intro L n X _ U φ hU hφ
  obtain ⟨E, c, hE⟩ := L.pointwise (n + 1) X U Unit (fun _ => φ) hU (fun _ => hφ)
  have h_step_22458 : φ ∈ Submodule.span ℝ (range fun _ : Unit => φ) := Submodule.subset_span ⟨(), rfl⟩
  obtain ⟨hQ, -, -, -, -, -, hα, -, hT⟩ := L.aux_sym_11016 (n + 1) X U hU
  obtain ⟨-, A, aux_sym_2246, hA⟩ := hT φ hφ
  obtain ⟨-, -, h_step_16355, -⟩ := L.aux_sym_8886 (n + 1) X U hU
  obtain ⟨K, N, hK, aux_sym_8159⟩ := AuxNs6800.mvpoly_norm_le_of_complex_lem_11 U.Δ
  have h_step_30515 : 0 < K := by linarith
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = (U.Δ.totalDegree : ℝ) + 1 := ⟨_, rfl⟩
  have h_step_3171 : 0 ≤ K0 := by rw [hK0]; positivity
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * N + A * K0 + c := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = A + 2 * E + 2 := ⟨_, rfl⟩
  refine ⟨M • U.α + (-Lr / 2) • AuxNs6800.mvpolyLogEvalDef U, ?_, ?_⟩
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
      (Submodule.smul_mem _ _ (Submodule.subset_span (AuxNs6800.of_mvpoly_eval_lem_15 U hU (hQ U.Δ))))
  intro a g hg hg0 hfg
  obtain ⟨-, -, C1, aux_sym_9197⟩ := hE φ h_step_22458 (U.aux_sym_198 a * g) hfg
  obtain ⟨K1, hK1⟩ : ∃ K1 : ℝ, K1 = (A * K0 + c) * Real.log 3 + (A + 2 * E) * Real.log 2 + aux_sym_2246 +
      2 * Real.log 16 + 2 * Real.log K := ⟨_, rfl⟩
  refine ⟨hg, hg0, max C1 1 * Real.exp K1, fun x hx => ?_⟩
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = U.p x := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 1 + aux_sym_1914 ξ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ‖MvPolynomial.eval ξ U.Δ‖ := ⟨_, rfl⟩
  have h_step_4630 : 0 < δ := by rw [hδ, hξ]; exact norm_pos_iff.2 (hU.2.1 x hx)
  have aux_sym_799 : 1 ≤ t := by rw [ht]; linarith [AuxNs6800.aux_sym_7220 ξ]
  have h_step_12154 : 0 < t := by linarith
  have h_step_10498 : 1 ≤ t ^ N := one_le_pow₀ aux_sym_799
  have h_step_36597 : δ ≤ K * t ^ N := by
    rw [hδ, ht]; exact (aux_sym_8159 ξ ξ 0 le_rfl zero_le_one (fun j => by simp)).1
  obtain ⟨R, hR⟩ : ∃ R, R = δ / (2 * K * t ^ N) := ⟨_, rfl⟩
  have h_step_8789 : 0 < R := by rw [hR]; positivity
  have h_step_31068 : R ≤ 1 / 2 := by
    rw [hR, div_le_iff₀ (by positivity)]; nlinarith
  have aux_sym_9857 : ∀ ζ ∈ ball ξ R, δ / 2 ≤ ‖MvPolynomial.eval ζ U.Δ‖ := by
    intro ζ hζ
    have hd : ∀ i, ‖ζ i - ξ i‖ ≤ R := fun i => by
      have := norm_le_pi_norm (ζ - ξ) i
      rw [mem_ball, dist_eq_norm] at hζ
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := (aux_sym_8159 ξ ζ R h_step_8789.le (by linarith) hd).2
    have h_step_11496 : K * (1 + aux_sym_1914 ξ) ^ N * R = δ / 2 := by
      rw [hR, ← ht]; field_simp
    have h2 := norm_sub_norm_le (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    have h3 := norm_sub_rev (MvPolynomial.eval ξ U.Δ) (MvPolynomial.eval ζ U.Δ)
    rw [← hδ] at h2
    linarith
  obtain ⟨σ, hσ, hbij⟩ := h_step_16355 (ball ξ R) isOpen_ball (convex_ball ξ R)
    (fun ζ hζ => norm_pos_iff.1 (by linarith [aux_sym_9857 ζ hζ]))
  have hxf : x ∈ U.aux_sym_124 ξ := ⟨hx, hξ.symm⟩
  obtain ⟨i, -, hi⟩ := (hbij ξ (mem_ball_self h_step_8789)).surjOn hxf
  have hs := hσ i
  have hgd : DifferentiableOn ℂ (g ∘ σ i) (ball ξ R) := hg _ _ hs
  have hmaps : ∀ w : ℂ, ‖w‖ < R → AuxNs6800.shift ξ w ∈ ball ξ R := fun w hw => by
    rw [mem_ball, dist_eq_norm, AuxNs6800.norm_eq_of_complex_lem_33]; exact hw
  have hdiff : DifferentiableOn ℂ (fun w => g (σ i (AuxNs6800.shift ξ w))) (ball 0 R) := by
    refine hgd.comp (AuxNs6800.complex_deriv_lem_131 ξ).differentiableOn ?_
    intro w hw; exact hmaps w (by simpa using hw)
  obtain ⟨cc, hcc⟩ : ∃ cc : ℂ, cc = a 0 + ∑ j : Fin n, a j.succ * ξ j.succ - ξ 0 := ⟨_, rfl⟩
  obtain ⟨ρ, h_step_4685, h_step_49983, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < R ∧ ∀ w : ℂ, ‖w‖ = ρ → R / 8 ≤ ‖w - cc‖ := by
    by_cases hc : ‖cc‖ ≤ 3 * R / 8
    · refine ⟨R / 2, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le w cc; linarith
    · refine ⟨R / 4, by positivity, by linarith, fun w hw => ?_⟩
      have := norm_sub_norm_le cc w; rw [norm_sub_rev] at this; linarith
  obtain ⟨h_step_51555, h_step_30749⟩ : ∃ h_step_51555 : ℝ, h_step_51555 = M * Real.log t - Lr * Real.log δ := ⟨_, rfl⟩
  have h_step_14542 : 0 < max C1 1 * Real.exp (K1 + h_step_51555) :=
    mul_pos (lt_max_of_lt_right one_pos) (Real.exp_pos _)
  have h_step_46513 : ∀ w : ℂ, ‖w‖ = ρ →
      ‖g (σ i (AuxNs6800.shift ξ w))‖ ^ 2 ≤ max C1 1 * Real.exp (K1 + h_step_51555) := by
    intro w hw
    have h_step_46549 : AuxNs6800.shift ξ w ∈ ball ξ R := hmaps w (by linarith)
    obtain ⟨h_step_35791, hpy⟩ := hs.2.2 _ h_step_46549
    have aux_sym_4336 : U.aux_sym_198 a (σ i (AuxNs6800.shift ξ w)) = w - cc := by
      simp only [aux_sym_2191.aux_sym_198, hpy, AuxNs6800.eq_of_complex_lem_201, AuxNs6800.eq_of_complex_lem_912, hcc]
      ring
    have hDz := aux_sym_9857 _ h_step_46549
    have h_step_9177 : R / 8 ≤ ‖U.aux_sym_198 a (σ i (AuxNs6800.shift ξ w))‖ := by rw [aux_sym_4336]; exact hρ w hw
    have h_step_12594 : U.α (σ i (AuxNs6800.shift ξ w)) ≤ Real.log 3 + Real.log t := by
      have h3 := AuxNs6800.le_of_complex_norm_lem_13 ξ w (by linarith)
      rw [← Real.log_mul (by norm_num) (by linarith)]
      show Real.log (1 + aux_sym_1914 (U.p (σ i (AuxNs6800.shift ξ w)))) ≤ _
      rw [hpy, ht]
      exact Real.log_le_log
        (by linarith [AuxNs6800.aux_sym_7220 (AuxNs6800.shift ξ w)]) h3
    have h_step_9063 := hA _ h_step_35791
    simp only at h_step_9063
    rw [hpy, ← hK0] at h_step_9063
    have h_step_5525 := aux_sym_9197 _ h_step_35791
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, norm_mul, norm_pow,
      hpy] at h_step_5525
    set aux_sym_1382 := ‖MvPolynomial.eval (AuxNs6800.shift ξ w) U.Δ‖ with h_step_13648
    set F := ‖U.aux_sym_198 a (σ i (AuxNs6800.shift ξ w))‖ with h_step_29193
    set G := ‖g (σ i (AuxNs6800.shift ξ w))‖ with h_step_15761
    set h_step_4913 := U.α (σ i (AuxNs6800.shift ξ w)) with h_step_31826
    set h_step_22595 := φ (σ i (AuxNs6800.shift ξ w)) with h_step_48324
    have aux_sym_2961 : Real.log (δ / 2) ≤ Real.log aux_sym_1382 := Real.log_le_log (by positivity) hDz
    have aux_sym_7560 : Real.log (δ / 2) = Real.log δ - Real.log 2 := Real.log_div h_step_4630.ne' two_ne_zero
    have h_step_27671 : Real.log (R / 8) = Real.log δ - Real.log 16 - Real.log K - N * Real.log t := by
      have : R / 8 = δ / (16 * K * t ^ N) := by rw [hR]; field_simp; ring
      rw [this, Real.log_div h_step_4630.ne' (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) h_step_30515.ne', Real.log_pow]
      ring
    have hp1 : (A : ℝ) * (K0 * h_step_4913) ≤ A * (K0 * (Real.log 3 + Real.log t)) := by gcongr
    have hp2 : (c : ℝ) * h_step_4913 ≤ c * (Real.log 3 + Real.log t) := by gcongr
    have hp3 : (A : ℝ) * Real.log (δ / 2) ≤ A * Real.log aux_sym_1382 := by gcongr
    have key : h_step_22595 + c * h_step_4913 ≤ K1 + h_step_51555 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) := by
      rw [hK1, h_step_30749, hM, hLr, h_step_27671]
      rw [aux_sym_7560] at hp3 ⊢
      nlinarith
    have e1 : Real.exp (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8)) =
        (δ / 2) ^ (2 * E) * (R / 8) ^ 2 := by
      rw [Real.exp_add,
        show (2 : ℝ) * E * Real.log (δ / 2) = ((2 * E : ℕ) : ℝ) * Real.log (δ / 2) by
        push_cast; ring, Real.exp_nat_mul, Real.exp_log (by positivity),
        show (2 : ℝ) * Real.log (R / 8) = ((2 : ℕ) : ℝ) * Real.log (R / 8) by norm_num,
        Real.exp_nat_mul, Real.exp_log (by positivity)]
    have e2 : (δ / 2) ^ (2 * E) * (R / 8) ^ 2 ≤ aux_sym_1382 ^ (2 * E) * F ^ 2 := by gcongr
    have aux_sym_7858 : C1 * Real.exp (h_step_22595 + c * h_step_4913) ≤
        max C1 1 * Real.exp (K1 + h_step_51555 + (2 * E * Real.log (δ / 2) + 2 * Real.log (R / 8))) :=
      mul_le_mul (le_max_left _ _) (Real.exp_le_exp.2 key) (Real.exp_pos _).le
        (lt_max_of_lt_right one_pos).le
    rw [Real.exp_add (K1 + h_step_51555), e1] at aux_sym_7858
    have hP : 0 < aux_sym_1382 ^ (2 * E) * F ^ 2 := by
      have : 0 < F := by linarith
      have : 0 < aux_sym_1382 := by linarith
      positivity
    refine le_of_mul_le_mul_right ?_ hP
    calc G ^ 2 * (aux_sym_1382 ^ (2 * E) * F ^ 2) = (aux_sym_1382 ^ E * (F * G)) ^ 2 := by ring
      _ ≤ C1 * Real.exp (h_step_22595 + c * h_step_4913) := h_step_5525
      _ ≤ _ := aux_sym_7858
      _ ≤ max C1 1 * Real.exp (K1 + h_step_51555) * (aux_sym_1382 ^ (2 * E) * F ^ 2) := by
        rw [mul_assoc]; gcongr
  have h_step_22640 : ρ ≠ 0 := h_step_4685.ne'
  have hm := Complex.norm_le_of_forall_mem_frontier_norm_le
    (f := fun w => g (σ i (AuxNs6800.shift ξ w)))
    (U := ball (0 : ℂ) ρ) isBounded_ball
    (DifferentiableOn.diffContOnCl (hdiff.mono (by
      rw [closure_ball _ h_step_22640]; exact closedBall_subset_ball h_step_49983)))
    (C := Real.sqrt (max C1 1 * Real.exp (K1 + h_step_51555))) (fun z hz => by
      rw [frontier_ball _ h_step_22640, mem_sphere_zero_iff_norm] at hz
      exact (Real.le_sqrt (norm_nonneg _) h_step_14542.le).2 (h_step_46513 z hz))
    (subset_closure (mem_ball_self h_step_4685))
  simp only [AuxNs6800.aux_eq_lem_4893, hi] at hm
  have hfin := pow_le_pow_left₀ (norm_nonneg _) hm 2
  rw [Real.sq_sqrt h_step_14542.le] at hfin
  have hχ : (M • U.α + (-Lr / 2) • AuxNs6800.mvpolyLogEvalDef U) x = h_step_51555 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, AuxNs6800.mvpoly_norm_eq_lem_2, h_step_30749, ht, hδ,
      hξ]
    unfold aux_sym_2191.α
    ring
  rw [hχ, mul_assoc, ← Real.exp_add]
  exact hfin

end aux_sym_5167.aux_sym_7962.AuxNs20
