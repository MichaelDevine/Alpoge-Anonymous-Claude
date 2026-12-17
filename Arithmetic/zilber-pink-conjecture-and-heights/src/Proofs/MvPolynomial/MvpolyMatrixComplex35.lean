import Proofs.MvPolynomial.MvpolyMatrixSubmodule31

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace MvpolyMatrixNs40

theorem aux_lem_17362 {g : ℕ} {c c' : ℝ} {τ : aux_sym_3628 g} (h : AuxNs143 c τ) (hc : c' ≤ c) (hc' : 0 ≤ c') :
    AuxNs143 c' τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hy : ∀ i, 0 ≤ (τ i i).im := fun i => hc'.trans (hc.trans (h2 i))
  refine ⟨h1, fun i => hc.trans (h2 i), fun i j => ?_, fun m => ?_, h5⟩
  · exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans (h3 i j)
  · have : 0 ≤ ∑ i, (τ i i).im * m i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_right hc this).trans (h4 m)

theorem aux_le_lem_6702 {g : ℕ} {c : ℝ} {τ : aux_sym_3628 g} (h : AuxNs143 c τ) (hc : 0 < c) (a b : Fin g) :
    |(τ a b).im| ≤ sumDef_219 τ / c := by
  obtain ⟨-, h2, h3, -, -⟩ := h
  have k : (τ a a).im ≤ sumDef_219 τ :=
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (h2 i)) (Finset.mem_univ a)
  rw [le_div_iff₀ hc, mul_comm]
  exact (h3 a b).trans k

theorem aux_lem_8733 {g : ℕ} (S : Matrix (Fin g) (Fin g) ℝ) {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, |S a b| ≤ B)
    (i j : Fin g ⊕ Fin g) : |aux_sym_209 S i j| ≤ B := by
  rcases i with a | a <;> rcases j with b | b <;> simp [aux_sym_209, hB, h]

end MvpolyMatrixNs40

open MvpolyMatrixNs40 in
theorem aux_lem_20166 (h_step_32346 : AuxNs459) (aux_sym_2784 : aux_sym_448) (h_step_37037 : aux_sym_10) : aux_sym_9774 := by
  intro g M 𝒯 hlv
  obtain ⟨aux_sym_7333, -, c, c', η, h_step_51377, h_step_33861, -, h_step_23599, -, hbase⟩ := hlv
  have hc0 : 0 < c := h_step_51377.trans_le h_step_33861
  obtain ⟨C, δ, hδ, h_step_31253⟩ := hbase.decay
  obtain ⟨c'', h_step_50303, hS⟩ := aux_sym_2784 g c hc0
  set N : ℕ := 4 ^ g with hN
  set K0 : ℝ := Real.log (C / δ ^ N) with hK0
  set K1 : ℝ := (1 + |K0|) / δ with hK1
  have h_step_46352 : 0 < K1 := by positivity
  refine ⟨c, K1 + 1 / c'' + K1 / c, hc0, fun τ hτ T hT Y hY hineq => ?_⟩
  obtain ⟨γ, hγ⟩ := h_step_23599 τ hτ
  set σ := aux_sym_47 γ.1 τ with hσ
  have hσ' : AuxNs143 c' σ := aux_lem_17362 hγ h_step_33861 h_step_51377.le
  obtain ⟨⟨i₀, hi₀⟩, h_step_8670, h_step_53920⟩ := h_step_31253 σ hσ'
  obtain ⟨π, ζ, hζ, h_step_36673, hmono⟩ := hbase.mono γ
  obtain ⟨s, -, h_step_48973⟩ := hmono τ hτ
  have h_step_46502 : ∀ i, aux_sym_9136 M σ (π i) = s * ζ i * aux_sym_9136 M τ i := h_step_48973
  have hζ1 : ∀ i, ‖ζ i‖ = 1 := fun i =>
    norm_eq_one_of_pow_eq_one (hζ i) (by positivity)
  have hn : ‖aux_sym_9136 M σ‖ ≤ ‖s‖ * ‖aux_sym_9136 M τ‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    have e : aux_sym_9136 M σ j = s * ζ (π.symm j) * aux_sym_9136 M τ (π.symm j) := by
      rw [← h_step_48973, Equiv.apply_symm_apply]
    rw [e, norm_mul, norm_mul, hζ1, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (aux_sym_9136 M τ) _) (norm_nonneg _)
  have h_step_34581 : ‖aux_sym_4076 M (T.map π.toEmbedding) σ‖ = ‖s‖ ^ N * ‖aux_sym_4076 M T τ‖ := by
    simp only [aux_sym_4076, Finset.prod_map, Equiv.toEmbedding_apply]
    rw [norm_prod, norm_prod]
    simp only [h_step_46502, norm_mul, hζ1, mul_one]
    rw [Finset.prod_mul_distrib, Finset.prod_const, hbase.card T hT]
  have hd := h_step_53920 _ (h_step_36673 T hT)
  have h_step_3186 : δ ≤ ‖aux_sym_9136 M σ‖ := hi₀.trans (norm_le_pi_norm (aux_sym_9136 M σ) i₀)
  have hC : 0 < C := hδ.trans_le (hi₀.trans (h_step_8670 i₀))
  set t := sumDef_219 σ with ht
  have aux_sym_1270 : (∑ i, (σ i i).im) = t := rfl
  rw [aux_sym_1270] at hd
  have e1 : Real.exp (-Y) * δ ^ N ≤ C * Real.exp (-(δ * t)) := by
    have aux_sym_5336 : δ ^ N ≤ (‖s‖ * ‖aux_sym_9136 M τ‖) ^ N := pow_le_pow_left₀ hδ.le (h_step_3186.trans hn) N
    have aux_sym_5555 : Real.exp (-Y) * (‖s‖ * ‖aux_sym_9136 M τ‖) ^ N ≤ ‖aux_sym_4076 M (T.map π.toEmbedding) σ‖ := by
      rw [h_step_34581]
      have k := mul_le_mul_of_nonneg_left hineq (pow_nonneg (norm_nonneg s) N)
      calc Real.exp (-Y) * (‖s‖ * ‖aux_sym_9136 M τ‖) ^ N = ‖s‖ ^ N * (Real.exp (-Y) * ‖aux_sym_9136 M τ‖ ^ N) := by ring
        _ ≤ ‖s‖ ^ N * ‖aux_sym_4076 M T τ‖ := k
    calc Real.exp (-Y) * δ ^ N ≤ Real.exp (-Y) * (‖s‖ * ‖aux_sym_9136 M τ‖) ^ N :=
          mul_le_mul_of_nonneg_left aux_sym_5336 (Real.exp_pos _).le
      _ ≤ _ := aux_sym_5555
      _ ≤ _ := hd
  have e2 : Real.exp (δ * t - Y) * δ ^ N ≤ C := by
    have k := mul_le_mul_of_nonneg_right e1 (Real.exp_pos (δ * t)).le
    have x1 : Real.exp (δ * t - Y) = Real.exp (-Y) * Real.exp (δ * t) := by
      rw [← Real.exp_add]; ring_nf
    have aux_sym_9368 : C * Real.exp (-(δ * t)) * Real.exp (δ * t) = C := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [x1]
    calc Real.exp (-Y) * Real.exp (δ * t) * δ ^ N = Real.exp (-Y) * δ ^ N * Real.exp (δ * t) := by ring
      _ ≤ C * Real.exp (-(δ * t)) * Real.exp (δ * t) := k
      _ = C := aux_sym_9368
  have aux_sym_7858 : Real.exp (δ * t - Y) ≤ C / δ ^ N := by
    rw [le_div_iff₀ (by positivity)]
    exact e2
  have aux_sym_755 : δ * t - Y ≤ K0 := by
    have := Real.log_le_log (Real.exp_pos _) aux_sym_7858
    rwa [Real.log_exp] at this
  have htY : t ≤ K1 * (1 + Y) := by
    rw [hK1, div_mul_eq_mul_div, le_div_iff₀ hδ]
    have := le_abs_self K0
    nlinarith [abs_nonneg K0]
  refine ⟨γ, hγ, ?_, fun i j => ?_⟩
  · have : 0 ≤ (1 / c'' + K1 / c) * (1 + Y) := by positivity
    nlinarith
  · obtain ⟨-, hS2⟩ := hS σ hγ
    have aux_sym_5336 : |(aux_sym_822 σ + aux_sym_209 (σ.map im)) i j| ≤ 1 / c'' := by
      rw [le_div_iff₀ h_step_50303, mul_comm]
      exact hS2 i j
    have aux_sym_5555 : |aux_sym_209 (σ.map im) i j| ≤ t / c :=
      aux_lem_8733 _ (div_nonneg (Finset.sum_nonneg fun k _ => hc0.le.trans (hγ.2.1 k)) hc0.le)
        (fun a b => by rw [Matrix.map_apply]; exact aux_le_lem_6702 hγ hc0 a b) i j
    have aux_sym_3657 : |aux_sym_822 σ i j| ≤ |(aux_sym_822 σ + aux_sym_209 (σ.map im)) i j| + |aux_sym_209 (σ.map im) i j| := by
      have := abs_sub (aux_sym_822 σ i j + aux_sym_209 (σ.map im) i j) (aux_sym_209 (σ.map im) i j)
      simp only [Matrix.add_apply] at this ⊢
      simpa using this
    have aux_sym_9236 : t / c ≤ K1 / c * (1 + Y) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc0]
      exact htY
    have aux_sym_4183 : 1 / c'' ≤ 1 / c'' * (1 + Y) := le_mul_of_one_le_right (by positivity) (by linarith)
    have aux_sym_7150 : 0 ≤ K1 * (1 + Y) := by positivity
    nlinarith

end aux_sym_9078
