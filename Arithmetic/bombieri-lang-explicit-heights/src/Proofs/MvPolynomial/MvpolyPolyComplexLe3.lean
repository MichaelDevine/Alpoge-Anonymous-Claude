import Proofs.General.AuxLemmas407
import Proofs.Calculus.ComplexDerivTendsto2
import Proofs.MvPolynomial.MvpolyPolyComplex10
import Proofs.Topology.EventuallyFilterLe2

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459
open MvpolyPolyNs48

variable {n : ℕ}

private theorem aux_sym_6697 (ξ : AuxStruct22 n) : 0 ≤ aux_sym_1914 ξ := Finset.sum_nonneg fun _ _ => by positivity

private theorem norm_le_lem_117 (ξ : AuxStruct22 n) : 1 + ‖ξ‖ ≤ 2 + aux_sym_1914 ξ := by
  have h0 := aux_sym_6697 ξ
  have h : ‖ξ‖ ≤ 1 + aux_sym_1914 ξ := by
    refine (pi_norm_le_iff_of_nonneg (by linarith)).2 fun i => ?_
    have h1 : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ :=
      Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  linarith

private theorem aux_le_lem_3096 (ξ : AuxStruct22 n) : 2 ≤ 2 + aux_sym_1914 ξ := by
  linarith [aux_sym_6697 ξ]

private theorem aux_le_lem_5289 {C C' x u : ℝ} {D D' : ℕ} (hC : 0 ≤ C) (h_step_27643 : C ≤ C') (hx : 1 ≤ x)
    (hxu : x ≤ u) (hD : D ≤ D') : C * x ^ D ≤ C' * u ^ D' :=
  mul_le_mul h_step_27643 ((pow_le_pow_left₀ (by linarith) hxu D).trans (pow_le_pow_right₀ (by linarith) hD))
    (by positivity) (hC.trans h_step_27643)

private theorem aux_eq_lem_7426 (c : MvPolynomial (Fin n) ℂ) (q : AuxStruct22 n × ℂ) :
    aux_sym_636 (Polynomial.C c) q = MvPolynomial.eval q.1 c := Polynomial.eval₂_C _ _

private theorem aux_sym_2367 (x y : AuxStruct22 n) (s t : ℂ) : ‖(x, s) - (y, t)‖ = max ‖x - y‖ ‖s - t‖ := by
  rw [Prod.mk_sub_mk, Prod.norm_def]

private theorem complex_norm_le_of_mvpoly_lem_6 {ι : Type} [Fintype ι] (Q : ι → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (aux_sym_1951 : ℝ) (aux_sym_9049 : ℕ), 1 ≤ aux_sym_1951 ∧ ∀ i (p₀ q q' : AuxStruct22 n × ℂ), ‖q - p₀‖ ≤ 1 → ‖q' - p₀‖ ≤ 1 →
      ‖aux_sym_636 (Q i) p₀‖ ≤ aux_sym_1951 * (1 + ‖p₀‖) ^ aux_sym_9049 ∧
      ‖aux_sym_636 (Q i) q - aux_sym_636 (Q i) q'‖ ≤ aux_sym_1951 * (1 + ‖p₀‖) ^ aux_sym_9049 * ‖q - q'‖ := by
  choose C D hC aux_sym_7917 using fun i => mvpoly_complex_of_poly_lem_3 (Q i)
  choose C' D' hC' hloc using fun i => (mvpoly_complex_of_poly_lem_3 (Q i)).aux_sym_4632
  have hsum : 0 ≤ ∑ i, (C i + C' i) := Finset.sum_nonneg fun i _ => add_nonneg (hC i) (hC' i)
  refine ⟨∑ i, (C i + C' i) + 1, ∑ i, (D i + D' i), by linarith, fun i p₀ q q' hq hq' => ⟨?_, ?_⟩⟩
  · have h_step_38903 : C i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC' i]
    have h_step_44711 : D i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact ((aux_sym_7917 i p₀ p₀).1).trans
      (aux_le_lem_5289 (hC i) h_step_38903 (by linarith [norm_nonneg p₀]) le_rfl h_step_44711)
  · have h_step_38903 : C' i ≤ ∑ j, (C j + C' j) + 1 := by
      have := Finset.single_le_sum (f := fun j => C j + C' j) (fun j _ => add_nonneg (hC j) (hC' j))
        (Finset.mem_univ i)
      linarith [hC i]
    have h_step_44711 : D' i ≤ ∑ j, (D j + D' j) := by
      have := Finset.single_le_sum (f := fun j => D j + D' j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    exact (hloc i p₀ q q' hq hq').trans (mul_le_mul_of_nonneg_right
      (aux_le_lem_5289 (hC' i) h_step_38903 (by linarith [norm_nonneg p₀]) le_rfl h_step_44711) (norm_nonneg _))

private theorem aux_sym_1741 (Z : aux_sym_280 n) : ∃ (C : ℝ) (D : ℕ), ∀ p ∈ Z.aux_sym_8060,
    ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ≤ C * (2 + aux_sym_1914 p.1) ^ D ∧ ‖p.2‖ ≤ C * (2 + aux_sym_1914 p.1) ^ D := by
  obtain ⟨C₁, D₁, hC₁, h₁⟩ := mvpoly_complex_lem_19 Z.aux_sym_8326
  obtain ⟨C₂, D₂, hC₂, h₂⟩ := mvpoly_complex_eq_zero_of_poly_lem_8 Z.eqn Z.monic
  refine ⟨C₁ + C₂, D₁ + D₂, fun p hp => ⟨?_, ?_⟩⟩
  · exact (h₁ p.1 p.1).1.trans (aux_le_lem_5289 hC₁ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_lem_117 p.1) (by omega))
  · exact (h₂ p.1 p.2 hp.1).trans (aux_le_lem_5289 hC₂ (by linarith) (by linarith [norm_nonneg p.1])
      (norm_le_lem_117 p.1) (by omega))

private theorem norm_le_of_complex_lem_100 (σ σ' D₀ D₁ : ℂ) (h₀ : D₀ ≠ 0) (h₁ : D₁ ≠ 0) :
    ‖σ' / D₁ - σ / D₀‖ ≤ ‖σ' - σ‖ / ‖D₁‖ + ‖σ‖ * ‖D₀ - D₁‖ / (‖D₀‖ * ‖D₁‖) := by
  have : σ' / D₁ - σ / D₀ = (σ' - σ) / D₁ + σ * (D₀ - D₁) / (D₀ * D₁) := by field_simp; ring
  rw [this]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_div, norm_div, norm_mul, norm_mul]

private theorem aux_le_lem_4767 {M r τ ε δ δ' a b c : ℝ} (e : ℕ) (hM : 1 ≤ M) (hr : 0 ≤ r) (hε : 0 < ε)
    (aux_sym_3785 : ε ≤ 1) (hδ : δ = ε * M) (aux_sym_5513 : δ / 2 ≤ δ') (hτ : τ * ε ≤ 2 * M * r)
    (h_step_2030 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (ha0 : 0 ≤ a) (ha : a ≤ M * (r + τ)) (hb : b ≤ M) (hc0 : 0 ≤ c) (hc : c ≤ M * r) :
    a / δ' ^ e + b * c / (δ ^ e * δ' ^ e) ≤ 1 / 2 := by
  set P := M ^ 2 * r * 2 ^ e with hP
  have hP0 : 0 ≤ P := by positivity
  have h_step_15589 : 16 * P ≤ ε ^ (2 * e + 2) := by
    have : (2 : ℝ) ^ (e + 4) * M ^ 2 * r = 16 * P := by rw [hP, pow_add]; norm_num; ring
    linarith
  have hq : 0 < ε / 2 := by positivity
  have h_step_13855 : ε ≤ ε * M := by nlinarith
  have h_step_13252 : ε / 2 ≤ δ' := by rw [hδ] at aux_sym_5513; linarith
  have h_step_28904 : ε ≤ δ := by rw [hδ]; exact h_step_13855
  have hE : 0 < ε ^ (2 * e + 2) := by positivity
  have h_step_10907 : ε ^ (2 * e + 2) ≤ ε ^ (e + 1) := pow_le_pow_of_le_one hε.le aux_sym_3785 (by omega)
  have hpow2 : ε ^ (2 * e + 2) ≤ ε ^ (2 * e) := pow_le_pow_of_le_one hε.le aux_sym_3785 (by omega)
  have h_step_39499 : a * ε ≤ 3 * M ^ 2 * r := by
    have h1 : a * ε ≤ M * r * ε + M * (τ * ε) := by nlinarith
    have h2 : M * r * ε ≤ M * r := mul_le_of_le_one_right (by positivity) aux_sym_3785
    have h3 : M * (τ * ε) ≤ M * (2 * M * r) := mul_le_mul_of_nonneg_left hτ (by linarith)
    have h4 : M * r ≤ M ^ 2 * r := by nlinarith
    nlinarith
  have t1 : a / δ' ^ e ≤ 3 * P / ε ^ (2 * e + 2) := by
    have h1 : a / δ' ^ e ≤ a / (ε / 2) ^ e :=
      div_le_div_of_nonneg_left ha0 (by positivity) (pow_le_pow_left₀ hq.le h_step_13252 e)
    have h2 : a / (ε / 2) ^ e = a * ε * 2 ^ e / ε ^ (e + 1) := by
      rw [div_pow, pow_succ]; field_simp
    rw [h2] at h1
    refine h1.trans ?_
    rw [div_le_div_iff₀ (by positivity) hE]
    calc a * ε * 2 ^ e * ε ^ (2 * e + 2) ≤ 3 * M ^ 2 * r * 2 ^ e * ε ^ (e + 1) := by
          have := mul_le_mul_of_nonneg_right h_step_39499 (by positivity : (0 : ℝ) ≤ 2 ^ e)
          exact mul_le_mul this h_step_10907 hE.le (by positivity)
      _ = 3 * P * ε ^ (e + 1) := by rw [hP]; ring
  have t2 : b * c / (δ ^ e * δ' ^ e) ≤ P / ε ^ (2 * e + 2) := by
    have hden : ε ^ (2 * e) / 2 ^ e ≤ δ ^ e * δ' ^ e := by
      have : ε ^ (2 * e) / 2 ^ e = ε ^ e * (ε / 2) ^ e := by rw [div_pow, two_mul, pow_add]; ring
      rw [this]
      exact mul_le_mul (pow_le_pow_left₀ hε.le h_step_28904 e) (pow_le_pow_left₀ hq.le h_step_13252 e) (by positivity)
        (pow_nonneg (hε.le.trans h_step_28904) e)
    have hbc : b * c ≤ M ^ 2 * r := by
      have : b * c ≤ M * c := mul_le_mul_of_nonneg_right hb hc0
      nlinarith
    have h1 : b * c / (δ ^ e * δ' ^ e) ≤ M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) :=
      div_le_div₀ (by positivity) hbc (by positivity) hden
    have h2 : M ^ 2 * r / (ε ^ (2 * e) / 2 ^ e) = P / ε ^ (2 * e) := by
      rw [hP]; field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left hP0 hE hpow2)
  have : 3 * P / ε ^ (2 * e + 2) + P / ε ^ (2 * e + 2) ≤ 1 / 2 := by
    rw [← add_div, div_le_iff₀ hE]; linarith
  linarith

private theorem aux_nonempty_lem_112 (Z : aux_sym_280 n) : Z.aux_sym_8060.Nonempty := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : AuxStruct22 n, MvPolynomial.eval ξ Z.aux_sym_8326 ≠ 0 := by
    by_contra h
    push Not at h
    exact Z.aux_sym_2307 (MvPolynomial.funext fun ξ => by simpa using h ξ)
  have hmonic : (Z.eqn.map (MvPolynomial.eval ξ)).Monic := Z.monic.map _
  have aux_sym_8921 : (Z.eqn.map (MvPolynomial.eval ξ)).degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Z.monic.natDegree_map]
    exact_mod_cast Z.degree_pos.ne'
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ aux_sym_8921
  refine ⟨(ξ, s), ?_, hξ⟩
  simpa [aux_sym_636, Polynomial.eval_map] using hs


private theorem mvpoly_complex_eq_zero_of_poly_lem_7 (Z : aux_sym_280 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ))
    {h_step_30717 : AuxStruct22 n} {s₀ : ℂ} (hp : (h_step_30717, s₀) ∈ Z.aux_sym_8060) {r M ε : ℝ} (hr : 0 < r) (hM1 : 1 ≤ M)
    (hε0 : 0 < ε) (aux_sym_3785 : ε ≤ 1) (h_step_25730 : ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ = ε * M)
    (h_step_49798 : ε ≤ ‖aux_sym_636 Z.eqn.derivative (h_step_30717, s₀)‖)
    (h_step_2030 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2))
    (aux_sym_6110 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 Z.eqn q - aux_sym_636 Z.eqn q'‖ ≤ M * ‖q - q'‖)
    (h_step_10597 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 Z.eqn.derivative q - aux_sym_636 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖)
    (h_step_34023 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.aux_sym_8326 - MvPolynomial.eval q'.1 Z.aux_sym_8326‖ ≤ M * ‖q - q'‖)
    (h_step_12973 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.aux_sym_8326 ^ e - MvPolynomial.eval q'.1 Z.aux_sym_8326 ^ e‖ ≤ M * ‖q - q'‖)
    (aux_sym_9270 : ∀ i, ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 (S i) q - aux_sym_636 (S i) q'‖ ≤ M * ‖q - q'‖)
    (aux_sym_3946 : ∀ i, ‖aux_sym_636 (S i) (h_step_30717, s₀)‖ ≤ M) :
    ∃ t : AuxStruct22 n → ℂ, ∃ ρ > 0, (Z.auxDef_2664 (ball h_step_30717 r) t ∧ t h_step_30717 = s₀ ∧
        ∀ ξ ∈ ball h_step_30717 r, ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ∧
          ‖Z.aux_sym_177 S e (ξ, t ξ) - Z.aux_sym_177 S e (h_step_30717, s₀)‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball h_step_30717 r, ∀ s : ℂ, ‖s - s₀‖ ≤ ρ → aux_sym_636 Z.eqn (ξ, s) = 0 → s = t ξ := by
  have hp1 : aux_sym_636 Z.eqn (h_step_30717, s₀) = 0 := hp.1
  have aux_sym_7333 : 0 < M := by linarith
  have aux_sym_6294 : ‖(h_step_30717, s₀) - (h_step_30717, s₀)‖ ≤ 1 := by simp
  set δ := ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ with h_step_15496
  have aux_sym_6035 : 0 < δ := norm_pos_iff.mpr hp.2
  set lam := aux_sym_636 Z.eqn.derivative (h_step_30717, s₀) with h_step_54984
  have h_step_41741 : lam ≠ 0 := by
    intro h; rw [h, norm_zero] at h_step_49798; linarith
  have h_step_17156 : 16 * (M ^ 2 * r) ≤ ε ^ 2 := by
    have h_step_1831 : (16 : ℝ) ≤ 2 ^ (e + 4) := by
      calc (16 : ℝ) = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (e + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : ε ^ (2 * e + 2) ≤ ε ^ 2 := pow_le_pow_of_le_one hε0.le aux_sym_3785 (by omega)
    nlinarith [mul_le_mul_of_nonneg_right h_step_1831 (mul_pos (pow_pos aux_sym_7333 2) hr).le]
  have h_step_13664 : ε ^ 2 ≤ ε := by nlinarith
  have h_step_5842 : 4 * (M * r) ≤ 16 * (M ^ 2 * r) := by
    have h1 : M * r * 1 ≤ M * r * M := mul_le_mul_of_nonneg_left hM1 (mul_pos aux_sym_7333 hr).le
    have h2 : 0 ≤ M ^ 2 * r := (mul_pos (pow_pos aux_sym_7333 2) hr).le
    nlinarith
  have h_step_55981 : 2 * M * r ≤ ε := by nlinarith
  set ρ := ε / (4 * M) with h_step_16157
  have h_step_22640 : 0 < ρ := div_pos hε0 (by linarith)
  have h_step_37628 : r ≤ ρ := by rw [le_div_iff₀ (by linarith)]; nlinarith
  have h_step_36804 : ρ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h_step_29744 : M * ρ ≤ ‖lam‖ / 2 := by
    have : M * ρ = ε / 4 := by rw [h_step_16157]; field_simp
    linarith
  have aux_sym_2511 : ∀ x ∈ ball h_step_30717 r, ∀ s ∈ closedBall s₀ ρ,
      ‖aux_sym_636 Z.eqn.derivative (x, s) - lam‖ ≤ ‖lam‖ / 2 := by
    intro x hx s hs
    rw [mem_ball_iff_norm] at hx; rw [mem_closedBall_iff_norm] at hs
    have hd : ‖(x, s) - (h_step_30717, s₀)‖ ≤ ρ := by rw [aux_sym_2367]; exact max_le (by linarith) hs
    calc _ ≤ M * ‖(x, s) - (h_step_30717, s₀)‖ := h_step_10597 _ _ (hd.trans h_step_36804) aux_sym_6294
      _ ≤ M * ρ := mul_le_mul_of_nonneg_left hd aux_sym_7333.le
      _ ≤ _ := h_step_29744
  have h_step_16059 : ∀ x y : AuxStruct22 n, ∀ s : ℂ, ‖(x, s) - (y, s)‖ = ‖x - y‖ := by
    intro x y s; rw [aux_sym_2367, sub_self, norm_zero]; exact max_eq_left (norm_nonneg _)
  have h_step_36299 : ∀ x ∈ ball h_step_30717 r, ‖aux_sym_636 Z.eqn (x, s₀)‖ ≤ M * r := by
    intro x hx
    rw [mem_ball_iff_norm] at hx
    have := aux_sym_6110 (x, s₀) (h_step_30717, s₀) (by rw [h_step_16059]; linarith) aux_sym_6294
    rw [hp1, sub_zero, h_step_16059] at this
    exact this.trans (mul_le_mul_of_nonneg_left hx.le aux_sym_7333.le)
  have hstart : ∀ x ∈ ball h_step_30717 r, 2 * ‖aux_sym_636 Z.eqn (x, s₀)‖ < ‖lam‖ * ρ := by
    intro x hx
    have h1 := mul_le_mul_of_nonneg_right (h_step_36299 x hx) (by linarith : (0 : ℝ) ≤ 8 * M)
    rw [h_step_16157, mul_div_assoc', lt_div_iff₀ (by linarith)]
    have h3 : 8 * M * (M * r) ≤ ε ^ 2 / 2 := by
      have : 8 * M * (M * r) = (16 * (M ^ 2 * r)) / 2 := by ring
      rw [this]; linarith
    have h4 : ε ^ 2 ≤ ‖lam‖ * ε := by rw [sq]; exact mul_le_mul_of_nonneg_right h_step_49798 hε0.le
    have h5 : 0 < ε ^ 2 := pow_pos hε0 2
    have aux_sym_10106 : 2 * ‖aux_sym_636 Z.eqn (x, s₀)‖ * (4 * M) = ‖aux_sym_636 Z.eqn (x, s₀)‖ * (8 * M) := by ring
    have h7 : M * r * (8 * M) = 8 * M * (M * r) := by ring
    linarith
  have hlip : ∀ x ∈ ball h_step_30717 r, ∀ y ∈ ball h_step_30717 r, ∀ s ∈ closedBall s₀ ρ,
      ‖aux_sym_636 Z.eqn (x, s) - aux_sym_636 Z.eqn (y, s)‖ ≤ M * ‖x - y‖ := by
    intro x hx y hy s hs
    rw [mem_ball_iff_norm] at hx hy; rw [mem_closedBall_iff_norm] at hs
    have h1 : ‖(x, s) - (h_step_30717, s₀)‖ ≤ 1 := by rw [aux_sym_2367]; exact max_le (by linarith) (by linarith)
    have h2 : ‖(y, s) - (h_step_30717, s₀)‖ ≤ 1 := by rw [aux_sym_2367]; exact max_le (by linarith) (by linarith)
    have := aux_sym_6110 _ _ h1 h2
    rwa [h_step_16059] at this
  obtain ⟨t, htd, ht⟩ := ComplexDerivNs7.aux_lem_159 (F := fun q : AuxStruct22 n × ℂ => aux_sym_636 Z.eqn q)
    (F' := fun q => aux_sym_636 Z.eqn.derivative q) (complex_deriv_of_mvpoly_lem_2 Z.eqn)
    (fun x s => deriv_eval_of_poly_lem Z.eqn x s) h_step_41741 aux_sym_2511 hstart hlip
  have aux_sym_9449 : t h_step_30717 = s₀ := ((ht h_step_30717 (mem_ball_self hr)).2.2 s₀ (mem_closedBall_self h_step_22640.le) hp1).symm
  have h_step_13860 : ∀ ξ ∈ ball h_step_30717 r, δ ≤ 2 * ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ := by
    intro ξ hξ
    rw [mem_ball_iff_norm] at hξ
    have h : ‖MvPolynomial.eval ξ Z.aux_sym_8326 - MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ ≤ M * ‖(ξ, s₀) - (h_step_30717, s₀)‖ :=
      h_step_34023 (ξ, s₀) (h_step_30717, s₀) (by rw [h_step_16059]; linarith) aux_sym_6294
    rw [h_step_16059] at h
    have h2 := norm_sub_norm_le (MvPolynomial.eval h_step_30717 Z.aux_sym_8326) (MvPolynomial.eval ξ Z.aux_sym_8326)
    rw [norm_sub_rev] at h2
    have h3 : M * ‖ξ - h_step_30717‖ ≤ M * r := mul_le_mul_of_nonneg_left hξ.le aux_sym_7333.le
    have h4 : M * r ≤ δ / 2 := by
      have : ε ≤ ε * M := le_mul_of_one_le_right hε0.le hM1
      rw [h_step_25730]; linarith
    linarith
  have h_step_16355 : Z.auxDef_2664 (ball h_step_30717 r) t := by
    refine ⟨isOpen_ball, htd, fun ξ hξ => ⟨(ht ξ hξ).1, ?_⟩⟩
    have := h_step_13860 ξ hξ
    intro h0; rw [h0, norm_zero, mul_zero] at this; linarith
  refine ⟨t, ρ, h_step_22640, ⟨h_step_16355, aux_sym_9449, fun ξ hξ => ⟨h_step_13860 ξ hξ, ?_⟩⟩,
    fun ξ hξ s hs hs0 => (ht ξ hξ).2.2 s (mem_closedBall_iff_norm.2 hs) hs0⟩
  have h_step_26704 := mem_ball_iff_norm.1 hξ
  have aux_sym_8993 := (ht ξ hξ).2.1
  have hτ : ‖t ξ - s₀‖ * ε ≤ 2 * M * r := by
    have h1 := h_step_36299 ξ hξ
    have : ‖t ξ - s₀‖ * ε ≤ ‖t ξ - s₀‖ * ‖lam‖ := mul_le_mul_of_nonneg_left h_step_49798 (norm_nonneg _)
    linarith
  have hτ1 : ‖t ξ - s₀‖ ≤ 1 := by
    have : ‖t ξ - s₀‖ * ε ≤ 1 * ε := by linarith
    exact le_of_mul_le_mul_right this hε0
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => ?_
  simp only [Pi.sub_apply, aux_sym_280.aux_sym_177]
  have h_step_19176 : MvPolynomial.eval h_step_30717 Z.aux_sym_8326 ^ e ≠ 0 := pow_ne_zero _ hp.2
  have h_step_41229 : MvPolynomial.eval ξ Z.aux_sym_8326 ^ e ≠ 0 := pow_ne_zero _ (h_step_16355.2.2 ξ hξ).2
  refine (norm_le_of_complex_lem_100 _ _ _ _ h_step_19176 h_step_41229).trans ?_
  rw [norm_pow, norm_pow]
  have hd : ‖(ξ, t ξ) - (h_step_30717, s₀)‖ ≤ r + ‖t ξ - s₀‖ := by
    rw [aux_sym_2367]; exact max_le (by linarith [norm_nonneg (t ξ - s₀)]) (by linarith)
  have h_step_42453 : ‖(ξ, t ξ) - (h_step_30717, s₀)‖ ≤ 1 := by
    rw [aux_sym_2367]; exact max_le (by linarith) hτ1
  have ha := (aux_sym_9270 i (ξ, t ξ) (h_step_30717, s₀) h_step_42453 aux_sym_6294).trans (mul_le_mul_of_nonneg_left hd aux_sym_7333.le)
  have hc : ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326 ^ e - MvPolynomial.eval ξ Z.aux_sym_8326 ^ e‖ ≤ M * r := by
    have h : ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326 ^ e - MvPolynomial.eval ξ Z.aux_sym_8326 ^ e‖ ≤
        M * ‖(h_step_30717, s₀) - (ξ, s₀)‖ := h_step_12973 (h_step_30717, s₀) (ξ, s₀) aux_sym_6294 (by rw [h_step_16059]; linarith)
    rw [h_step_16059, norm_sub_rev h_step_30717 ξ] at h
    exact h.trans (mul_le_mul_of_nonneg_left h_step_26704.le aux_sym_7333.le)
  exact aux_le_lem_4767 e hM1 hr.le hε0 aux_sym_3785 h_step_25730 (by linarith [h_step_13860 ξ hξ]) hτ h_step_2030 (norm_nonneg _) ha (aux_sym_3946 i)
    (norm_nonneg _) hc


private theorem mvpoly_complex_eq_zero_of_poly_lem_4 (Z : aux_sym_280 n) (N e : ℕ) (S : Fin N → Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (D K : ℕ), 0 < C ∧ 1 ≤ K ∧ ∀ p ∈ Z.aux_sym_8060, ∀ r : ℝ, 0 < r →
      r ≤ ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ^ K / (C * (2 + aux_sym_1914 p.1) ^ D) →
      ∃ t : AuxStruct22 n → ℂ, ∃ ρ > 0, (Z.auxDef_2664 (ball p.1 r) t ∧ t p.1 = p.2 ∧
        ∀ ξ ∈ ball p.1 r, ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ≤ 2 * ‖MvPolynomial.eval ξ Z.aux_sym_8326‖ ∧
          ‖Z.aux_sym_177 S e (ξ, t ξ) - Z.aux_sym_177 S e p‖ ≤ 1 / 2) ∧
        ∀ ξ ∈ ball p.1 r, ∀ s : ℂ, ‖s - p.2‖ ≤ ρ → aux_sym_636 Z.eqn (ξ, s) = 0 → s = t ξ := by
  obtain ⟨A, B, hAB⟩ := Z.aux_sym_1393
  obtain ⟨aux_sym_1951, aux_sym_9049, aux_sym_10051, aux_sym_7917⟩ := complex_norm_le_of_mvpoly_lem_6
    (Sum.elim S ![Z.eqn, Z.eqn.derivative, Polynomial.C Z.aux_sym_8326, Polynomial.C (Z.aux_sym_8326 ^ e), B])
  obtain ⟨aux_sym_2857, aux_sym_10287, h_step_2826, aux_sym_5102⟩ := mvpoly_complex_eq_zero_of_poly_lem_8 Z.eqn Z.monic
  have h_step_31440 : 0 < aux_sym_1951 := by linarith
  refine ⟨2 ^ (e + 4) * (aux_sym_1951 * (2 + aux_sym_2857) ^ aux_sym_9049) ^ (2 * e + 4), (aux_sym_10287 + 1) * aux_sym_9049 * (2 * e + 4), 2 * e + 2,
    mul_pos (by positivity) (pow_pos (mul_pos h_step_31440 (pow_pos (by linarith) _)) _), by omega, ?_⟩
  rintro ⟨h_step_30717, s₀⟩ hp r hr h_step_48368
  dsimp only at h_step_48368 ⊢
  have hp1 : aux_sym_636 Z.eqn (h_step_30717, s₀) = 0 := hp.1
  have hu : 2 ≤ 2 + aux_sym_1914 h_step_30717 := aux_le_lem_3096 h_step_30717
  set u := 2 + aux_sym_1914 h_step_30717 with h_step_24134
  set W := 1 + ‖(h_step_30717, s₀)‖ with h_step_19561
  have aux_sym_6200 : 1 ≤ W := by linarith [norm_nonneg (h_step_30717, s₀)]
  have h_step_29740 : W ≤ (2 + aux_sym_2857) * u ^ (aux_sym_10287 + 1) := by
    have h1 : ‖(h_step_30717, s₀)‖ ≤ ‖h_step_30717‖ + ‖s₀‖ := by
      rw [Prod.norm_def]; exact max_le (by linarith [norm_nonneg s₀]) (by linarith [norm_nonneg h_step_30717])
    have h2 : 1 + ‖h_step_30717‖ ≤ u := norm_le_lem_117 h_step_30717
    have h3 : ‖s₀‖ ≤ aux_sym_2857 * u ^ aux_sym_10287 :=
      (aux_sym_5102 h_step_30717 s₀ hp1).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 aux_sym_10287) h_step_2826)
    have h4 : u ≤ u ^ (aux_sym_10287 + 1) := by
      calc u = u ^ 1 := (pow_one u).symm
        _ ≤ u ^ (aux_sym_10287 + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    have h5 : aux_sym_2857 * u ^ aux_sym_10287 ≤ aux_sym_2857 * u ^ (aux_sym_10287 + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) h_step_2826
    have aux_sym_10106 : 0 ≤ u ^ (aux_sym_10287 + 1) := by positivity
    nlinarith
  set M := aux_sym_1951 * W ^ aux_sym_9049 with h_step_40996
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le aux_sym_10051 (one_le_pow₀ aux_sym_6200)
  have aux_sym_7333 : 0 < M := by linarith
  have h_step_19339 : 2 ^ (e + 4) * M ^ (2 * e + 4) ≤
      2 ^ (e + 4) * (aux_sym_1951 * (2 + aux_sym_2857) ^ aux_sym_9049) ^ (2 * e + 4) * u ^ ((aux_sym_10287 + 1) * aux_sym_9049 * (2 * e + 4)) := by
    have : M ≤ aux_sym_1951 * (2 + aux_sym_2857) ^ aux_sym_9049 * u ^ ((aux_sym_10287 + 1) * aux_sym_9049) := by
      rw [h_step_40996, mul_assoc, pow_mul, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) h_step_29740 aux_sym_9049) h_step_31440.le
    rw [mul_assoc, pow_mul _ ((aux_sym_10287 + 1) * aux_sym_9049), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ aux_sym_7333.le this _) (by positivity)
  set δ := ‖MvPolynomial.eval h_step_30717 Z.aux_sym_8326‖ with h_step_15496
  have aux_sym_6035 : 0 < δ := norm_pos_iff.mpr hp.2
  have aux_sym_6294 : ‖(h_step_30717, s₀) - (h_step_30717, s₀)‖ ≤ 1 := by simp
  have aux_sym_6110 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 Z.eqn q - aux_sym_636 Z.eqn q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (aux_sym_7917 (Sum.inr 0) (h_step_30717, s₀) q q' hq hq').2
  have h_step_10597 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 Z.eqn.derivative q - aux_sym_636 Z.eqn.derivative q'‖ ≤ M * ‖q - q'‖ :=
    fun q q' hq hq' => (aux_sym_7917 (Sum.inr 1) (h_step_30717, s₀) q q' hq hq').2
  have h_step_34023 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.aux_sym_8326 - MvPolynomial.eval q'.1 Z.aux_sym_8326‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖aux_sym_636 (Polynomial.C Z.aux_sym_8326) q - aux_sym_636 (Polynomial.C Z.aux_sym_8326) q'‖ ≤ M * ‖q - q'‖ :=
      (aux_sym_7917 (Sum.inr 2) (h_step_30717, s₀) q q' hq hq').2
    rwa [aux_eq_lem_7426, aux_eq_lem_7426] at h
  have h_step_12973 : ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖MvPolynomial.eval q.1 Z.aux_sym_8326 ^ e - MvPolynomial.eval q'.1 Z.aux_sym_8326 ^ e‖ ≤ M * ‖q - q'‖ := by
    intro q q' hq hq'
    have h : ‖aux_sym_636 (Polynomial.C (Z.aux_sym_8326 ^ e)) q - aux_sym_636 (Polynomial.C (Z.aux_sym_8326 ^ e)) q'‖ ≤
        M * ‖q - q'‖ := (aux_sym_7917 (Sum.inr 3) (h_step_30717, s₀) q q' hq hq').2
    rwa [aux_eq_lem_7426, aux_eq_lem_7426, map_pow, map_pow] at h
  have aux_sym_9270 : ∀ i, ∀ q q' : AuxStruct22 n × ℂ, ‖q - (h_step_30717, s₀)‖ ≤ 1 → ‖q' - (h_step_30717, s₀)‖ ≤ 1 →
      ‖aux_sym_636 (S i) q - aux_sym_636 (S i) q'‖ ≤ M * ‖q - q'‖ :=
    fun i q q' hq hq' => (aux_sym_7917 (Sum.inl i) (h_step_30717, s₀) q q' hq hq').2
  have aux_sym_9892 : ‖aux_sym_636 B (h_step_30717, s₀)‖ ≤ M := (aux_sym_7917 (Sum.inr 4) (h_step_30717, s₀) _ _ aux_sym_6294 aux_sym_6294).1
  have aux_sym_3946 : ∀ i, ‖aux_sym_636 (S i) (h_step_30717, s₀)‖ ≤ M := fun i => (aux_sym_7917 (Sum.inl i) (h_step_30717, s₀) _ _ aux_sym_6294 aux_sym_6294).1
  have h_step_17034 : δ ≤ M := by
    have h : ‖aux_sym_636 (Polynomial.C Z.aux_sym_8326) (h_step_30717, s₀)‖ ≤ M := (aux_sym_7917 (Sum.inr 2) (h_step_30717, s₀) _ _ aux_sym_6294 aux_sym_6294).1
    rwa [aux_eq_lem_7426] at h
  set lam := aux_sym_636 Z.eqn.derivative (h_step_30717, s₀) with h_step_54984
  have h_step_20222 : MvPolynomial.eval h_step_30717 Z.aux_sym_8326 = aux_sym_636 B (h_step_30717, s₀) * lam := by
    have h := congrArg (fun Q => aux_sym_636 Q (h_step_30717, s₀)) hAB
    simp only [aux_sym_636, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C] at h hp1
    rw [hp1, mul_zero, zero_add] at h
    exact h.symm
  have aux_sym_6910 : δ ≤ M * ‖lam‖ := by
    rw [h_step_15496, h_step_20222, norm_mul]; exact mul_le_mul_of_nonneg_right aux_sym_9892 (norm_nonneg _)
  have h_step_41741 : lam ≠ 0 := by
    intro h; rw [h, norm_zero, mul_zero] at aux_sym_6910; linarith
  set ε := δ / M with h_step_37050
  have hε0 : 0 < ε := div_pos aux_sym_6035 aux_sym_7333
  have aux_sym_3785 : ε ≤ 1 := (div_le_one aux_sym_7333).2 h_step_17034
  have h_step_49798 : ε ≤ ‖lam‖ := (div_le_iff₀ aux_sym_7333).2 (by linarith [aux_sym_6910])
  have h_step_25730 : δ = ε * M := by rw [h_step_37050]; field_simp
  have h_step_2030 : 2 ^ (e + 4) * M ^ 2 * r ≤ ε ^ (2 * e + 2) := by
    have h_step_44638 : 0 < 2 ^ (e + 4) * (aux_sym_1951 * (2 + aux_sym_2857) ^ aux_sym_9049) ^ (2 * e + 4) * u ^ ((aux_sym_10287 + 1) * aux_sym_9049 * (2 * e + 4)) :=
      mul_pos (mul_pos (by positivity) (pow_pos (mul_pos h_step_31440 (pow_pos (by linarith) _)) _))
        (pow_pos (by linarith) _)
    have h1 : r * (2 ^ (e + 4) * M ^ (2 * e + 4)) ≤ δ ^ (2 * e + 2) :=
      (mul_le_mul_of_nonneg_left h_step_19339 hr.le).trans ((le_div_iff₀ h_step_44638).1 h_step_48368)
    rw [h_step_25730, mul_pow ε M (2 * e + 2)] at h1
    have hMp : 0 < M ^ (2 * e + 2) := pow_pos aux_sym_7333 _
    have : 2 ^ (e + 4) * M ^ 2 * r * M ^ (2 * e + 2) ≤ ε ^ (2 * e + 2) * M ^ (2 * e + 2) := by
      calc _ = r * (2 ^ (e + 4) * M ^ (2 * e + 4)) := by ring
        _ ≤ _ := h1
    exact le_of_mul_le_mul_right this hMp
  exact mvpoly_complex_eq_zero_of_poly_lem_7 Z N e S hp hr hM1 hε0 aux_sym_3785 h_step_25730 h_step_49798 h_step_2030 aux_sym_6110 h_step_10597 h_step_34023 h_step_12973 aux_sym_9270 aux_sym_3946

theorem AuxNs2993 : AuxNs5779 := by
  intro n N e Z S
  obtain ⟨C, D, K, hC, hK, hloc⟩ := mvpoly_complex_eq_zero_of_poly_lem_4 Z N e S
  obtain ⟨C₀, D₀, h_step_47766⟩ := aux_sym_1741 Z
  refine ⟨aux_nonempty_lem_112 Z, ?_, ?_⟩
  · intro p hp U t ht hpU htp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ := norm_pos_iff.mpr hp.2
    have hu := aux_le_lem_3096 p.1
    have hr : 0 < ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ^ K / (C * (2 + aux_sym_1914 p.1) ^ D) := by
      have : 0 < 2 + aux_sym_1914 p.1 := by linarith
      positivity
    obtain ⟨t', ρ, hρ, -, huniq⟩ := hloc p hp _ hr le_rfl
    have hcont : ContinuousAt t p.1 := (ht.2.1.differentiableAt (ht.1.mem_nhds hpU)).continuousAt
    have h1 : ∀ᶠ q : AuxStruct22 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ^ K /
          (C * (2 + aux_sym_1914 p.1) ^ D)) ∧ ‖q.2 - p.2‖ ≤ ρ ∧ q.1 ∈ U ∧
        ‖t q.1 - p.2‖ ≤ ρ := by
      have hA : ∀ᶠ q : AuxStruct22 n × ℂ in 𝓝 p, q.1 ∈ ball p.1 (‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ ^ K /
          (C * (2 + aux_sym_1914 p.1) ^ D)) :=
        continuous_fst.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
      have hB : ∀ᶠ q : AuxStruct22 n × ℂ in 𝓝 p, q.2 ∈ closedBall p.2 ρ :=
        continuous_snd.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
      have hC' : ∀ᶠ q : AuxStruct22 n × ℂ in 𝓝 p, q.1 ∈ U :=
        continuous_fst.continuousAt.preimage_mem_nhds (ht.1.mem_nhds hpU)
      have hD : ∀ᶠ q : AuxStruct22 n × ℂ in 𝓝 p, t q.1 ∈ closedBall p.2 ρ := by
        have : ContinuousAt (fun q : AuxStruct22 n × ℂ => t q.1) p := hcont.comp continuous_fst.continuousAt
        exact this.preimage_mem_nhds (by rw [htp]; exact closedBall_mem_nhds _ hρ)
      filter_upwards [hA, hB, hC', hD] with q hA hB hC' hD
      exact ⟨hA, mem_closedBall_iff_norm.mp hB, hC', mem_closedBall_iff_norm.mp hD⟩
    filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with q ⟨aux_sym_1386, aux_sym_5010, hq3, hq4⟩ hq
    rw [huniq q.1 aux_sym_1386 q.2 aux_sym_5010 hq.1, huniq q.1 aux_sym_1386 (t q.1) hq4 (ht.2.2 q.1 hq3).1]
  · filter_upwards [EventuallyFilterNs6.eventually_filter_le_lem_43 C₀ C D₀ D K hK hC] with a ha p hp
    have hδ : 0 < ‖MvPolynomial.eval p.1 Z.aux_sym_8326‖ := norm_pos_iff.mpr hp.2
    have hu := aux_le_lem_3096 p.1
    obtain ⟨h1, h2, h3⟩ := ha _ _ hu hδ (h_step_47766 p hp).1
    refine ⟨h2, (h_step_47766 p hp).2.trans h1, ?_⟩
    have aux_sym_3898 : 0 < Z.aux_sym_10411 a p.1 := by
      have : 0 < 2 + aux_sym_1914 p.1 := by linarith
      unfold aux_sym_280.aux_sym_10411; positivity
    obtain ⟨t, ρ, hρ, h_step_1732, -⟩ := hloc p hp (Z.aux_sym_10411 a p.1) aux_sym_3898 h3
    exact ⟨t, h_step_1732⟩

end aux_sym_5167.AuxNs5459
