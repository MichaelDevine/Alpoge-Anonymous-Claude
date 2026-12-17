import Mathlib
import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly23
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyNeZero4
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEqZero2
import Proofs.MvPolynomial.MvpolyFinsetFinsupp
import Proofs.MvPolynomial.MvpolyPolyMatrixEq27

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs3786.A

open Filter Topology MvPolynomial aux_sym_2662

theorem aux_sym_3958 (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (aux_sym_9299 (Y T) e) T) ∧ Y T 0 = T ∧
      aux_sym_5590 (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := aux_sym_1422.J.aux_lem_4689 (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨aux_sym_7167, aux_sym_4350⟩ := ne_zero_of_complex_lem_22 hp
  rw [show aux_sym_5590 τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) aux_sym_7167] at aux_sym_4350
  generalize (τ : ℂ) = p at hp aux_sym_7167 aux_sym_4350
  have aux_sym_725 : y 2 ^ 3 * aux_sym_5721 p 3 ^ 2 = y 3 ^ 2 * aux_sym_5721 p 2 ^ 3 := by linear_combination (-1 / 1728) * aux_sym_4350
  have aux_sym_10106 : aux_sym_5721 p 3 ≠ 0 := fun h0 => aux_sym_7167 (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at aux_sym_725
    rw [h0, (mul_eq_zero.1 aux_sym_725.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : aux_sym_5721 p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 aux_sym_10106) (by rw [aux_sym_725, h0]; simp)
  obtain ⟨w, aux_sym_6643, aux_sym_2416, aux_sym_9490⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * aux_sym_5721 p 2 = y 2 ∧ w ^ 3 * aux_sym_5721 p 3 = y 3 := by
    refine ⟨y 3 * aux_sym_5721 p 2 / (y 2 * aux_sym_5721 p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ aux_sym_10106), ?_, ?_⟩
    · field_simp
      linear_combination -aux_sym_725
    · field_simp
      linear_combination -aux_sym_725
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have h_step_15108 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * aux_sym_5721 p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have aux_sym_9724 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have aux_sym_5336 : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have aux_sym_5555 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨aux_sym_5336, aux_sym_5555, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul aux_sym_5555).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * aux_sym_5336
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * aux_sym_5721 (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * aux_sym_5721 (z T) 2,
    (w * ρ T ^ 2) ^ 3 * aux_sym_5721 (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [aux_sym_9724, z0, he, aux_sym_2416, aux_sym_9490], fun h0 => mul_ne_zero h_step_15108 aux_sym_6643 (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ aux_sym_9236
  have aux_sym_4183 : ∀ i, HasDerivAt (fun u => aux_sym_5721 (z u) i) (aux_sym_9299 (aux_sym_5721 (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((complex_deriv_lem_79 aux_sym_9236 i).comp T aux_sym_3657).congr_deriv (by rw [← hκ]; field_simp)
  have aux_sym_7150 := (aux_sym_5555.fun_pow 2).const_mul w
  have aux_sym_9378 : w * ρ T ≠ 0 := mul_ne_zero aux_sym_6643 (left_ne_zero_of_mul_eq_one aux_sym_5336)
  have aux_sym_7587 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨aux_sym_9236, aux_sym_3657.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => aux_sym_9378 ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((aux_sym_7150.fun_mul (aux_sym_4183 1)).fun_add (aux_sym_5555.const_mul e)).congr_deriv (by simp [aux_sym_9299]; ring)
    · exact ((aux_sym_7150.fun_pow 2).fun_mul (aux_sym_4183 2)).congr_deriv (by simp [aux_sym_9299]; ring)
    · exact ((aux_sym_7150.fun_pow 3).fun_mul (aux_sym_4183 3)).congr_deriv (by simp [aux_sym_9299]; ring)
  · have aux_sym_1301 := mul_ne_zero aux_sym_9378 (left_ne_zero_of_mul_eq_one aux_sym_5336)
    rw [(ne_zero_of_complex_lem_22 aux_sym_9236).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 aux_sym_1301)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * aux_sym_7587 + w * aux_sym_5336
  · linear_combination (e * T - 1 - e * y 0) * aux_sym_7587 - w * (T - y 0) * aux_sym_5336

theorem aux_sym_1354 (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
    ∃ H' : MvPolynomial (Fin 2) ℂ, H' ≠ 0 ∧ ∀ z T : Fin 2 → ℂ, (∀ i, T i * (c i * z i + d i) = a i * z i + b i) →
      eval T H = 0 → eval z H' = 0 := by
  have key : ∀ H : MvPolynomial (Fin 2) ℂ, ∃ (n : ℕ) (H' : MvPolynomial (Fin 2) ℂ), ∀ z T : Fin 2 → ℂ,
      (∀ i, T i * (c i * z i + d i) = a i * z i + b i) → eval z H' = (∏ i, (c i * z i + d i)) ^ n * eval T H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C u => exact ⟨0, C u, by simp⟩
    | add p q hp hq =>
      obtain ⟨n, p', hp⟩ := hp
      obtain ⟨m, q', hq⟩ := hq
      refine ⟨n + m, p' * (∏ i, (C (c i) * X i + C (d i))) ^ m + q' * (∏ i, (C (c i) * X i + C (d i))) ^ n,
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_pow, map_prod, eval_C, eval_X, hp z T e, hq z T e]
      ring
    | mul_X p k hp =>
      obtain ⟨n, p', hp⟩ := hp
      refine ⟨n + 1, p' * ((C (a k) * X k + C (b k)) * ∏ i ∈ Finset.univ.erase k, (C (c i) * X i + C (d i))),
        fun z T e => ?_⟩
      simp only [map_add, map_mul, map_prod, eval_C, eval_X, hp z T e, ← e k]
      rw [mul_assoc (T k), Finset.mul_prod_erase _ (fun i => c i * z i + d i) (Finset.mem_univ k)]
      ring
  obtain ⟨n, H', k⟩ := key H
  refine ⟨H', fun h0 => hH (funext_set (fun i => {a i / c i}ᶜ)
    (fun i => (Set.finite_singleton _).infinite_compl) fun T hT => ?_), fun z T e h0 => by rw [k z T e, h0, mul_zero]⟩
  have h1 : ∀ i, a i - c i * T i ≠ 0 := fun i h2 => by
    by_cases hc : c i = 0
    · exact h i (by linear_combination d i * h2 + (d i * T i - b i) * hc)
    · exact hT i trivial (by rw [Set.mem_singleton_iff, eq_div_iff hc]; linear_combination -h2)
  have h2 := k (fun i => (d i * T i - b i) / (a i - c i * T i)) T fun i => by
    linear_combination -div_mul_cancel₀ (d i * T i - b i) (h1 i)
  rw [h0, map_zero] at h2
  refine ((mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun i _ h3 => h i ?_))).trans
    (map_zero _).symm
  linear_combination (a i - c i * T i) * h3 - c i * div_mul_cancel₀ (d i * T i - b i) (h1 i)

theorem aux_sym_6600 (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ auxDef_1317 D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (aux_sym_4554 : aeval t H = 0) (aux_sym_8465 : aeval (auxDef_2825 Q R) G = 0) : ∃ N ≤ G.totalDegree, aux_sym_1422.complexDef_349 N (auxDef_2825 Q R 0) (auxDef_2825 Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    aux_decl_184 _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := mvpoly_aeval_eq_of_derivation_lem_10 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H aux_sym_4554)
  obtain ⟨F, aux_sym_849, aux_sym_5369⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (aux_decl_184 t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, h_step_28617, h_step_41897, h_step_18029⟩ := aux_sym_7778 t {0} ind (fun i => by
    fin_cases i
    · exact isAlgebraic_algebraMap (⟨t 0, IntermediateField.subset_adjoin _ _ ⟨⟨0, by simp⟩, rfl⟩⟩ :
        IntermediateField.adjoin C (Set.range fun i : ({0} : Finset (Fin 2)) => t i))
    · refine IntermediateField.isAlgebraic_adjoin_iff.2 (by_contra fun ht => dep ?_)
      convert ((ind.option_iff_transcendental (t 1)).2 ht).comp ![some ⟨0, by simp⟩, none] (by decide) using 1
      exact funext fun k => by fin_cases k <;> rfl) (fun i u => t i + u) fun i => ⟨by fun_prop, by simp⟩
  have hQ : ∀ i, Q i ≠ 0 := fun i h0 => by
    obtain ⟨a, b, -, c, -⟩ := h i
    rw [h0] at b c
    rw [map_zero, zero_eq_mul, or_iff_right a] at c
    exact b (by rw [show R i = 0 by linear_combination (-1 / 4) * c]; simp)
  have hR : ∀ i, R i ≠ 0 := fun i h0 => by
    obtain ⟨a, -, -, -, c⟩ := h i
    rw [h0, map_zero, zero_eq_mul, or_iff_right a] at c
    exact pow_ne_zero 2 (hQ i) (by linear_combination (-1 / 6) * c)
  choose z Y a b c d s1 s2 aux_sym_7098 using fun i => aux_sym_3958 ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (h_step_28617 i).2 ▸ (h_step_28617 i).1.continuousAt).eventually (aux_sym_7098 i)
  have aux_sym_5420 := fun i => (h_step_28617 i).1.eventually_analyticAt
  have h_step_35819 : (fun i => θ i 0) = t := funext fun i => (h_step_28617 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have aux_sym_1305 : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(h_step_28617 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (aux_sym_9299 (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, aux_sym_5420 p.1] with u aux_sym_5336 aux_sym_5555 using (aux_sym_5336.2.2.1 p.2).comp u aux_sym_5555.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have h_step_32873 : ∀ i, AuxStruct101 C f (θ i) := fun i => (AuxStruct101.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (h_step_41897 ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have aux_sym_7635 := AuxStruct101.aeval h_step_32873 (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 aux_sym_5420, (h_step_18029 F aux_sym_849).eventually_nhds] with u aux_sym_5336 aux_sym_5555 aux_sym_3657
    simpa [aux_sym_5336] using mvpoly_aeval_lem_33 (fun i => (aux_sym_5555 i).differentiableAt.hasDerivAt) aux_sym_3657
  have h_step_53478 : ∀ i, D (t i) = deriv (θ i) 0 ∧ AuxStruct101 C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (AuxStruct101.aux_sym_121 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have aux_sym_5336 := mvpoly_aeval_eq_of_derivation_lem_10 D t F
      have aux_sym_5555 := d1.self_of_nhds
      rw [aux_sym_849, map_zero, Fin.sum_univ_two, h1] at aux_sym_5336
      rw [h_step_35819] at aux_sym_5555
      exact mul_left_cancel₀ aux_sym_5369 (by linear_combination -aux_sym_5336 - aux_sym_5555),
    ((AuxStruct101.aeval h_step_32873 (pderiv 0 F)).aux_sym_191.mul (aux_sym_7635.inv (h_step_35819 ▸ aux_sym_5369))).congr (by
      filter_upwards [d1, (aux_sym_7635.aux_sym_5420 fa).continuousAt.eventually_ne (h_step_35819 ▸ aux_sym_5369)] with u aux_sym_5336 aux_sym_5555
      rw [mul_inv_eq_iff_eq_mul₀ aux_sym_5555]
      linear_combination -aux_sym_5336)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ AuxStruct101 C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (AuxStruct101.mul (g := fun u => aux_sym_9299 (Y i (θ i u)) e) ?_ (h_step_53478 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (h_step_53478 i).1]
      obtain ⟨-, -, r1, r2, aux_sym_1252⟩ := h i
      simp only [f, aux_sym_1305]
      fin_cases e <;> simp [aux_sym_9299, r1, r2, aux_sym_1252, mul_comm]
    · have g1 := AuxStruct101.gen (C := C) (f := f) (i, 1)
      have g2 := AuxStruct101.gen (C := C) (f := f) (i, 2)
      have aux_sym_8244 := AuxStruct101.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (AuxStruct101.aux_sym_121 1).congr (Eventually.of_forall fun u => by simp [aux_sym_9299])
      · exact (g1.pow 2).aux_sym_60 g2
      · exact (AuxStruct101.aux_sym_121 4).mul ((g1.mul g2).aux_sym_60 aux_sym_8244)
      · exact (AuxStruct101.aux_sym_121 6).mul ((g1.mul aux_sym_8244).aux_sym_60 (g2.pow 2))
  have x0 : ∀ i, aux_sym_5590 (z i (θ i 0)) = auxDef_2825 Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, aux_sym_1305]; rfl
  have aux_sym_9982 : ∀ i, AuxStruct101 C f fun u => aux_sym_5590 (z i (θ i u)) := fun i =>
    (((AuxStruct101.aux_sym_121 1728).mul ((AuxStruct101.gen (i, 2)).pow 3)).mul ((((AuxStruct101.gen (i, 2)).pow 3).aux_sym_60 ((AuxStruct101.gen (i, 3)).pow 2)).inv
      (by simpa [f, aux_sym_1305, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have aux_sym_3384 : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, aux_sym_5420 i] with u aux_sym_5336 aux_sym_5555 using aux_sym_5336.2.1.comp u aux_sym_5555.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((aux_sym_3384 i).eventually_analyticAt.and ((aux_sym_9982 i).aux_sym_5420 fa).eventually_analyticAt)).and ((h_step_18029 H aux_sym_4554).and
      ((AuxStruct101.aeval aux_sym_9982 G).aux_sym_256 D hf (by simpa only [x0] using aux_sym_8465))))
  have aux_sym_7132 : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', aux_sym_5336, aux_sym_5555⟩ := aux_sym_1354 a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have aux_sym_6833 : ∀ i, ∃ s s', (AuxNs6287.aux_sym_2723.aux_sym_8474 hδ _ (aux_sym_7132 i)).1 s ≠ (AuxNs6287.aux_sym_2723.aux_sym_8474 hδ _ (aux_sym_7132 i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, aux_sym_6589⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (AuxNs6287.aux_sym_2723.complex_eventually_iff_of_dist_lem hδ _ (aux_sym_7132 i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [AuxNs6287.aux_sym_2723.aux_sym_8474] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((h_step_53478 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [aux_sym_6589, ev i] with u aux_sym_3657 aux_sym_9236
    rw [← aux_sym_3657]
    exact eq_div_of_mul_eq aux_sym_9236.2.2.2.2.2.1 aux_sym_9236.2.2.2.2.2.2
  have hm := fun s : Z.auxDef_1609 => hb _ (AuxNs6287.aux_sym_2723.aux_lem_556 hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, aux_sym_6544⟩ := Z.aux_decl_861 Z.DerivationMvpolyNs40.aux_lem_10989 _ _ (AuxNs6287.aux_sym_2723.aux_sym_8474 hδ _ (aux_sym_7132 0)).2 (AuxNs6287.aux_sym_2723.aux_sym_8474 hδ _ (aux_sym_7132 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (aux_sym_6833 0) (aux_sym_6833 1) H' (map (algebraMap C ℂ) G) aux_sym_5336
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (aux_sym_5555 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => aux_sym_5590 (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := aux_lem_30133 N (Nat.pos_of_ne_zero fun h0 =>
    aux_sym_1422.of_complex_lem_649 _ _ (h0 ▸ aux_sym_6544 ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have aux_sym_3657 := (AuxNs6287.aux_sym_2723.complex_eventually_iff_of_dist_lem hδ (fun u => aeval (fun i => aux_sym_5590 (z i (θ i u))) Φ) (fun u hu =>
    Z.IntermediateFieldMvpolyNs10.mvpoly_complex_lem_4 _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (aux_sym_6544 s))
  simpa only [x0, e2] using aux_sym_3657.self_of_nhds

end AuxNs3786.A

theorem AuxNs3786.aux_lem_17160 : AuxNs3786.auxDef_11301 → AuxNs3786.auxDef_4220 := by
  intro _ C D t P Q R H G h
  refine AuxNs3786.A.aux_sym_6600 C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, aux_sym_1252⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, aux_sym_1252, mul_assoc]
