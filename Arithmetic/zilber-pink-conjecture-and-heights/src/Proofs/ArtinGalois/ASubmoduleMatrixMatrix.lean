import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs1714PolynomialRingsNs756
import Proofs.ArtinGalois.AArtinGaloisNs846
import Proofs.ArtinGalois.AMvpolyPolyEventually
import Proofs.PolynomialRings.ArtinGaloisNs1714PolynomialRingsEqPart2
import Proofs.PolynomialRings.PolynomialRingsNs2280ArtinGaloisEq

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs1714.A

open Filter Topology MvPolynomial TensorLiouvilleNs66

theorem IsSubmoduleMatrixMatrixIffPred (y : Fin 4 → ℂ) (hQ : y 2 ≠ 0) (hR : y 3 ≠ 0) (h : y 2 ^ 3 ≠ y 3 ^ 2) :
    ∃ (z : ℂ → ℂ) (Y : ℂ → Fin 4 → ℂ) (a b c d : ℂ), Y (y 0) = y ∧ a * d - b * c ≠ 0 ∧ ∀ᶠ T in 𝓝 (y 0),
      0 < (z T).im ∧ DifferentiableAt ℂ z T ∧ (∀ e, HasDerivAt (fun u => Y u e) (IsMatrixDetNeZeroPred8 (Y T) e) T) ∧ Y T 0 = T ∧
      artinGaloisDef_834 (z T) = 1728 * Y T 2 ^ 3 / (Y T 2 ^ 3 - Y T 3 ^ 2) ∧ c * z T + d ≠ 0 ∧ T * (c * z T + d) = a * z T + b := by
  obtain ⟨τ, hτ⟩ := PolynomialRingsNs360.J.matrix_linear_mem_lem_374 (1728 * y 2 ^ 3 / (y 2 ^ 3 - y 3 ^ 2))
  have hp : 0 < (τ : ℂ).im := τ.im_pos
  obtain ⟨mvpolyPolyDef_950, core_arithmetic_eq_lem_9840⟩ := artin_galois_ne_zero_lem_240 hp
  rw [show artinGaloisDef_834 τ = _ from (dif_pos hp).trans hτ, div_eq_div_iff (sub_ne_zero.2 h) mvpolyPolyDef_950] at core_arithmetic_eq_lem_9840
  generalize (τ : ℂ) = p at hp mvpolyPolyDef_950 core_arithmetic_eq_lem_9840
  have prop_fld_68 : y 2 ^ 3 * artinGaloisDef_864 p 3 ^ 2 = y 3 ^ 2 * artinGaloisDef_864 p 2 ^ 3 := by linear_combination (-1 / 1728) * core_arithmetic_eq_lem_9840
  have core_arithmetic_eq_lem_23628 : artinGaloisDef_864 p 3 ≠ 0 := fun h0 => mvpolyPolyDef_950 (by
    rw [h0, zero_pow two_ne_zero, mul_zero] at prop_fld_68
    rw [h0, (mul_eq_zero.1 prop_fld_68.symm).resolve_left (pow_ne_zero _ hR)]; simp)
  have h4 : artinGaloisDef_864 p 2 ≠ 0 := fun h0 => mul_ne_zero (pow_ne_zero 3 hQ) (pow_ne_zero 2 core_arithmetic_eq_lem_23628) (by rw [prop_fld_68, h0]; simp)
  obtain ⟨w, polynomial_rings_lt_lem_158, complexAnalyticDef_38, complexAnalyticDef_128⟩ : ∃ w : ℂ, w ≠ 0 ∧ w ^ 2 * artinGaloisDef_864 p 2 = y 2 ∧ w ^ 3 * artinGaloisDef_864 p 3 = y 3 := by
    refine ⟨y 3 * artinGaloisDef_864 p 2 / (y 2 * artinGaloisDef_864 p 3), div_ne_zero (mul_ne_zero hR h4) (mul_ne_zero hQ core_arithmetic_eq_lem_23628), ?_, ?_⟩
    · field_simp
      linear_combination -prop_fld_68
    · field_simp
      linear_combination -prop_fld_68
  obtain ⟨κ, hκ⟩ : ∃ κ : ℂ, κ = 2 * Real.pi * Complex.I / 12 := ⟨_, rfl⟩
  have h_ne_zero_hyp_520 : κ ≠ 0 := by simp [hκ]
  obtain ⟨e, he⟩ : ∃ e, e = y 1 - w * artinGaloisDef_864 p 1 := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℂ → ℂ, ρ = fun T => (1 - e * (T - y 0))⁻¹ := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℂ → ℂ, z = fun T => p + w / κ * ((T - y 0) * ρ T) := ⟨_, rfl⟩
  have IsCoreArithmeticExistsPred468 : ρ (y 0) = 1 := by simp [hρ]
  have z0 : z (y 0) = p := by simp [hz]
  have h1 : ∀ᶠ T in 𝓝 (y 0), ρ T * (1 - e * (T - y 0)) = 1 ∧ HasDerivAt ρ (e * ρ T ^ 2) T ∧
      HasDerivAt z (w / κ * ρ T ^ 2) T := by
    filter_upwards [(show ContinuousAt (fun T => 1 - e * (T - y 0)) (y 0) by fun_prop).eventually_ne
      (y := 0) (by simp)] with T hT
    have linear_recurrence_eq_lem_486 : ρ T * (1 - e * (T - y 0)) = 1 := by rw [hρ]; exact inv_mul_cancel₀ hT
    have linear_recurrence_eq_lem_500 : HasDerivAt ρ (e * ρ T ^ 2) T := by
      rw [hρ]
      refine (((((hasDerivAt_id' T).sub_const (y 0)).const_mul e).const_sub 1).fun_inv hT).congr_deriv ?_
      field_simp
    refine ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, ?_⟩
    rw [hz]
    refine (((((hasDerivAt_id' T).sub_const (y 0)).fun_mul linear_recurrence_eq_lem_500).const_mul (w / κ)).const_add p).congr_deriv ?_
    linear_combination (-(w / κ) * ρ T) * linear_recurrence_eq_lem_486
  refine ⟨z, fun T => ![T, w * ρ T ^ 2 * artinGaloisDef_864 (z T) 1 + e * ρ T, (w * ρ T ^ 2) ^ 2 * artinGaloisDef_864 (z T) 2,
    (w * ρ T ^ 2) ^ 3 * artinGaloisDef_864 (z T) 3], κ * (1 + e * y 0), y 0 * w - κ * p * (1 + e * y 0), e * κ, w - e * κ * p,
    funext fun i => by fin_cases i <;> simp [IsCoreArithmeticExistsPred468, z0, he, complexAnalyticDef_38, complexAnalyticDef_128], fun h0 => mul_ne_zero h_ne_zero_hyp_520 polynomial_rings_lt_lem_158 (by
      linear_combination h0), ?_⟩
  filter_upwards [h1, h1.self_of_nhds.2.2.continuousAt.eventually
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds (show 0 < (z _).im from z0 ▸ hp))] with T ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ linear_recurrence_eq_lem_844
  have linear_recurrence_eq_lem_372 : ∀ i, HasDerivAt (fun u => artinGaloisDef_864 (z u) i) (IsMatrixDetNeZeroPred8 (artinGaloisDef_864 (z T)) i * (w * ρ T ^ 2)) T := fun i =>
    ((has_deriv_eq_lem_38 linear_recurrence_eq_lem_844 i).comp T linear_recurrence_eq_lem_320).congr_deriv (by rw [← hκ]; field_simp)
  have core_arithmetic_le_of_matrix_zmod_lem := (linear_recurrence_eq_lem_500.fun_pow 2).const_mul w
  have core_arithmetic_eq_lem_21820 : w * ρ T ≠ 0 := mul_ne_zero polynomial_rings_lt_lem_158 (left_ne_zero_of_mul_eq_one linear_recurrence_eq_lem_486)
  have core_arithmetic_eq_lem_17608 : κ * (z T - p) = w * ((T - y 0) * ρ T) := by rw [hz]; field_simp; ring
  refine ⟨linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_320.differentiableAt, fun i => ?_, rfl, ?_, fun h0 => core_arithmetic_eq_lem_21820 ?_, ?_⟩
  · fin_cases i
    · exact hasDerivAt_id' T
    · exact ((core_arithmetic_le_of_matrix_zmod_lem.fun_mul (linear_recurrence_eq_lem_372 1)).fun_add (linear_recurrence_eq_lem_500.const_mul e)).congr_deriv (by simp [IsMatrixDetNeZeroPred8]; ring)
    · exact ((core_arithmetic_le_of_matrix_zmod_lem.fun_pow 2).fun_mul (linear_recurrence_eq_lem_372 2)).congr_deriv (by simp [IsMatrixDetNeZeroPred8]; ring)
    · exact ((core_arithmetic_le_of_matrix_zmod_lem.fun_pow 3).fun_mul (linear_recurrence_eq_lem_372 3)).congr_deriv (by simp [IsMatrixDetNeZeroPred8]; ring)
  · have core_arithmetic_eq_lem_2572 := mul_ne_zero core_arithmetic_eq_lem_21820 (left_ne_zero_of_mul_eq_one linear_recurrence_eq_lem_486)
    rw [(artin_galois_ne_zero_lem_240 linear_recurrence_eq_lem_844).2, ← mul_div_mul_left _ _ (pow_ne_zero 6 core_arithmetic_eq_lem_2572)]
    congr 1 <;> simp <;> ring
  · linear_combination h0 - e * core_arithmetic_eq_lem_17608 + w * linear_recurrence_eq_lem_486
  · linear_combination (e * T - 1 - e * y 0) * core_arithmetic_eq_lem_17608 - w * (T - y 0) * linear_recurrence_eq_lem_486

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_20 (a b c d : Fin 2 → ℂ) (h : ∀ i, a i * d i - b i * c i ≠ 0) (H : MvPolynomial (Fin 2) ℂ) (hH : H ≠ 0) :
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

theorem tot_deg_exists_of_mvpoly_poly_lem_6 (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C)
    (h : ∀ i, D (t i) ≠ 0 ∧ IsArtinGaloisEqPred166 D (t i) (P i) (Q i) (R i)) (h1 : D (t 0) = 1) (hH : H ≠ 0) (hG : G ≠ 0)
    (AbelianHeightsNs252 : aeval t H = 0) (MatrixLinearNs2206 : aeval (mvpolyPolyDef_302 Q R) G = 0) : ∃ N ≤ G.totalDegree, PolynomialRingsNs360.IsPolynomialRingsExistsPred266 N (mvpolyPolyDef_302 Q R 0) (mvpolyPolyDef_302 Q R 1) := by
  have ind : AlgebraicIndependent C fun i : ({0} : Finset (Fin 2)) => t i :=
    submodule_mem_lem_6 _ Empty.elim (fun a => a.elim) algebraicIndependent_empty_type fun F hF i _ => by
      have := deriv_sum_eq_of_mvpoly_poly_lem_52 D (fun i : ({0} : Finset (Fin 2)) => t i) F
      rw [hF, map_zero, Fintype.sum_subsingleton _ i] at this
      exact (mul_eq_zero.1 this.symm).resolve_right (h i).1
  have dep : ¬ AlgebraicIndependent C t := fun hi => hH (algebraicIndependent_iff.1 hi H AbelianHeightsNs252)
  obtain ⟨F, artinGaloisDef_144, PolynomialRingsNs1186⟩ : ∃ F : MvPolynomial (Fin 2) C, aeval t F = 0 ∧ aeval t (pderiv 1 F) ≠ 0 := by
    by_contra! hc
    refine dep (submodule_mem_lem_6 t _ Subtype.val_injective ind fun F hF i hi => ?_)
    fin_cases i
    · exact absurd ⟨⟨0, by simp⟩, rfl⟩ hi
    · exact hc F hF
  obtain ⟨θ, h_le_hyp_7984, h_step_hyp_47404, h_step_hyp_20378⟩ := mvpoly_poly_eventually_lem_40 t {0} ind (fun i => by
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
  choose z Y a b c d s1 s2 witt_subspace_eq_lem_2272 using fun i => IsSubmoduleMatrixMatrixIffPred ![t i, P i, Q i, R i] (hQ i) (hR i) (h i).2.1
  have ev := fun i => (show Tendsto (θ i) (𝓝 0) (𝓝 (t i)) from (h_le_hyp_7984 i).2 ▸ (h_le_hyp_7984 i).1.continuousAt).eventually (witt_subspace_eq_lem_2272 i)
  have matrix_linear_eq_lem_6810 := fun i => (h_le_hyp_7984 i).1.eventually_analyticAt
  have h_eq_hyp_6220 : (fun i => θ i 0) = t := funext fun i => (h_le_hyp_7984 i).2
  let f : Fin 2 × Fin 4 → ℂ → ℂ := fun p u => Y p.1 (θ p.1 u) p.2
  have linear_recurrence_eq_lem_96 : ∀ i, Y i (θ i 0) = ![t i, P i, Q i, R i] := fun i => by rw [(h_le_hyp_7984 i).2]; exact s1 i
  have fd : ∀ p, ∀ᶠ u in 𝓝 (0 : ℂ), HasDerivAt (f p) (IsMatrixDetNeZeroPred8 (Y p.1 (θ p.1 u)) p.2 * deriv (θ p.1) u) u := fun p => by
    filter_upwards [ev p.1, matrix_linear_eq_lem_6810 p.1] with u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using (linear_recurrence_eq_lem_486.2.2.1 p.2).comp u linear_recurrence_eq_lem_500.differentiableAt.hasDerivAt
  have fa : ∀ p, AnalyticAt ℂ (f p) 0 := fun p =>
    Complex.analyticAt_iff_eventually_differentiableAt.2 ((fd p).mono fun _ k => k.differentiableAt)
  have h_step_hyp_37228 : ∀ i, ArtinGaloisNs846 C f (θ i) := fun i => (ArtinGaloisNs846.gen (i, 0)).congr ((ev i).mono fun _ k => k.2.2.2.1)
  have d0 : deriv (θ 0) =ᶠ[𝓝 0] fun _ => 1 := (h_step_hyp_47404 ⟨0, by simp⟩).deriv.mono fun u k => by simpa using k
  have core_arithmetic_le_lem_4728 := ArtinGaloisNs846.aeval h_step_hyp_37228 (pderiv 1 F)
  have d1 : ∀ᶠ u in 𝓝 (0 : ℂ), aeval (fun i => θ i u) (pderiv 0 F) + aeval (fun i => θ i u) (pderiv 1 F) *
      deriv (θ 1) u = 0 := by
    filter_upwards [d0, eventually_all.2 matrix_linear_eq_lem_6810, (h_step_hyp_20378 F artinGaloisDef_144).eventually_nhds] with u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
    simpa [linear_recurrence_eq_lem_486] using deriv_sum_eq_zero_of_mvpoly_poly_lem_10 (fun i => (linear_recurrence_eq_lem_500 i).differentiableAt.hasDerivAt) linear_recurrence_eq_lem_320
  have prop_fld_2294 : ∀ i, D (t i) = deriv (θ i) 0 ∧ ArtinGaloisNs846 C f (deriv (θ i)) := Fin.forall_fin_two.2
    ⟨⟨h1.trans d0.self_of_nhds.symm, (ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 1).congr (d0.mono fun u k => by simp [k])⟩, by
      have linear_recurrence_eq_lem_486 := deriv_sum_eq_of_mvpoly_poly_lem_52 D t F
      have linear_recurrence_eq_lem_500 := d1.self_of_nhds
      rw [artinGaloisDef_144, map_zero, Fin.sum_univ_two, h1] at linear_recurrence_eq_lem_486
      rw [h_eq_hyp_6220] at linear_recurrence_eq_lem_500
      exact mul_left_cancel₀ PolynomialRingsNs1186 (by linear_combination -linear_recurrence_eq_lem_486 - linear_recurrence_eq_lem_500),
    ((ArtinGaloisNs846.aeval h_step_hyp_37228 (pderiv 0 F)).mvpoly_poly_eq_lem_14.mul (core_arithmetic_le_lem_4728.inv (h_eq_hyp_6220 ▸ PolynomialRingsNs1186))).congr (by
      filter_upwards [d1, (core_arithmetic_le_lem_4728.matrix_linear_eq_lem_6810 fa).continuousAt.eventually_ne (h_eq_hyp_6220 ▸ PolynomialRingsNs1186)] with u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
      rw [mul_inv_eq_iff_eq_mul₀ linear_recurrence_eq_lem_500]
      linear_combination -linear_recurrence_eq_lem_486)⟩
  have hf : ∀ p, AnalyticAt ℂ (f p) 0 ∧ D (f p 0) = deriv (f p) 0 ∧ ArtinGaloisNs846 C f (deriv (f p)) := by
    rintro ⟨i, e⟩
    refine ⟨fa _, ?_, (ArtinGaloisNs846.mul (g := fun u => IsMatrixDetNeZeroPred8 (Y i (θ i u)) e) ?_ (prop_fld_2294 i).2).congr
      ((fd (i, e)).mono fun u k => k.deriv.symm)⟩
    · rw [(fd (i, e)).self_of_nhds.deriv, ← (prop_fld_2294 i).1]
      obtain ⟨-, -, r1, r2, matrix_linear_le_lem_238⟩ := h i
      simp only [f, linear_recurrence_eq_lem_96]
      fin_cases e <;> simp [IsMatrixDetNeZeroPred8, r1, r2, matrix_linear_le_lem_238, mul_comm]
    · have g1 := ArtinGaloisNs846.gen (C := C) (f := f) (i, 1)
      have g2 := ArtinGaloisNs846.gen (C := C) (f := f) (i, 2)
      have coreArithmeticDef_2204 := ArtinGaloisNs846.gen (C := C) (f := f) (i, 3)
      fin_cases e
      · exact (ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 1).congr (Eventually.of_forall fun u => by simp [IsMatrixDetNeZeroPred8])
      · exact (g1.pow 2).core_arithmetic_prop_lem_12 g2
      · exact (ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 4).mul ((g1.mul g2).core_arithmetic_prop_lem_12 coreArithmeticDef_2204)
      · exact (ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 6).mul ((g1.mul coreArithmeticDef_2204).core_arithmetic_prop_lem_12 (g2.pow 2))
  have x0 : ∀ i, artinGaloisDef_834 (z i (θ i 0)) = mvpolyPolyDef_302 Q R i := fun i => by rw [(ev i).self_of_nhds.2.2.2.2.1, linear_recurrence_eq_lem_96]; rfl
  have primeDef_258 : ∀ i, ArtinGaloisNs846 C f fun u => artinGaloisDef_834 (z i (θ i u)) := fun i =>
    (((ArtinGaloisNs846.polynomial_rings_eq_of_mvpoly_poly_lem_4 1728).mul ((ArtinGaloisNs846.gen (i, 2)).pow 3)).mul ((((ArtinGaloisNs846.gen (i, 2)).pow 3).core_arithmetic_prop_lem_12 ((ArtinGaloisNs846.gen (i, 3)).pow 2)).inv
      (by simpa [f, linear_recurrence_eq_lem_96, sub_eq_zero] using (h i).2.1))).congr ((ev i).mono fun u k => k.2.2.2.2.1.symm)
  have norm_abs_le_lem_50 : ∀ i, AnalyticAt ℂ (fun u => z i (θ i u)) 0 := fun i => Complex.analyticAt_iff_eventually_differentiableAt.2 (by
    filter_upwards [ev i, matrix_linear_eq_lem_6810 i] with u linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 using linear_recurrence_eq_lem_486.2.1.comp u linear_recurrence_eq_lem_500.differentiableAt)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((eventually_all.2 fun i => (ev i).and
    ((norm_abs_le_lem_50 i).eventually_analyticAt.and ((primeDef_258 i).matrix_linear_eq_lem_6810 fa).eventually_analyticAt)).and ((h_step_hyp_20378 H AbelianHeightsNs252).and
      ((ArtinGaloisNs846.aeval primeDef_258 G).mvpoly_poly_eq_lem_20 D hf (by simpa only [x0] using MatrixLinearNs2206))))
  have IsAbsEqZeroPred22 : ∀ i, AnalyticOnNhd ℂ (fun u => z i (θ i u)) (Metric.ball 0 δ) := fun i u hu => ((hb u hu).1 i).2.1
  have inj := map_injective (σ := Fin 2) (algebraMap C ℂ) (algebraMap C ℂ).injective
  obtain ⟨H', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_eq_zero_of_mvpoly_poly_lem_20 a b c d s2 (map (algebraMap C ℂ) H) ((map_ne_zero_iff _ inj).2 hH)
  have core_arithmetic_le_lem_4224 : ∀ i, ∃ s s', (ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 i)).1 s ≠ (ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 i)).1 s' := fun i => by
    by_contra! hc
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ : ∃ v, ∀ᶠ u in 𝓝 (0 : ℂ), z i (θ i u) = v :=
      ⟨_, (ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_iff_of_analytic_lem hδ _ (IsAbsEqZeroPred22 i) (z i (θ i ((δ * (1 / 2 : ℝ) : ℝ) : ℂ)))).1 fun s => by
        simpa [ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22] using hc s ⟨1 / 2, by norm_num⟩⟩
    refine (h i).1 ((prop_fld_2294 i).1.trans ((hasDerivAt_const 0 ((a i * v + b i) / (c i * v + d i))).congr_of_eventuallyEq
      ?_).deriv)
    filter_upwards [core_arithmetic_eq_lem_15176, ev i] with u linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844
    rw [← linear_recurrence_eq_lem_320]
    exact eq_div_of_mul_eq linear_recurrence_eq_lem_844.2.2.2.2.2.1 linear_recurrence_eq_lem_844.2.2.2.2.2.2
  have hm := fun s : Z.ArtinGaloisStruct74 => hb _ (ArtinGaloisNs2896.MatrixLinearNs776.complex_analytic_mem_lem_6 hδ s.2)
  have e2 : ∀ v : Fin 2 → ℂ, ![v 0, v 1] = v := fun v => funext fun k => by fin_cases k <;> rfl
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := Z.IsComplexAnalyticEqPred260 Z.ComplexAnalyticNs184.complex_analytic_eq_lem_348 _ _ (ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 0)).2 (ArtinGaloisNs2896.MatrixLinearNs776.abs_ne_zero_of_mvpoly_poly_lem_22 hδ _ (IsAbsEqZeroPred22 1)).2
    (fun s => ((hm s).1 0).1.1) (fun s => ((hm s).1 1).1.1) (core_arithmetic_le_lem_4224 0) (core_arithmetic_le_lem_4224 1) H' (map (algebraMap C ℂ) G) linear_recurrence_eq_lem_486
    ((map_ne_zero_iff _ inj).2 hG) (fun s => (congrArg (eval · H') (e2 fun i => z i (θ i _))).trans
      (linear_recurrence_eq_lem_500 _ _ (fun i => ((hm s).1 i).1.2.2.2.2.2.2) ((eval_map ..).trans (hm s).2.1)))
    fun s => (congrArg (eval · _) (e2 fun i => artinGaloisDef_834 (z i (θ i _)))).trans ((eval_map ..).trans (hm s).2.2)
  obtain ⟨Φ, -, hΦ⟩ := polynomial_rings_eq_lem_6718 N (Nat.pos_of_ne_zero fun h0 =>
    PolynomialRingsNs360.polynomial_rings_eq_lem_5200 _ _ (h0 ▸ polynomial_rings_not_lem_24 ⟨1 / 2, by norm_num⟩))
  refine ⟨N, n1.trans ((degreeOf_le_totalDegree _ _).trans (Finset.sup_mono (support_map_subset _ _))), (hΦ _ _).1 ?_⟩
  have linear_recurrence_eq_lem_320 := (ArtinGaloisNs2896.MatrixLinearNs776.matrix_linear_iff_of_analytic_lem hδ (fun u => aeval (fun i => artinGaloisDef_834 (z i (θ i u))) Φ) (fun u hu =>
    Z.PolynomialRingsNs366.mvpoly_poly_eq_lem_64 _ u (fun i => ((hb u hu).1 i).2.2) Φ) 0).1 fun s =>
      (congrArg (aeval · Φ) (e2 _).symm).trans ((hΦ _ _).2 (polynomial_rings_not_lem_24 s))
  simpa only [x0, e2] using linear_recurrence_eq_lem_320.self_of_nhds

end ArtinGaloisNs1714.A

theorem ArtinGaloisNs1714.artin_galois_eq_lem_5350 : ArtinGaloisNs1714.IsSumIffPred26 → ArtinGaloisNs1714.MvpolyPolyAnalyticStruct4 := by
  intro _ C D t P Q R H G h
  refine ArtinGaloisNs1714.A.tot_deg_exists_of_mvpoly_poly_lem_6 C ((D (t 0))⁻¹ • D) t P Q R H G (fun i => ?_) (inv_mul_cancel₀ (h 0).1)
  obtain ⟨a, b, r1, r2, matrix_linear_le_lem_238⟩ := h i
  refine ⟨mul_ne_zero (inv_ne_zero (h 0).1) a, b, ?_, ?_, ?_⟩ <;>
    simp only [Derivation.smul_apply, smul_eq_mul, r1, r2, matrix_linear_le_lem_238, mul_assoc]
