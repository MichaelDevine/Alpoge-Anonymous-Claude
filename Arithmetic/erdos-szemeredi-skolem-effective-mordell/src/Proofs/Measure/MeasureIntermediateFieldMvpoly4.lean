module
public import Proofs.Measure.MeasureNumberFieldKaehler

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial MeasureTheory Filter Topology

variable {g M : ℕ} {L F : Type} [Field L] [Field F] [Algebra L F] {i : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}

private def complexDef_56 (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ i (fun c => aux_sym_3667 M τ z c) P

private theorem eq_of_mvpoly_complex_lem_21 (P : MvPolynomial (aux_sym_10374 g M) L)
    (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 i τ (Equiv.refl _) (fun _ => 1) P z = complexDef_56 i τ P z := by
  simp [mvpolyMatrixRingHomDef_3, complexDef_56]

private theorem eq_zero_of_mvpoly_complex_lem_8 {P : MvPolynomial (aux_sym_10374 g M) L}
    (hP : P ∈ mvpolyMatrixIdealDef_10 L i τ M) (z : Fin g → ℂ) : complexDef_56 i τ P z = 0 := by
  have key : ∀ Q : MvPolynomial (aux_sym_10374 g M) L,
      (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i)
        (fun c z => aux_sym_3667 M τ z c) Q) z = complexDef_56 i τ Q z := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [complexDef_56]
    | add p q hp hq => simp_all [complexDef_56]
    | mul_X p c hp => simp_all [complexDef_56]
  rw [mvpolyMatrixIdealDef_10, RingHom.mem_ker] at hP
  rw [← key, hP]
  rfl

private theorem ne_zero_of_mvpoly_lem_16 (h_step_6393 : mvpolyMatrixRingHomDef_21) (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, complexDef_56 i τ Q z ≠ 0 := by
  have hQ' : Q ∉ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact hQ
  exact h_step_6393 g M τ hτ L i Q hQ'

private theorem of_mvpoly_lem_292 (h_step_6393 : mvpolyMatrixRingHomDef_21) (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {P Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      complexDef_56 i τ P z / complexDef_56 i τ Q z := by
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ ρ P / ρ Q = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, rfl⟩
  have h_step_45035 : ∀ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (ρ P / ρ Q) z =
      complexDef_56 i τ hex.choose.1 z / complexDef_56 i τ hex.choose.2 z := by
    intro z
    rw [mvpolyMatrixRingHomDef_22]
    split_ifs
    rw [eq_of_mvpoly_complex_lem_21, eq_of_mvpoly_complex_lem_21]
  obtain ⟨hQ', hx⟩ := hex.choose_spec
  have hrel : hex.choose.1 * Q - P * hex.choose.2 ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hρ, RingHom.mem_ker, map_sub, map_mul, map_mul, sub_eq_zero]
    rw [div_eq_div_iff hQ hQ'] at hx
    exact hx.symm
  filter_upwards [ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hQ,
    ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hQ'] with z hz hz'
  have h0 := eq_zero_of_mvpoly_complex_lem_8 hrel z
  rw [h_step_45035, div_eq_div_iff hz' hz]
  simp only [complexDef_56, eval₂_sub, eval₂_mul] at h0 ⊢
  linear_combination h0

private theorem mvpoly_ne_zero_lem_12 (hM : 0 < M) {x : F} (hx : x ∈ intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨X c, _, h0, rfl⟩
  | algebraMap a => exact ⟨C a, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    refine ⟨P * S + R * Q, Q * S, by simp [hQ, hS], ?_⟩
    rw [div_add_div _ _ hQ hS]
    simp only [map_add, map_mul]
    ring
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨R, S, hS, rfl⟩ := hy
    exact ⟨P * R, Q * S, by simp [hQ, hS], by rw [div_mul_div_comm]; simp⟩

private theorem of_mvpoly_lem_411 (h_step_6393 : mvpolyMatrixRingHomDef_21) (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (x * y) z =
      mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ x z *
        mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_step_22712 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q * (ρ R / ρ S) = ρ (P * R) / ρ (Q * S) := by
    rw [map_mul, map_mul, div_mul_div_comm]
  filter_upwards [of_mvpoly_lem_292 (P := P) h_step_6393 hτ hρ hQ, of_mvpoly_lem_292 (P := R) h_step_6393 hτ hρ hS,
    of_mvpoly_lem_292 (P := P * R) h_step_6393 hτ hρ h_step_22712] with z h1 h2 h3
  rw [e, h1, h2, h3]
  simp only [complexDef_56, eval₂_mul]
  rw [div_mul_div_comm]

private theorem of_mvpoly_lem_127 (h_step_6393 : mvpolyMatrixRingHomDef_21) (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {x y : F}
    (hx : ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (hy : ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ y = ρ P / ρ Q) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (x + y) z =
      mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ x z +
        mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ y z := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨R, S, hS, rfl⟩ := hy
  have h_step_22712 : ρ (Q * S) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hQ hS
  have e : ρ P / ρ Q + ρ R / ρ S = ρ (P * S + R * Q) / ρ (Q * S) := by
    rw [div_add_div _ _ hQ hS]; simp only [map_add, map_mul]; ring
  filter_upwards [of_mvpoly_lem_292 (P := P) h_step_6393 hτ hρ hQ, of_mvpoly_lem_292 (P := R) h_step_6393 hτ hρ hS,
    of_mvpoly_lem_292 (P := P * S + R * Q) h_step_6393 hτ hρ h_step_22712, ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hQ,
    ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hS] with z h1 h2 h3 hq hs
  rw [e, h1, h2, h3, div_add_div _ _ hq hs]
  simp only [complexDef_56, eval₂_mul, eval₂_add]
  ring

private theorem alg_hom_eq_lem_106 (h_step_6393 : mvpolyMatrixRingHomDef_21) (hτ : AuxNs1421 τ)
    (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (a : L) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (algebraMap L F a) z = i a := by
  have h : algebraMap L F a = ρ (C a) / ρ 1 := by simp
  filter_upwards [of_mvpoly_lem_292 (P := C a) (Q := 1) h_step_6393 hτ hρ (by simp)] with z hz
  rw [h, hz]
  simp [complexDef_56]

private theorem complex_of_mvpoly_lem_3 (hAn : matrixComplexDef_198) (hτ : AuxNs1421 τ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    AnalyticOnNhd ℂ (complexDef_56 i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : complexDef_56 i τ (C a : MvPolynomial (aux_sym_10374 g M) L) = fun _ => i a := by
      funext z; simp [complexDef_56]
    rw [e]; exact analyticOnNhd_const
  | add p q hp hq =>
    have e : complexDef_56 i τ (p + q) = fun z => complexDef_56 i τ p z +
        complexDef_56 i τ q z := by
      funext z; simp [complexDef_56]
    rw [e]; exact hp.add hq
  | mul_X p c hp =>
    have e : complexDef_56 i τ (p * X c) = fun z => complexDef_56 i τ p z *
        aux_sym_3667 M τ z c := by
      funext z; simp [complexDef_56]
    rw [e]; exact hp.mul (hAn g M τ hτ c)

private theorem aux_eq_zero_lem_552 {f h : (Fin g → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f Set.univ) (hh : AnalyticOnNhd ℂ h Set.univ)
    (hfh : ∀ z, f z * h z = 0) (z₀ : Fin g → ℂ) (hz₀ : f z₀ ≠ 0) : ∀ z, h z = 0 := by
  have aux_sym_398 : h =ᶠ[𝓝 z₀] 0 := by
    filter_upwards [(hf z₀ (Set.mem_univ _)).continuousAt.eventually_ne hz₀] with z hz
    exact (mul_eq_zero.1 (hfh z)).resolve_left hz
  intro z
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z₀)
    aux_sym_398 (Set.mem_univ z)

private theorem eq_zero_of_complex_finset_lem_8 {ι : Type} (S : Finset ι)
    (u : ι → (Fin g → ℂ) → ℂ) (hu : ∀ r, AnalyticOnNhd ℂ (u r) Set.univ)
    (h : ∀ z, ∏ r ∈ S, u r z = 0) : ∃ r ∈ S, ∀ z, u r z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact absurd (h 0) (by simp)
  | @insert a s ha ih =>
    by_cases h0 : ∀ z, u a z = 0
    · exact ⟨a, Finset.mem_insert_self a s, h0⟩
    push Not at h0
    obtain ⟨z₀, hz₀⟩ := h0
    have aux_sym_8200 : AnalyticOnNhd ℂ (fun z => ∏ r ∈ s, u r z) Set.univ := by
      have := Finset.analyticOnNhd_prod (𝕜 := ℂ) s (fun r _ => hu r)
      convert this using 1
      funext z
      simp [Finset.prod_apply]
    obtain ⟨r, hr, hr0⟩ := ih (aux_eq_zero_lem_552 (hu a) aux_sym_8200
      (fun z => by rw [← Finset.prod_insert (f := fun r => u r z) ha]; exact h z) z₀ hz₀)
    exact ⟨r, Finset.mem_insert_of_mem hr, hr0⟩

private theorem complex_eq_of_mvpoly_lem_3 (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21)
    (hτ : AuxNs1421 τ) (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) {x : F}
    (hx : ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ x = ρ P / ρ Q)
    (halg : IsAlgebraic L x) :
    ∃ r : ℂ, ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ x z = r := by
  obtain ⟨P, Q, hQ, rfl⟩ := hx
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree
  set R : MvPolynomial (aux_sym_10374 g M) L :=
    ∑ n ∈ Finset.range (d + 1), C (p.coeff n) * P ^ n * Q ^ (d - n) with hR
  have h_step_18650 : ρ R = 0 := by
    have key : ρ R = ρ Q ^ d * Polynomial.aeval (ρ P / ρ Q) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, hR, map_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.algHom_C, Algebra.smul_def, div_pow,
        ← pow_mul_pow_sub (ρ Q) hn']
      field_simp
    rw [key, hpx, mul_zero]
  have hmem : R ∈ mvpolyMatrixIdealDef_10 L i τ M := by
    rw [← hρ, RingHom.mem_ker]
    exact h_step_18650
  have aux_sym_3246 : ∀ z, ∑ n ∈ Finset.range (d + 1), i (p.coeff n) * complexDef_56 i τ P z ^ n *
      complexDef_56 i τ Q z ^ (d - n) = 0 := by
    intro z
    have h0 := eq_zero_of_mvpoly_complex_lem_8 hmem z
    simpa [hR, complexDef_56, MvPolynomial.eval₂_sum] using h0
  have hp' : p.map i ≠ 0 := Polynomial.map_ne_zero hp0
  have aux_sym_5102 : ∀ z, complexDef_56 i τ Q z ≠ 0 →
      (p.map i).eval (complexDef_56 i τ P z / complexDef_56 i τ Q z) = 0 := by
    intro z hz
    rw [Polynomial.eval_eq_sum_range, Polynomial.natDegree_map_eq_of_injective i.injective]
    have e : ∑ n ∈ Finset.range (d + 1), (p.map i).coeff n *
        (complexDef_56 i τ P z / complexDef_56 i τ Q z) ^ n =
        (complexDef_56 i τ Q z ^ d)⁻¹ * ∑ n ∈ Finset.range (d + 1), i (p.coeff n) *
          complexDef_56 i τ P z ^ n * complexDef_56 i τ Q z ^ (d - n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn' : n ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
      rw [Polynomial.coeff_map, div_pow, ← pow_mul_pow_sub (complexDef_56 i τ Q z) hn']
      field_simp
    rw [e, aux_sym_3246 z, mul_zero]
  have hPa := complex_of_mvpoly_lem_3 (i := i) hAn hτ P
  have hQa := complex_of_mvpoly_lem_3 (i := i) hAn hτ Q
  have hPc : Continuous (complexDef_56 i τ P) := continuousOn_univ.1 hPa.continuousOn
  have aux_sym_9943 : Continuous (complexDef_56 i τ Q) := continuousOn_univ.1 hQa.continuousOn
  set S := (p.map i).roots.toFinset
  have hG : ∀ z, ∏ r ∈ S, (complexDef_56 i τ P z - r * complexDef_56 i τ Q z) = 0 := by
    have hcont : Continuous fun z =>
        ∏ r ∈ S, (complexDef_56 i τ P z - r * complexDef_56 i τ Q z) :=
      continuous_finsetProd _ fun r _ => hPc.sub (continuous_const.mul aux_sym_9943)
    have hae : (fun z => ∏ r ∈ S, (complexDef_56 i τ P z - r * complexDef_56 i τ Q z))
        =ᵐ[volume] fun _ => 0 := by
      filter_upwards [ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hQ] with z hz
      apply Finset.prod_eq_zero (i := complexDef_56 i τ P z / complexDef_56 i τ Q z)
      · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp']
        exact aux_sym_5102 z hz
      · rw [div_mul_cancel₀ _ hz, sub_self]
    intro z
    exact congrFun ((Continuous.ae_eq_iff_eq (μ := volume) hcont continuous_const).1 hae) z
  obtain ⟨r, -, hr⟩ := eq_zero_of_complex_finset_lem_8 S
    (fun r z => complexDef_56 i τ P z - r * complexDef_56 i τ Q z)
    (fun r => hPa.sub (analyticOnNhd_const.mul hQa)) hG
  refine ⟨r, ?_⟩
  filter_upwards [of_mvpoly_lem_292 (P := P) h_step_6393 hτ hρ hQ,
    ne_zero_of_mvpoly_lem_16 h_step_6393 hτ hρ hQ] with z h1 hz
  rw [h1, div_eq_iff hz]
  linear_combination hr z

private theorem ring_hom_alg_hom_eq_lem_19 (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21)
    (hτ : AuxNs1421 τ) (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (hM : 0 < M) :
    ∃ ψ : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) →+* ℂ,
      (∀ x : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ), ∀ᵐ z,
        mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((x : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = ψ x) ∧
      ∀ a : L, ψ (algebraMap L _ a) = i a := by
  have hrep : ∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ P Q : MvPolynomial (aux_sym_10374 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => mvpoly_ne_zero_lem_12 hM x.2
  have hconst : ∀ x : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ), ∃ r : ℂ, ∀ᵐ z,
      mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ (((x : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z =
        r := by
    intro x
    have h1 : IsAlgebraic L (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ) := mem_algebraicClosure_iff.1 x.2
    have h2 : IsAlgebraic L ((x : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) :=
      IntermediateField.isAlgebraic_iff.1 h1
    exact complex_eq_of_mvpoly_lem_3 hAn h_step_6393 hτ hρ (hrep x) h2
  choose h_step_40457 h_step_9358 using hconst
  have aux_sym_8036 : (ae (volume : Measure (Fin g → ℂ))).NeBot :=
    ae_neBot.2 (NeZero.ne _)
  have eqc : ∀ r s : ℂ, (∀ᵐ _z : Fin g → ℂ, r = s) → r = s := fun r s h => h.exists.choose_spec
  refine ⟨{ toFun := h_step_40457, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    h_step_9358, ?_⟩
  · apply eqc
    filter_upwards [h_step_9358 1, alg_hom_eq_lem_106 h_step_6393 hτ hρ (1 : L)] with z h1 h2
    rw [← h1, show (((1 : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :
      intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = algebraMap L F 1 by simp, h2, map_one]
  · intro x y
    show h_step_40457 (x * y) = h_step_40457 x * h_step_40457 y
    apply eqc
    filter_upwards [h_step_9358 (x * y), h_step_9358 x, h_step_9358 y, of_mvpoly_lem_411 h_step_6393 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · show h_step_40457 0 = 0
    apply eqc
    filter_upwards [h_step_9358 0, alg_hom_eq_lem_106 h_step_6393 hτ hρ (0 : L)] with z h1 h2
    rw [← h1, show (((0 : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :
      intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = algebraMap L F 0 by simp, h2, map_zero]
  · intro x y
    show h_step_40457 (x + y) = h_step_40457 x + h_step_40457 y
    apply eqc
    filter_upwards [h_step_9358 (x + y), h_step_9358 x, h_step_9358 y, of_mvpoly_lem_127 h_step_6393 hτ hρ (hrep x) (hrep y)]
      with z h1 h2 h3 h4
    rw [← h1, ← h2, ← h3, ← h4]
    rfl
  · intro a
    show h_step_40457 (algebraMap L _ a) = i a
    apply eqc
    filter_upwards [h_step_9358 (algebraMap L _ a), alg_hom_eq_lem_106 h_step_6393 hτ hρ a] with z h1 h2
    rw [← h1, ← h2]
    rfl

private theorem alg_hom_complex_eq_zero_of_ideal_lem_2 {C A : Type} [Field C] [CommRing A] [Algebra C A]
    [Algebra.FiniteType C A] (m : Ideal A) [m.IsMaximal] (ψ : C →+* ℂ) :
    ∃ φ : A →+* ℂ, (∀ x, φ (algebraMap C A x) = ψ x) ∧ ∀ k ∈ m, φ k = 0 := by
  let _ : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Algebra.FiniteType C (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ C m)
      (Ideal.Quotient.mkₐ_surjective C m)
  have : Module.Finite C (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing _ _
  let _ : Algebra C ℂ := ψ.toAlgebra
  let lift : (A ⧸ m) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨lift.toRingHom.comp (Ideal.Quotient.mk m), fun x => ?_, fun k hk => ?_⟩
  · show lift (Ideal.Quotient.mk m (algebraMap C A x)) = ψ x
    rw [← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact lift.commutes x
  · show lift (Ideal.Quotient.mk m k) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hk, map_zero]

private theorem ring_hom_alg_hom_eq_zero_of_ideal_lem (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21)
    (hτ : AuxNs1421 τ) (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (hM : 0 < M) (b : aux_sym_10374 g M)
    (m : Ideal (aux_sym_9361 hM ρ b)) [m.IsMaximal] :
    ∃ φ : aux_sym_9361 hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (aux_sym_9361 hM ρ b) a) = i a) ∧
      (∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
        ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
          (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k) ∧
      ∀ k ∈ m, φ k = 0 := by
  classical
  obtain ⟨ψ, hψ, h_step_12703⟩ := ring_hom_alg_hom_eq_lem_19 hAn h_step_6393 hτ hρ hM
  have hCA : ∀ x : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ),
      (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ) ∈ aux_sym_9361 hM ρ b := fun x =>
    Algebra.subset_adjoin (Set.mem_union_left _ (mem_algebraicClosure_iff.1 x.2))
  let ι : algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) →+* aux_sym_9361 hM ρ b :=
    { toFun := fun x => ⟨x, hCA x⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra (algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (aux_sym_9361 hM ρ b) :=
    ι.toAlgebra
  have : Algebra.FiniteType (algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))
      (aux_sym_9361 hM ρ b) := by
    refine ⟨⟨Finset.univ.image fun c =>
      (⟨_, Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ : aux_sym_9361 hM ρ b), ?_⟩⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨c, rfl⟩
      · change algebraMap (algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) _
          ⟨x, mem_algebraicClosure_iff.2 hx⟩ ∈ _
        exact Subalgebra.algebraMap_mem _ _
      · exact Algebra.subset_adjoin
          (Finset.mem_coe.2 (Finset.mem_image.2 ⟨c, Finset.mem_univ _, rfl⟩))
    | algebraMap a =>
      change algebraMap (algebraicClosure L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) _
        ⟨_, mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap a)⟩ ∈ _
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      change (⟨x, hx⟩ + ⟨y, hy⟩ : aux_sym_9361 hM ρ b) ∈ _
      exact add_mem ihx ihy
    | mul x y hx hy ihx ihy =>
      change (⟨x, hx⟩ * ⟨y, hy⟩ : aux_sym_9361 hM ρ b) ∈ _
      exact mul_mem ihx ihy
  obtain ⟨φ, h_step_1607, h_step_32964⟩ := alg_hom_complex_eq_zero_of_ideal_lem_2 m ψ
  refine ⟨φ, fun a => (h_step_1607 _).trans (h_step_12703 a), fun k hk => ?_, h_step_32964⟩
  filter_upwards [hψ ⟨(k : intermediateFieldMvpolyAlgHomDef_5 hM ρ), mem_algebraicClosure_iff.2 hk⟩] with z hz
  rw [hz]
  exact (h_step_1607 _).symm

private theorem complex_continuous_ne_zero_of_ring_hom_lem (hAn : matrixComplexDef_198) (h_step_6393 : mvpolyMatrixRingHomDef_21)
    (hτ : AuxNs1421 τ) (hρ : mvpolyMatrixRingHomDef_8 L i τ M F ρ) (hM : 0 < M) {b : aux_sym_10374 g M}
    (φ : aux_sym_9361 hM ρ b →+* ℂ)
    (h_step_7803 : ∀ k : aux_sym_9361 hM ρ b, IsAlgebraic L (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) →
      ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = φ k)
    {z₀ : Fin g → ℂ} (hz₀ : aux_sym_3667 M τ z₀ b ≠ 0)
    (h_step_47166 : ∀ c, φ ⟨auxDef_13540 hM ρ c / auxDef_13540 hM ρ b,
      Algebra.subset_adjoin (Set.mem_union_right _ ⟨c, rfl⟩)⟩ =
        aux_sym_3667 M τ z₀ c / aux_sym_3667 M τ z₀ b)
    (k : aux_sym_9361 hM ρ b) :
    ∃ G : (Fin g → ℂ) → ℂ, ContinuousOn G {z | aux_sym_3667 M τ z b ≠ 0} ∧ G z₀ = φ k ∧
      ∀ᵐ z, mvpolyMatrixRingHomDef_22 i τ (Equiv.refl _) (fun _ => 1) ρ
        (((k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) : F) z = G z := by
  have hrep : ∀ x : intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ P Q : MvPolynomial (aux_sym_10374 g M) L,
      ρ Q ≠ 0 ∧ (x : F) = ρ P / ρ Q := fun x => mvpoly_ne_zero_lem_12 hM x.2
  have hθ : ∀ c, Continuous fun z => aux_sym_3667 M τ z c := fun c =>
    continuousOn_univ.1 (hAn g M τ hτ c).continuousOn
  have hb : auxDef_13540 hM ρ b ≠ 0 := by
    intro h0
    have e : (⟨auxDef_13540 hM ρ b / auxDef_13540 hM ρ b,
        Algebra.subset_adjoin (Set.mem_union_right _ ⟨b, rfl⟩)⟩ : aux_sym_9361 hM ρ b) = 0 :=
      Subtype.ext (by simp [h0])
    have := h_step_47166 b
    rw [e, map_zero, div_self hz₀] at this
    exact zero_ne_one this
  have hbF : ρ (X b) / ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) ≠ 0 := by
    intro h0
    apply hb
    exact Subtype.ext h0
  obtain ⟨h_step_42629, h_step_54353⟩ := div_ne_zero_iff.1 hbF
  obtain ⟨x, hx⟩ := k
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, rfl⟩
    · exact ⟨fun _ => φ ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩,
        continuousOn_const, rfl, h_step_7803 ⟨x, Algebra.subset_adjoin (Set.mem_union_left _ hx)⟩ hx⟩
    · refine ⟨fun z => aux_sym_3667 M τ z c / aux_sym_3667 M τ z b,
        (hθ c).continuousOn.div (hθ b).continuousOn fun z hz => hz, (h_step_47166 c).symm, ?_⟩
      have e : (((auxDef_13540 hM ρ c / auxDef_13540 hM ρ b : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) :
          F) = ρ (X c) / ρ (X b) := by
        rw [IntermediateField.coe_div]
        exact div_div_div_cancel_right₀ h_step_54353 _ _
      filter_upwards [of_mvpoly_lem_292 (P := X c) h_step_6393 hτ hρ h_step_42629] with z hz
      rw [e, hz]
      simp [complexDef_56]
  | algebraMap a =>
    exact ⟨fun _ => φ ⟨_, Subalgebra.algebraMap_mem _ a⟩, continuousOn_const, rfl,
      h_step_7803 _ (isAlgebraic_algebraMap a)⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z + G₂ z, hc₁.add hc₂, ?_, ?_⟩
    · show G₁ z₀ + G₂ z₀ = φ (⟨x, hx⟩ + ⟨y, hy⟩)
      rw [map_add, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, of_mvpoly_lem_127 h_step_6393 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl
  | mul x y hx hy ihx ihy =>
    obtain ⟨G₁, hc₁, hz₁, ha₁⟩ := ihx
    obtain ⟨G₂, hc₂, hz₂, ha₂⟩ := ihy
    refine ⟨fun z => G₁ z * G₂ z, hc₁.mul hc₂, ?_, ?_⟩
    · show G₁ z₀ * G₂ z₀ = φ (⟨x, hx⟩ * ⟨y, hy⟩)
      rw [map_mul, hz₁, hz₂]
    · filter_upwards [ha₁, ha₂, of_mvpoly_lem_411 h_step_6393 hτ hρ (hrep x) (hrep y)]
        with z h₁ h₂ h₃
      rw [← h₁, ← h₂, ← h₃]
      rfl

private theorem matrix_det_ne_zero_lem_40 (hAn : matrixComplexDef_198) (hτ : AuxNs1421 τ)
    (b : aux_sym_10374 g M) (I : Fin g → aux_sym_10374 g M) :
    ContinuousOn (fun z => (Matrix.of fun j k : Fin g =>
      fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
        (Pi.single k 1)).det) {z | aux_sym_3667 M τ z b ≠ 0} := by
  have h_step_28292 : ∀ j, AnalyticOnNhd ℂ
      (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b)
      {z | aux_sym_3667 M τ z b ≠ 0} := fun j =>
    ((hAn g M τ hτ (I j)).mono (Set.subset_univ _)).div
      ((hAn g M τ hτ b).mono (Set.subset_univ _)) fun z hz => hz
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
  exact continuousOn_iff_continuous_domRestrict.1
    (((h_step_28292 j).fderiv.continuousOn).clm_apply continuousOn_const)

theorem aux_lem_615 : auxDef_5299 := by
  intro hAn h_step_6393 h_step_877 h_step_12801 h_step_42791 g
  obtain ⟨M₁, hM₁, h_step_8427⟩ := h_step_877 g
  obtain ⟨M₂, hM₂, h_step_54086⟩ := h_step_12801 g
  obtain ⟨M₃, h_step_10582, h_step_18735⟩ := h_step_42791 g
  refine ⟨M₁ * M₂ * M₃, by positivity, ?_⟩
  intro M hM aux_sym_2075 τ hτ L _ _ i y hy F _ _ ρ hρ m hm b
  have d₁ : M₁ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_right M₁ M₂) M₃).trans aux_sym_2075
  have d₂ : M₂ ∣ M := (dvd_mul_of_dvd_left (dvd_mul_left M₂ M₁) M₃).trans aux_sym_2075
  have d₃ : M₃ ∣ M := (dvd_mul_left M₃ _).trans aux_sym_2075
  obtain ⟨c, hc0, h_step_29992⟩ := h_step_18735 M hM d₃ τ hτ L i y hy F ρ hρ m hm
  choose aux_sym_4195 h_step_46070 h_step_34225 h_step_35811 using h_step_29992 b
  let aux_sym_10930 : (Fin g → aux_sym_10374 g M) → aux_sym_9361 hM ρ b := fun I => ⟨aux_sym_4195 I, h_step_46070 I⟩
  have hunit : Ideal.span (Set.range aux_sym_10930) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨m', hm', hle⟩ := Ideal.exists_le_maximal _ aux_sym_8036
    obtain ⟨φ, h_step_18507, h_step_7803, h_step_32964⟩ := ring_hom_alg_hom_eq_zero_of_ideal_lem hAn h_step_6393 hτ hρ hM b m'
    obtain ⟨z₀, hz₀, h_step_47166⟩ := h_step_54086 M hM d₂ τ hτ L i y hy F ρ hρ b φ h_step_18507 h_step_7803
    obtain ⟨I, aux_sym_6395⟩ := h_step_8427 M hM d₁ τ hτ b z₀ hz₀
    obtain ⟨G, h_step_32086, h_step_7652, h_step_4130⟩ :=
      complex_continuous_ne_zero_of_ring_hom_lem hAn h_step_6393 hτ hρ hM φ h_step_7803 hz₀ h_step_47166 (aux_sym_10930 I)
    have hU : IsOpen {z | aux_sym_3667 M τ z b ≠ 0} :=
      isOpen_ne_fun (continuousOn_univ.1 (hAn g M τ hτ b).continuousOn) continuous_const
    have hae : (fun z => c * G z) =ᵐ[volume.restrict {z | aux_sym_3667 M τ z b ≠ 0}]
        fun z => (Matrix.of fun j k : Fin g =>
          fderiv ℂ (fun z => aux_sym_3667 M τ z (I j) / aux_sym_3667 M τ z b) z
            (Pi.single k 1)).det := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_step_4130, h_step_35811 I] with z h₁ h₂
      rw [← h₁]
      exact h₂
    have aux_sym_4071 : ContinuousOn (fun z => c * G z) {z | aux_sym_3667 M τ z b ≠ 0} :=
      continuousOn_const.mul h_step_32086
    have heq : c * G z₀ = _ := Measure.eqOn_open_of_ae_eq hae hU aux_sym_4071
      (matrix_det_ne_zero_lem_40 hAn hτ b I) hz₀
    have aux_sym_6647 : φ (aux_sym_10930 I) = 0 := h_step_32964 _ (hle (Ideal.subset_span ⟨I, rfl⟩))
    rw [h_step_7652, aux_sym_6647, mul_zero] at heq
    exact aux_sym_6395 heq.symm
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_range_iff_exists_fun] at hunit
  obtain ⟨a, ha⟩ := hunit
  let e := Fintype.equivFin (Fin g → aux_sym_10374 g M)
  refine ⟨Fintype.card (Fin g → aux_sym_10374 g M), fun k => (a (e.symm k) : _),
    fun k => aux_sym_4195 (e.symm k), fun k => e.symm k, fun k => ⟨(a (e.symm k)).2, h_step_46070 _, h_step_34225 _⟩, ?_⟩
  have h1 := congrArg (fun x : aux_sym_9361 hM ρ b => (x : intermediateFieldMvpolyAlgHomDef_5 hM ρ)) ha
  simp only [AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul, OneMemClass.coe_one] at h1
  rw [← h1]
  exact Equiv.sum_comp e.symm (fun I => (a I : intermediateFieldMvpolyAlgHomDef_5 hM ρ) * aux_sym_4195 I)

end aux_sym_5167.aux_sym_6953
