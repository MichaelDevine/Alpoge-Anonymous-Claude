module
public import Proofs.Measure.MeasureIntegralIntermediateField
import Proofs.Measure.MeasurableMeasureIntegralLe7

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.MeasurableMeasureNs42

open MeasureTheory MvPolynomial MeasurableMeasureNs59

section Realize

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
  {ε : aux_sym_10374 g M → ℂ}

private theorem mvpoly_complex_eq_lem_8 (P : MvPolynomial (aux_sym_10374 g M) L)
    (z : Fin g → ℂ) :
    MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
      (fun c z => ε c * aux_sym_3667 M τ z (σ c)) P z = mvpolyMatrixRingHomDef_3 s τ σ ε P z := by
  have h2 := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) (fun c z => ε c * aux_sym_3667 M τ z (σ c)) P
  have h3 : (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z).comp
      ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s) = s := RingHom.ext fun _ => rfl
  rw [h3] at h2
  exact h2

private theorem of_mvpoly_complex_lem_74 (P Q : MvPolynomial (aux_sym_10374 g M) L)
    (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε (P * Q) z =
      mvpolyMatrixRingHomDef_3 s τ σ ε P z * mvpolyMatrixRingHomDef_3 s τ σ ε Q z := by
  simp [mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_mul]

private theorem of_mvpoly_complex_lem_69 (P Q : MvPolynomial (aux_sym_10374 g M) L)
    (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε (P + Q) z =
      mvpolyMatrixRingHomDef_3 s τ σ ε P z + mvpolyMatrixRingHomDef_3 s τ σ ε Q z := by
  simp [mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_add]

private theorem eq_zero_of_mvpoly_ring_hom_lem_3
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P = 0) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z = 0 := by
  have hP : P ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε := by
    rw [← aux_sym_5181]
    exact h
  have h1 := congrFun (RingHom.mem_ker.1 hP) z
  rw [← mvpoly_complex_eq_lem_8]
  exact h1

private theorem complex_deriv_of_mvpoly_lem_11 (hτ : AuxNs1421 τ)
    (P : MvPolynomial (aux_sym_10374 g M) L) :
    Differentiable ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvpolyMatrixRingHomDef_3]
    rw [this]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (p + q) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z + mvpolyMatrixRingHomDef_3 s τ σ ε q z :=
      funext fun z => of_mvpoly_complex_lem_69 p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z * (ε c * aux_sym_3667 M τ z (σ c)) := by
      funext z
      rw [of_mvpoly_complex_lem_74]
      simp [mvpolyMatrixRingHomDef_3]
    rw [this]
    exact hp.mul ((differentiable_const _).mul (complex_deriv_lem_25 hτ.2 (σ c)))

private theorem eq_of_mvpoly_ring_hom_lem_51
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P Q : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z = mvpolyMatrixRingHomDef_3 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := eq_zero_of_mvpoly_ring_hom_lem_3 aux_sym_5181 h0 z
  simp only [mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

private theorem ne_zero_of_mvpoly_ring_hom_lem_4 (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ σ ε P z ≠ 0 := by
  refine ne_zero_of_complex_deriv_lem_6 (complex_deriv_of_mvpoly_lem_11 hτ P) ?_
  by_contra aux_sym_3246
  push Not at aux_sym_3246
  apply h
  have hP : P ∈ mvpolyMatrixIdealDef_7 L s τ M σ ε := by
    rw [mvpolyMatrixIdealDef_7, RingHom.mem_ker]
    funext z
    rw [mvpoly_complex_eq_lem_8]
    exact aux_sym_3246 z
  rw [← aux_sym_5181] at hP
  exact hP

private theorem mvpoly_ne_zero_lem_32 (hM : 0 < M) (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ P Q : MvPolynomial (aux_sym_10374 g M) L, ρ Q ≠ 0 ∧ (k : F) = ρ P / ρ Q := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · exact ⟨MvPolynomial.X c, _, h0, rfl⟩
  | algebraMap x => exact ⟨MvPolynomial.C x, 1, by simp, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * Q' + P' * Q, Q * Q', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring⟩
  | inv x _ hx =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, hQ, rfl⟩ := hx
    obtain ⟨P', Q', hQ', rfl⟩ := hy
    exact ⟨P * P', Q * Q', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm]⟩

private theorem mvpoly_ne_zero_lem_5 (hM : 0 < M) (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := by
  obtain ⟨P, Q, hQ, hk⟩ := mvpoly_ne_zero_lem_32 hM k
  exact ⟨(P, Q), hQ, hk⟩

private theorem complex_deriv_of_mvpoly_lem_5 (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) {k : F}
    {P Q : MvPolynomial (aux_sym_10374 g M) L} (hQ : ρ Q ≠ 0) (hk : k = ρ P / ρ Q) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ σ ε ρ k z =
        mvpolyMatrixRingHomDef_3 s τ σ ε P z / mvpolyMatrixRingHomDef_3 s τ σ ε Q z ∧
      DifferentiableAt ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ k) z := by
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  obtain ⟨h_step_2534, h_step_17208, aux_sym_6142, h_step_55675⟩ : ∃ h_step_2534 : MvPolynomial (aux_sym_10374 g M) L ×
      MvPolynomial (aux_sym_10374 g M) L, ρ h_step_2534.2 ≠ 0 ∧ k = ρ h_step_2534.1 / ρ h_step_2534.2 ∧
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ k = fun z =>
        mvpolyMatrixRingHomDef_3 s τ σ ε h_step_2534.1 z / mvpolyMatrixRingHomDef_3 s τ σ ε h_step_2534.2 z :=
    ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, by
      funext z
      rw [mvpolyMatrixRingHomDef_22, dite_eq_left_of_eq_true (eq_true hex)]⟩
  have h_step_9400 : ρ (h_step_2534.1 * Q) = ρ (P * h_step_2534.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff h_step_17208 hQ).1 (aux_sym_6142.symm.trans hk)
  have hP0 := complex_deriv_of_mvpoly_lem_11 (s := s) (σ := σ) (ε := ε) hτ h_step_2534.1
  have h_step_4788 := complex_deriv_of_mvpoly_lem_11 (s := s) (σ := σ) (ε := ε) hτ h_step_2534.2
  filter_upwards [ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 h_step_17208,
    ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hQ] with z h_step_18726 hz
  rw [h_step_55675]
  refine ⟨?_, ?_⟩
  · have h1 := eq_of_mvpoly_ring_hom_lem_51 aux_sym_5181 h_step_9400 z
    rw [of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74] at h1
    rw [div_eq_div_iff h_step_18726 hz]
    exact h1
  · simp only [div_eq_mul_inv]
    exact (hP0 z).fun_mul ((h_step_4788 z).fun_inv h_step_18726)

private theorem of_subalgebra_lem_12 [NumberField L] {K : Type} [Field K] [Algebra L K]
    (R : Subalgebra L K) (hR : R.FG) : Countable R := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  obtain ⟨t, rfl⟩ := hR
  rw [Algebra.adjoin_eq_range]
  exact (MvPolynomial.aeval _).rangeRestrict_surjective.countable

private theorem alg_hom_complex_ne_zero_of_number_field_lem [NumberField L] (hM : 0 < M) (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (R : Subalgebra L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (hR : R.FG) :
    ∀ᵐ z, (∀ a b : R, mvpolyMatrixRingHomDef_22 s τ σ ε ρ (((a * b : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z *
          mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z) ∧
      (∀ a b : R, mvpolyMatrixRingHomDef_22 s τ σ ε ρ (((a + b : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z +
          mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z) ∧
      (∀ a : L, mvpolyMatrixRingHomDef_22 s τ σ ε ρ
        (((algebraMap L R a : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = s a) ∧
      (∀ a : R, a ≠ 0 → mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z ≠ 0) ∧
      (∀ a : R, DifferentiableAt ℂ
        (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z) := by
  have : Countable L := Countable.of_equiv _ (Module.finBasis ℚ L).equivFun.toEquiv.symm
  have : Countable R := of_subalgebra_lem_12 R hR
  choose PQ h_step_28650 hPQ using fun a : R => mvpoly_ne_zero_lem_5 hM (a : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
  have h1 : ∀ᵐ z, ∀ a : R, (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_3 s τ σ ε (PQ a).1 z / mvpolyMatrixRingHomDef_3 s τ σ ε (PQ a).2 z ∧
      DifferentiableAt ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z) ∧
      mvpolyMatrixRingHomDef_3 s τ σ ε (PQ a).2 z ≠ 0 ∧
      (ρ (PQ a).1 ≠ 0 → mvpolyMatrixRingHomDef_3 s τ σ ε (PQ a).1 z ≠ 0) := by
    refine ae_all_iff.2 fun a => ?_
    by_cases hP : ρ (PQ a).1 = 0
    · filter_upwards [complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 (h_step_28650 a) (hPQ a),
        ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 (h_step_28650 a)] with z hz hz'
      exact ⟨hz, hz', fun h => absurd hP h⟩
    · filter_upwards [complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 (h_step_28650 a) (hPQ a),
        ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 (h_step_28650 a),
        ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hP] with z hz hz' h_step_27525
      exact ⟨hz, hz', fun _ => h_step_27525⟩
  have h2 : ∀ᵐ z, ∀ a b : R,
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ (((a * b : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_3 s τ σ ε ((PQ a).1 * (PQ b).1) z /
          mvpolyMatrixRingHomDef_3 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 (P := (PQ a).1 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_step_28650 a) (h_step_28650 b)
    · rw [map_mul, map_mul, ← div_mul_div_comm, ← hPQ a, ← hPQ b]
      rfl
  have h3 : ∀ᵐ z, ∀ a b : R,
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ (((a + b : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
        mvpolyMatrixRingHomDef_3 s τ σ ε ((PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) z /
          mvpolyMatrixRingHomDef_3 s τ σ ε ((PQ a).2 * (PQ b).2) z := by
    refine ae_all_iff.2 fun a => ae_all_iff.2 fun b => ?_
    refine (complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181
      (P := (PQ a).1 * (PQ b).2 + (PQ a).2 * (PQ b).1) ?_ ?_).mono fun z hz => hz.1
    · rw [map_mul]
      exact mul_ne_zero (h_step_28650 a) (h_step_28650 b)
    · rw [map_add, map_mul, map_mul, map_mul, ← div_add_div _ _ (h_step_28650 a) (h_step_28650 b), ← hPQ a,
        ← hPQ b]
      rfl
  have h4 : ∀ᵐ z, ∀ a : L, mvpolyMatrixRingHomDef_22 s τ σ ε ρ
      (((algebraMap L R a : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z = s a := by
    refine ae_all_iff.2 fun a => ?_
    have hC : ρ (MvPolynomial.C a) = algebraMap L F a := ρ.commutes a
    refine (complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181
      (k := (((algebraMap L R a : R) : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) (P := MvPolynomial.C a)
      (Q := 1) (by simp) ?_).mono
      fun z hz => ?_
    · rw [hC, map_one, div_one]
      rfl
    · rw [hz.1]
      simp [mvpolyMatrixRingHomDef_3]
  filter_upwards [h1, h2, h3, h4] with z h1 h2 h3 h4
  refine ⟨fun a b => ?_, fun a b => ?_, h4, fun a ha => ?_, fun a => (h1 a).1.2⟩
  · rw [h2 a b, (h1 a).1.1, (h1 b).1.1, of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74,
      div_mul_div_comm]
  · rw [h3 a b, (h1 a).1.1, (h1 b).1.1, of_mvpoly_complex_lem_69, of_mvpoly_complex_lem_74,
      of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74, div_add_div _ _ (h1 a).2.1 (h1 b).2.1]
  · rw [(h1 a).1.1]
    refine div_ne_zero ((h1 a).2.2 fun h0 => ha ?_) (h1 a).2.1
    have h5 : ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = 0 := by rw [hPQ a, h0, zero_div]
    apply Subtype.ext
    apply Subtype.ext
    exact h5

private theorem of_ring_hom_lem_227 (hM : 0 < M) (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) (a b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a / b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z =
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ (a : F) z / mvpolyMatrixRingHomDef_22 s τ σ ε ρ (b : F) z := by
  obtain ⟨⟨aux_sym_6463, h_step_30217⟩, hQa, ha⟩ := mvpoly_ne_zero_lem_5 hM a
  obtain ⟨⟨aux_sym_5800, aux_sym_4014⟩, hQb, hb⟩ := mvpoly_ne_zero_lem_5 hM b
  dsimp only at hQa ha hQb hb
  by_cases hPb : ρ aux_sym_5800 = 0
  · have aux_sym_989 : (b : F) = 0 := by rw [hb, hPb, zero_div]
    have hab : ((a / b : intermediateFieldMvpolyAlgHomDef_5      hM ρ) : F) = ρ 0 / ρ 1 := by
      rw [IntermediateField.coe_div,  aux_sym_989, div_zero, map_zero, zero_div]
    filter_upwards [complex_deriv_of_mvpoly_lem_5           hτ aux_sym_5181 (by simp) hab,
      complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 hQb          hb] with z hz hzb
    rw [hz.1, hzb.1, eq_zero_of_mvpoly_ring_hom_lem_3          aux_sym_5181 hPb z]
    simp [mvpolyMatrixRingHomDef_3]
  · have hab : ((a / b : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ (aux_sym_6463 * aux_sym_4014) / ρ (h_step_30217 * aux_sym_5800) := by
      rw [IntermediateField.coe_div, ha, hb, map_mul, map_mul, div_div_div_eq]
    filter_upwards [complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 (by rw [map_mul]; exact mul_ne_zero hQa hPb) hab,
      complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 hQa ha, complex_deriv_of_mvpoly_lem_5 hτ aux_sym_5181 hQb hb]
      with z hz hza hzb
    rw [hz.1, hza.1, hzb.1, of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74, div_div_div_eq]

end Realize

theorem integral_norm_le_of_number_field_lem {g M : ℕ} (hM : 0 < M) {L : Type} [Field L]
    [NumberField L] {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {s : L →+* ℂ}
    {τ : Matrix (Fin g) (Fin g) ℂ} {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
    {ε : aux_sym_10374 g M → ℂ} (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (hsep : measureMvpolyMatrixDef_2 hM ρ s τ σ ε) :
    ∫⁻ z in matrixComplexDef_210 τ M, (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 ≤ m.integralRingHomAlgHomDef s := by
  have := m.isFractionRing
  choose p q _ hpq using fun c' : aux_sym_10374 g M =>
    IsFractionRing.div_surjective (A := m.ring) (auxDef_13540 hM ρ c')
  have aux_sym_2075 : ∀ c', ∀ᵐ z, mvpolyMatrixRingHomDef_22 s τ σ ε ρ (ρ (X c') / ρ (X (aux_sym_5276 hM))) z =
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((p c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z /
        mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((q c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z := by
    intro c'
    filter_upwards [of_ring_hom_lem_227 hM hτ aux_sym_5181 (p c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) (q c')] with z hz
    have e : ρ (X c') / ρ (X (aux_sym_5276 hM)) =
        (((p c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) / (q c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
          intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) := by
      rw [← (show ((auxDef_13540 hM ρ c' : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) =
        ρ (X c') / ρ (X (aux_sym_5276 hM)) from rfl), ← hpq c']
      rfl
    rw [e]
    exact hz
  have aux_sym_3246 := (alg_hom_complex_ne_zero_of_number_field_lem hM hτ aux_sym_5181 m.ring m.fld_143).and (ae_all_iff.2 aux_sym_2075)
  obtain ⟨v, aux_sym_6589, h_step_22719⟩ := aux_sym_3246.exists_mem
  obtain ⟨Z, aux_sym_5944, h_step_32800⟩ := hsep
  have aux_sym_4786 : volume (toMeasurable volume vᶜ ∪ toMeasurable volume Z) = 0 := by
    rw [measure_union_null_iff, measure_toMeasurable, measure_toMeasurable]
    exact ⟨mem_ae_iff.1 aux_sym_6589, aux_sym_5944⟩
  set aux_sym_2105 := matrixComplexDef_210 τ M \ (toMeasurable volume vᶜ ∪ toMeasurable volume Z) with h_step_37854
  have h_step_7778 : MeasurableSet aux_sym_2105 := (measurable_of_matrix_complex_lem hτ M).diff
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _))
  let x : (Fin g → ℂ) → (Fin g → ℂ) := fun z j =>
    mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z
  let h_step_47143 : (Fin g → ℂ) → ℂ := fun z =>
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => x w j) z (Pi.single k 1)).det
  have h_step_37353 : Measurable h_step_47143 := by
    have he : ∀ j k : Fin g, Measurable fun z => fderiv ℂ (fun w => x w j) z (Pi.single k 1) :=
      fun j k => measurable_fderiv_apply_const ℂ _ _
    have aux_sym_6395 : h_step_47143 = fun z => ∑ π : Equiv.Perm (Fin g), (Equiv.Perm.sign π : ℤ) •
        ∏ i, fderiv ℂ (fun w => x w (π i)) z (Pi.single i 1) := by
      funext z
      simp only [h_step_47143, Matrix.det_apply, Matrix.of_apply, Units.smul_def]
    rw [aux_sym_6395]
    refine Finset.measurable_sum _ fun π _ => ?_
    exact (Finset.measurable_prod _ fun i _ => he (π i) i).const_smul _
  set A := aux_sym_2105 ∩ h_step_47143 ⁻¹' {0}ᶜ with hA
  have h_step_5902 : MeasurableSet A := h_step_7778.inter (h_step_37353 (measurableSet_singleton 0).compl)
  have h_step_36214 : ∀ z ∈ aux_sym_2105, z ∈ v := fun z hz => by
    by_contra h
    exact hz.2 (Or.inl (subset_toMeasurable _ _ h))
  have h_step_13420 : ∀ z ∈ A, z ∈ v := fun z hz => h_step_36214 z hz.1
  have h_step_32240 : ∀ z ∈ A, z ∈ matrixComplexDef_210 τ M \ Z := fun z hz =>
    ⟨hz.1.1, fun h => hz.1.2 (Or.inr (subset_toMeasurable _ _ h))⟩
  let φ : ∀ z, z ∈ A → (m.ring →+* ℂ) := fun z hz =>
    { toFun := fun a => mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((a : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z
      map_one' := by simpa using (h_step_22719 z (h_step_13420 z hz)).1.2.2.1 1
      map_mul' := (h_step_22719 z (h_step_13420 z hz)).1.1
      map_zero' := by simpa using (h_step_22719 z (h_step_13420 z hz)).1.2.2.1 0
      map_add' := (h_step_22719 z (h_step_13420 z hz)).1.2.1 }
  let emb : ∀ X : Fin g → ℂ, {z // z ∈ A ∧ x z = X} →
      {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = X j} :=
    fun X z => ⟨φ z.1 z.2.1, RingHom.ext fun a => (h_step_22719 _ (h_step_13420 _ z.2.1)).1.2.2.1 a,
      fun j => congrFun z.2.2 j⟩
  have hinj : ∀ X, Function.Injective (emb X) := by
    intro X z z' h
    have hφ : φ z.1 z.2.1 = φ z'.1 z'.2.1 := congrArg Subtype.val h
    by_contra aux_sym_8036
    obtain ⟨c', hc'⟩ := h_step_32800 z.1 (h_step_32240 _ z.2.1) z'.1 (h_step_32240 _ z'.2.1)
      (fun e => aux_sym_8036 (Subtype.ext e))
    apply hc'
    rw [(h_step_22719 _ (h_step_13420 _ z.2.1)).2 c', (h_step_22719 _ (h_step_13420 _ z'.2.1)).2 c']
    exact congrArg₂ (· / ·) (RingHom.congr_fun hφ (p c')) (RingHom.congr_fun hφ (q c'))
  have hdx : ∀ z ∈ A, ∀ j, DifferentiableAt ℂ (fun w => x w j) z := fun z hz j =>
    (h_step_22719 _ (h_step_13420 _ hz)).1.2.2.2.2 (m.coord j)
  have hfd : ∀ z ∈ A, HasFDerivWithinAt x ((fderiv ℂ x z).restrictScalars ℝ) A z :=
    fun z hz => ((differentiableAt_pi.2 (hdx z hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have h_step_8530 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det = Complex.normSq (h_step_47143 z) := by
    intro z hz
    have h_step_52345 : fderiv ℂ x z = ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => x w j) z :=
      fderiv_pi (hdx z hz)
    rw [matrix_det_lem_44, h_step_52345]
    rfl
  have aux_sym_4336 : ∀ z, mvpolyMatrixDetDef_8 hM m s τ σ ε z =
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z * h_step_47143 z :=
    fun z => rfl
  have h_step_55943 : ∀ z ∈ A, ((fderiv ℂ x z).restrictScalars ℝ).det ≠ 0 := by
    intro z hz h0
    rw [h_step_8530 z hz, Complex.normSq_eq_zero] at h0
    exact hz.2 h0
  have key : ∀ f d : ℂ, ENNReal.ofReal |Complex.normSq d| * (‖f‖₊ : ENNReal) ^ 2 =
      (‖f * d‖₊ : ENNReal) ^ 2 := by
    intro f d
    rw [abs_of_nonneg (Complex.normSq_nonneg d), Complex.normSq_eq_norm_sq, nnnorm_mul,
      ENNReal.coe_mul, mul_pow, mul_comm, ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
    rfl
  calc ∫⁻ z in matrixComplexDef_210 τ M, (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2
      = ∫⁻ z in aux_sym_2105, (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
        (setLIntegral_congr (sdiff_null_ae_eq_self aux_sym_4786)).symm
    _ = ∫⁻ z in aux_sym_2105, A.indicator (fun z => (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z := by
        refine setLIntegral_congr_fun h_step_7778 fun z hz => ?_
        by_cases h_step_19002 : z ∈ A
        · rw [Set.indicator_of_mem h_step_19002]
        · rw [Set.indicator_of_notMem h_step_19002]
          have h0 : h_step_47143 z = 0 := by
            by_contra h
            exact h_step_19002 ⟨hz, h⟩
          rw [aux_sym_4336, h0, mul_zero]
          simp
    _ ≤ ∫⁻ z, A.indicator (fun z => (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2) z :=
        setLIntegral_le_lintegral _ _
    _ = ∫⁻ z in A, (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 := lintegral_indicator h_step_5902 _
    _ = ∫⁻ z in A, ENNReal.ofReal |((fderiv ℂ x z).restrictScalars ℝ).det| *
        (‖mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z‖₊ : ENNReal) ^ 2 := by
        refine setLIntegral_congr_fun h_step_5902 fun z hz => ?_
        rw [h_step_8530 z hz, key, ← aux_sym_4336]
    _ ≤ ∫⁻ X, ∑' z : {z // z ∈ A ∧ x z = X},
        (‖mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z‖₊ : ENNReal) ^ 2 :=
      integral_det_le_of_measurable_lem_2 volume h_step_5902 hfd h_step_55943 _
    _ ≤ m.integralRingHomAlgHomDef s := by
      unfold AuxNs1953.integralRingHomAlgHomDef
      exact lintegral_mono fun X =>
        ENNReal.tsum_comp_le_tsum_of_injective (hinj X) fun φ => (‖φ.1 m.coeff‖₊ : ENNReal) ^ 2

end aux_sym_5167.aux_sym_6953.MeasurableMeasureNs42
