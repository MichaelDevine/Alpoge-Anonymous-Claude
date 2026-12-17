module
public import Proofs.Measure.MeasureIntegralIntermediateField
import Proofs.Measure.MeasurableMeasureIntegralLe7
import Proofs.Matrix.MatrixComplexDerivLe4
import Proofs.Measure.MeasureIntegralMatrix8
import Proofs.Measure.MeasurableMeasureIntegralEq5

public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory MvPolynomial MeasurableMeasureNs59 Filter Topology MatrixComplexNs12
  MeasureIntegralNs27 MeasurableMeasureNs42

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

private theorem complex_deriv_of_mvpoly_lem_14 (hτ : AuxNs1421 τ)
    (P : MvPolynomial (aux_sym_10374 g M) L) (v : Fin g → ℂ) :
    Differentiable ℂ fun z => fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε P) z v := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (MvPolynomial.C a) = fun _ => s a :=
      funext fun z => by simp [mvpolyMatrixRingHomDef_3]
    have h0 : (fun z => fderiv ℂ (fun _ : Fin g → ℂ => s a) z v) = fun _ => 0 :=
      funext fun z => by simp
    rw [this, h0]
    exact differentiable_const _
  | add p q hp hq =>
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (p + q) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z + mvpolyMatrixRingHomDef_3 s τ σ ε q z :=
      funext fun z => of_mvpoly_complex_lem_69 p q z
    have e : (fun z => fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε (p + q)) z v) = fun z =>
        fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε p) z v +
          fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε q) z v := by
      funext z
      rw [this, fderiv_fun_add (complex_deriv_of_mvpoly_lem_11 hτ p z)
        (complex_deriv_of_mvpoly_lem_11 hτ q z)]
      rfl
    rw [e]
    exact hp.add hq
  | mul_X p c hp =>
    have hθ : Differentiable ℂ fun z => aux_sym_3667 M τ z (σ c) :=
      complex_deriv_lem_25 hτ.2 (σ c)
    have hh : Differentiable ℂ fun z => ε c * aux_sym_3667 M τ z (σ c) :=
      (differentiable_const _).mul hθ
    have : mvpolyMatrixRingHomDef_3 s τ σ ε (p * MvPolynomial.X c) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z * (ε c * aux_sym_3667 M τ z (σ c)) := by
      funext z
      rw [of_mvpoly_complex_lem_74]
      simp [mvpolyMatrixRingHomDef_3]
    have e : (fun z => fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε (p * MvPolynomial.X c)) z v) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε p z *
            (ε c * fderiv ℂ (fun w => aux_sym_3667 M τ w (σ c)) z v) +
          ε c * aux_sym_3667 M τ z (σ c) * fderiv ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε p) z v := by
      funext z
      rw [this, fderiv_fun_mul (complex_deriv_of_mvpoly_lem_11 hτ p z) (hh z),
        fderiv_const_mul (hθ z)]
      simp
    rw [e]
    exact ((complex_deriv_of_mvpoly_lem_11 hτ p).mul
      ((differentiable_const _).mul (complex_deriv_of_matrix_lem_31 hτ.2 (σ c) v))).add
      (hh.mul hp)

private theorem ne_zero_of_mvpoly_ring_hom_lem_5
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P ≠ 0) :
    ∃ z, mvpolyMatrixRingHomDef_3 s τ σ ε P z ≠ 0 := by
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

private theorem ne_zero_of_mvpoly_ring_hom_lem_4 (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P ≠ 0) :
    ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ σ ε P z ≠ 0 :=
  ne_zero_of_complex_deriv_lem_6 (complex_deriv_of_mvpoly_lem_11 hτ P)
    (ne_zero_of_mvpoly_ring_hom_lem_5 aux_sym_5181 h)

private theorem eq_of_mvpoly_ring_hom_lem_51
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {P Q : MvPolynomial (aux_sym_10374 g M) L} (h : ρ P = ρ Q) (z : Fin g → ℂ) :
    mvpolyMatrixRingHomDef_3 s τ σ ε P z = mvpolyMatrixRingHomDef_3 s τ σ ε Q z := by
  have h0 : ρ (P - Q) = 0 := by rw [map_sub, h, sub_self]
  have h1 := eq_zero_of_mvpoly_ring_hom_lem_3 aux_sym_5181 h0 z
  simp only [mvpolyMatrixRingHomDef_3, MvPolynomial.eval₂_sub] at h1 ⊢
  exact sub_eq_zero.1 h1

variable (s τ σ ε) in
private def AuxNs6330 (d : ℕ) (P : MvPolynomial (aux_sym_10374 g M) L) : Prop :=
  ∀ z w : Fin g → ℂ, ∀ E : ℂ, (∀ c, aux_sym_3667 M τ w c = E * aux_sym_3667 M τ z c) →
    mvpolyMatrixRingHomDef_3 s τ σ ε P w = E ^ d * mvpolyMatrixRingHomDef_3 s τ σ ε P z

private theorem mvpoly_lem_304 (a : L) : AuxNs6330 s τ σ ε 0 (MvPolynomial.C a) :=
  fun z w E _ => by simp [mvpolyMatrixRingHomDef_3]

private theorem mvpoly_lem_159 : AuxNs6330 s τ σ ε 0 (1 : MvPolynomial _ L) :=
  fun z w E _ => by simp [mvpolyMatrixRingHomDef_3]

private theorem mvpoly_lem_18 (d : ℕ) :
    AuxNs6330 s τ σ ε d (0 : MvPolynomial (aux_sym_10374 g M) L) :=
  fun z w E _ => by simp [mvpolyMatrixRingHomDef_3]

private theorem mvpoly_lem_230 (c : aux_sym_10374 g M) :
    AuxNs6330 s τ σ ε 1 (MvPolynomial.X c : MvPolynomial _ L) :=
  fun z w E hE => by simp only [mvpolyMatrixRingHomDef_3, eval₂_X, hE]; ring

private theorem AuxNs6330.mul {d d' : ℕ} {P P' : MvPolynomial (aux_sym_10374 g M) L}
    (h : AuxNs6330 s τ σ ε d P) (h' : AuxNs6330 s τ σ ε d' P') :
    AuxNs6330 s τ σ ε (d + d') (P * P') := fun z w E hE => by
  rw [of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74, h z w E hE, h' z w E hE]
  ring

private theorem AuxNs6330.add {d : ℕ} {P P' : MvPolynomial (aux_sym_10374 g M) L}
    (h : AuxNs6330 s τ σ ε d P) (h' : AuxNs6330 s τ σ ε d P') :
    AuxNs6330 s τ σ ε d (P + P') := fun z w E hE => by
  rw [of_mvpoly_complex_lem_69, of_mvpoly_complex_lem_69, h z w E hE, h' z w E hE]
  ring

private theorem mvpoly_ne_zero_lem_9 (hM : 0 < M) (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ (A B : MvPolynomial (aux_sym_10374 g M) L) (d : ℕ), ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      AuxNs6330 s τ σ ε d A ∧ AuxNs6330 s τ σ ε d B := by
  obtain ⟨k, hk⟩ := k
  simp only
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨c, rfl⟩ := hx
    by_cases h0 : ρ (MvPolynomial.X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0
    · exact ⟨0, 1, 0, by simp, by simp [h0], mvpoly_lem_18 0, mvpoly_lem_159⟩
    · exact ⟨MvPolynomial.X c, _, 1, h0, rfl, mvpoly_lem_230 c, mvpoly_lem_230 _⟩
  | algebraMap x =>
    exact ⟨MvPolynomial.C x, 1, 0, by simp, by simp, mvpoly_lem_304 x, mvpoly_lem_159⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_8187⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_step_21208⟩ := hy
    refine ⟨P * Q' + P' * Q, Q * Q', d + d', by simp [hQ, hQ'], by
      rw [div_add_div _ _ hQ hQ']; simp only [map_add, map_mul]; ring, ?_, h_step_8187.mul h_step_21208⟩
    refine (hP1.mul h_step_21208).add ?_
    rw [add_comm]
    exact hP2.mul h_step_8187
  | inv x _ hx =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_8187⟩ := hx
    by_cases hP : ρ P = 0
    · exact ⟨0, 1, 0, by simp, by simp [hP], mvpoly_lem_18 0, mvpoly_lem_159⟩
    · exact ⟨Q, P, d, hP, by rw [inv_div], h_step_8187, hP1⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, Q, d, hQ, rfl, hP1, h_step_8187⟩ := hx
    obtain ⟨P', Q', d', hQ', rfl, hP2, h_step_21208⟩ := hy
    exact ⟨P * P', Q * Q', d + d', by simp [hQ, hQ'], by rw [map_mul, map_mul, mul_div_mul_comm],
      hP1.mul hP2, h_step_8187.mul h_step_21208⟩

private theorem mvpoly_ne_zero_lem_3 (hM : 0 < M) (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ) :
    ∃ A B : MvPolynomial (aux_sym_10374 g M) L, ρ B ≠ 0 ∧ (k : F) = ρ A / ρ B ∧
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ (k : F) =
        fun z => mvpolyMatrixRingHomDef_3 s τ σ ε A z / mvpolyMatrixRingHomDef_3 s τ σ ε B z := by
  obtain ⟨P, Q, _, hQ, hk, -, -⟩ := mvpoly_ne_zero_lem_9 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  have hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ (k : F) = ρ PQ.1 / ρ PQ.2 := ⟨(P, Q), hQ, hk⟩
  refine ⟨hex.choose.1, hex.choose.2, hex.choose_spec.1, hex.choose_spec.2, ?_⟩
  funext z
  rw [mvpolyMatrixRingHomDef_22, dite_eq_left_of_eq_true (eq_true hex)]

private theorem nhds_of_ring_hom_lem (hM : 0 < M) (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) (k : intermediateFieldMvpolyAlgHomDef_5 hM ρ)
    (p q : Fin g → ℤ) :
    ∀ᵐ z, (fun w => mvpolyMatrixRingHomDef_22 s τ σ ε ρ (k : F) (w + matrixComplexDef_147 τ M p q)) =ᶠ[𝓝 z]
      mvpolyMatrixRingHomDef_22 s τ σ ε ρ (k : F) := by
  obtain ⟨P, Q, hQ, hk, h_step_55675⟩ :=
    mvpoly_ne_zero_lem_3 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  obtain ⟨A, B, d, hB, hk', hA, hBs⟩ :=
    mvpoly_ne_zero_lem_9 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  set v := matrixComplexDef_147 τ M p q
  have h_step_9400 : ∀ w, mvpolyMatrixRingHomDef_3 s τ σ ε P w * mvpolyMatrixRingHomDef_3 s τ σ ε B w =
      mvpolyMatrixRingHomDef_3 s τ σ ε A w * mvpolyMatrixRingHomDef_3 s τ σ ε Q w := by
    intro w
    have h1 : ρ (P * B) = ρ (A * Q) := by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff hQ hB).1 (hk.symm.trans hk')
    have h2 := eq_of_mvpoly_ring_hom_lem_51 aux_sym_5181 h1 w
    rwa [of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74] at h2
  have h_step_17269 := complex_deriv_of_mvpoly_lem_11 (s := s) (σ := σ) (ε := ε) hτ Q
  have h_step_14542 := complex_deriv_of_mvpoly_lem_11 (s := s) (σ := σ) (ε := ε) hτ B
  have h_step_11233 : Differentiable ℂ (mvpolyMatrixRingHomDef_3 s τ σ ε Q ∘ fun z => z + v) :=
    h_step_17269.comp (differentiable_id.add_const v)
  have h_step_40344 : ∀ᵐ z, mvpolyMatrixRingHomDef_3 s τ σ ε Q (z + v) ≠ 0 := by
    refine ne_zero_of_complex_deriv_lem_6 h_step_11233 ?_
    obtain ⟨z, hz⟩ := ne_zero_of_mvpoly_ring_hom_lem_5 aux_sym_5181 hQ
    exact ⟨z - v, by simpa using hz⟩
  filter_upwards [ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hQ, h_step_40344,
    ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hB] with z aux_sym_10234 hz2 hz3
  have hU : IsOpen ({w | mvpolyMatrixRingHomDef_3 s τ σ ε Q w ≠ 0} ∩
      ({w | mvpolyMatrixRingHomDef_3 s τ σ ε Q (w + v) ≠ 0} ∩ {w | mvpolyMatrixRingHomDef_3 s τ σ ε B w ≠ 0})) :=
    (isOpen_ne_fun h_step_17269.continuous continuous_const).inter
      ((isOpen_ne_fun h_step_11233.continuous continuous_const).inter
        (isOpen_ne_fun h_step_14542.continuous continuous_const))
  filter_upwards [hU.mem_nhds ⟨aux_sym_10234, hz2, hz3⟩] with w hw
  obtain ⟨hw1, aux_sym_5848, h_step_26305⟩ := hw
  obtain ⟨E, hE, h_step_7328⟩ := complex_ne_zero_of_matrix_lem_9 hτ.1 hM p q w
  have h_step_4910 := hA w (w + v) E h_step_7328
  have h_step_32377 := hBs w (w + v) E h_step_7328
  have h_step_24047 : E ^ d ≠ 0 := pow_ne_zero _ hE
  rw [h_step_55675]
  simp only
  rw [div_eq_div_iff aux_sym_5848 hw1]
  have c1 := h_step_9400 w
  have c2 := h_step_9400 (w + v)
  rw [h_step_4910, h_step_32377] at c2
  apply mul_left_cancel₀ (mul_ne_zero h_step_24047 h_step_26305)
  linear_combination (mvpolyMatrixRingHomDef_3 s τ σ ε Q w) * c2 -
    (E ^ d * mvpolyMatrixRingHomDef_3 s τ σ ε Q (w + v)) * c1

end Realize

private theorem complex_deriv_lem_30 {g : ℕ} {A B : (Fin g → ℂ) → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {z : Fin g → ℂ} (hz : B z ≠ 0) (v : Fin g → ℂ) :
    fderiv ℂ (fun w => A w / B w) z v * B z ^ 2 =
      fderiv ℂ A z v * B z - A z * fderiv ℂ B z v := by
  have hR : DifferentiableAt ℂ (fun w => A w / B w) z := by
    simp only [div_eq_mul_inv]
    exact (hA z).fun_mul ((hB z).fun_inv hz)
  have aux_sym_398 : (fun w => A w / B w * B w) =ᶠ[𝓝 z] A :=
    (hB.continuous.continuousAt.eventually_ne hz).mono fun w hw => div_mul_cancel₀ (A w) hw
  have h1 : fderiv ℂ (fun w => A w / B w * B w) z = fderiv ℂ A z := aux_sym_398.fderiv_eq
  rw [fderiv_fun_mul hR (hB z)] at h1
  have h2 := congrArg (fun T : (Fin g → ℂ) →L[ℂ] ℂ => T v) h1
  simp only [add_apply, smul_apply, smul_eq_mul] at h2
  rw [← h2]
  field_simp
  ring

private theorem complex_deriv_mem_of_finset_lem_4 {g : ℕ} {ι : Type} (u : Finset ι)
    (f : ι → (Fin g → ℂ) → ℂ) (h : ∀ i, Differentiable ℂ (f i)) :
    Differentiable ℂ fun z => ∏ i ∈ u, f i z := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact differentiable_const _
  | insert a u ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a).mul ih

private theorem det_complex_of_matrix_lem {g : ℕ} {N : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ}
    (h : ∀ j k, Differentiable ℂ fun z => N z j k) : Differentiable ℂ fun z => (N z).det := by
  simp only [Matrix.det_apply']
  exact Differentiable.fun_sum fun π _ => (differentiable_const _).mul
    (complex_deriv_mem_of_finset_lem_4 Finset.univ (fun i z => N z (π i) i) fun i => h _ _)

theorem aux_lem_13814 : integralNumberFieldMvpolyDef := by
  intro g M hM L _ _ F _ _ ρ s τ σ ε m hτ _ aux_sym_5181 hsep hreg
  choose A B hB hk h_step_55675 using fun k : intermediateFieldMvpolyAlgHomDef_5 hM ρ =>
    mvpoly_ne_zero_lem_3 (s := s) (τ := τ) (σ := σ) (ε := ε) hM k
  let T := mvpolyMatrixRingHomDef_3 s τ σ ε
  have h_step_23456 : ∀ P, Differentiable ℂ (T P) := fun P => complex_deriv_of_mvpoly_lem_11 hτ P
  let f : intermediateFieldMvpolyAlgHomDef_5 hM ρ := m.coeff
  let x : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ := fun j => m.coord j
  let D : (Fin g → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun z => Matrix.of fun j k =>
    fderiv ℂ (T (A (x j))) z (Pi.single k 1) * T (B (x j)) z -
      T (A (x j)) z * fderiv ℂ (T (B (x j))) z (Pi.single k 1)
  let aux_sym_4373 : (Fin g → ℂ) → ℂ := fun z => T (A f) z * (D z).det
  let aux_sym_3956 : (Fin g → ℂ) → ℂ := fun z => T (B f) z * ∏ j, T (B (x j)) z ^ 2
  have h_step_28935 : Differentiable ℂ aux_sym_4373 := (h_step_23456 _).mul (det_complex_of_matrix_lem fun j k =>
    ((complex_deriv_of_mvpoly_lem_14 hτ _ _).mul (h_step_23456 _)).sub
      ((h_step_23456 _).mul (complex_deriv_of_mvpoly_lem_14 hτ _ _)))
  have h_step_17269 : Differentiable ℂ aux_sym_3956 :=
    (h_step_23456 _).mul (complex_deriv_mem_of_finset_lem_4 Finset.univ
      (fun j z => T (B (x j)) z ^ 2) fun j => (h_step_23456 _).pow 2)
  have h_step_52168 : ∀ᵐ z, T (B f) z ≠ 0 ∧ ∀ j, T (B (x j)) z ≠ 0 :=
    (ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 (hB f)).and
      (ae_all_iff.2 fun j => ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 (hB (x j)))
  have h_step_51422 : ∀ᵐ z, aux_sym_3956 z ≠ 0 ∧ mvpolyMatrixDetDef_8 hM m s τ σ ε z = aux_sym_4373 z / aux_sym_3956 z := by
    filter_upwards [h_step_52168] with z hz
    have aux_sym_8200 : ∏ j, T (B (x j)) z ^ 2 ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hz.2 j)
    refine ⟨mul_ne_zero hz.1 aux_sym_8200, ?_⟩
    have hDz : D z = Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((x j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
          (Pi.single k 1) := by
      ext j k
      simp only [D, Matrix.of_apply]
      rw [h_step_55675 (x j), mul_comm (T (B (x j)) z ^ 2),
        complex_deriv_lem_30 (h_step_23456 _) (h_step_23456 _) (hz.2 j)]
    have aux_sym_4336 : mvpolyMatrixDetDef_8 hM m s τ σ ε z =
        mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((f : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) z *
          (Matrix.of fun j k : Fin g =>
            fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((x j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
              (Pi.single k 1)).det := rfl
    have aux_sym_6395 : (Matrix.of fun j k => T (B (x j)) z ^ 2 *
        fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((x j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
          (Pi.single k 1)).det = (∏ j, T (B (x j)) z ^ 2) *
        (Matrix.of fun j k : Fin g =>
          fderiv ℂ (mvpolyMatrixRingHomDef_22 s τ σ ε ρ ((x j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F)) z
            (Pi.single k 1)).det := by
      rw [← Matrix.det_mul_column]
      simp only [Matrix.of_apply]
    have hb := hz.1
    simp only [aux_sym_4373, aux_sym_3956]
    rw [aux_sym_4336, hDz, aux_sym_6395, h_step_55675 f]
    have hp := aux_sym_8200
    simp only [T] at hb hp ⊢
    field_simp
  have hper : ∀ p q : Fin g → ℤ, ∀ᵐ z, mvpolyMatrixDetDef_8 hM m s τ σ ε (z + matrixComplexDef_147 τ M p q) =
      mvpolyMatrixDetDef_8 hM m s τ σ ε z := by
    intro p q
    filter_upwards [nhds_of_ring_hom_lem hM hτ aux_sym_5181 f p q,
      ae_all_iff.2 fun j => nhds_of_ring_hom_lem hM hτ aux_sym_5181 (x j) p q]
      with z hz h_step_281
    simp only [mvpolyMatrixDetDef_8]
    rw [← hz.eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [← fderiv_comp_add_right, (h_step_281 j).fderiv_eq]
  have hquot : ∀ p q : Fin g → ℤ, ∀ᵐ z, aux_sym_3956 z ≠ 0 ∧ aux_sym_3956 (z + matrixComplexDef_147 τ M p q) ≠ 0 ∧
      aux_sym_4373 (z + matrixComplexDef_147 τ M p q) / aux_sym_3956 (z + matrixComplexDef_147 τ M p q) =
        aux_sym_4373 z / aux_sym_3956 z := by
    intro p q
    have aux_sym_6778 := (measurePreserving_add_right volume
      (matrixComplexDef_147 τ M p q)).quasiMeasurePreserving.ae h_step_51422
    filter_upwards [h_step_51422, aux_sym_6778, hper p q] with z h1 h2 h3
    exact ⟨h1.1, h2.1, by rw [← h2.2, ← h1.2, h3]⟩
  refine ⟨aux_sym_4373, aux_sym_3956, h_step_28935, h_step_17269, h_step_51422.mono fun z hz => hz.1, h_step_51422.mono fun z hz => hz.2,
    fun p q => ?_, fun K hK => ?_⟩
  · filter_upwards [hquot p q] with z hz
    exact (div_eq_div_iff hz.2.1 hz.1).1 hz.2.2
  · refine integral_lt_of_matrix_complex_lem hτ hM
      (fun p q => (hquot p q).mono fun z hz => by simp only [hz.2.2]) ?_ hK
    calc ∫⁻ z in matrixComplexDef_210 τ M, (‖aux_sym_4373 z / aux_sym_3956 z‖₊ : ENNReal) ^ 2
        = ∫⁻ z in matrixComplexDef_210 τ M, (‖mvpolyMatrixDetDef_8 hM m s τ σ ε z‖₊ : ENNReal) ^ 2 :=
          lintegral_congr_ae (ae_restrict_of_ae (h_step_51422.mono fun z hz => by simp only [hz.2]))
      _ ≤ m.integralRingHomAlgHomDef s := integral_norm_le_of_number_field_lem hM m hτ aux_sym_5181 hsep
      _ < ⊤ := (hreg s).2

end aux_sym_5167.aux_sym_6953
