module
public import Proofs.Measure.MeasurableMeasureIntegral17
import Proofs.Measure.MeasurableMeasureIntegralLe7

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MeasureTheory MvPolynomial MeasurableMeasureNs59 Filter Topology

section Values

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

private def auxDef_2459 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (k : F) : Set (Fin g → ℂ) :=
  {u | ∃ AB : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
    ρ AB.2 ≠ 0 ∧ k = ρ AB.1 / ρ AB.2 ∧ mvpolyMatrixRingHomDef_3 s τ σ ε AB.2 u ≠ 0}

open Classical in
private def mvpolyMatrixRingHomDef_15 (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ)
    (ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F) (k : F) (u : Fin g → ℂ) : ℂ :=
  if h : u ∈ auxDef_2459 s τ σ ε ρ k then
    mvpolyMatrixRingHomDef_3 s τ σ ε h.choose.1 u / mvpolyMatrixRingHomDef_3 s τ σ ε h.choose.2 u
  else 0

private theorem eq_of_mvpoly_ring_hom_lem_16 (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (aux_sym_10374 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_step_53770 : mvpolyMatrixRingHomDef_3 s τ σ ε B u ≠ 0) :
    mvpolyMatrixRingHomDef_15 s τ σ ε ρ k u = mvpolyMatrixRingHomDef_3 s τ σ ε A u / mvpolyMatrixRingHomDef_3 s τ σ ε B u := by
  have hu : u ∈ auxDef_2459 s τ σ ε ρ k := ⟨(A, B), hB, hk, h_step_53770⟩
  rw [mvpolyMatrixRingHomDef_15, dite_eq_left hu]
  obtain ⟨hB', hk', h_step_23736⟩ := hu.choose_spec
  have h_step_9400 : ρ (hu.choose.1 * B) = ρ (A * hu.choose.2) := by
    rw [map_mul, map_mul]
    exact (div_eq_div_iff hB' hB).1 (hk'.symm.trans hk)
  have h1 := eq_of_mvpoly_ring_hom_lem_51 aux_sym_5181 h_step_9400 u
  rw [of_mvpoly_complex_lem_74, of_mvpoly_complex_lem_74] at h1
  rw [div_eq_div_iff h_step_23736 h_step_53770]
  exact h1

private theorem ne_zero_of_mvpoly_lem_13 (hτ : AuxNs1421 τ)
    (B : MvPolynomial (aux_sym_10374 g M) L) :
    IsOpen {u | mvpolyMatrixRingHomDef_3 s τ σ ε B u ≠ 0} :=
  isOpen_ne_fun (complex_deriv_of_mvpoly_lem_11 hτ B).continuous continuous_const

private theorem aux_lem_3258 (hτ : AuxNs1421 τ) (k : F) :
    IsOpen (auxDef_2459 s τ σ ε ρ k) := by
  rw [isOpen_iff_mem_nhds]
  rintro u ⟨AB, hB, hk, h_step_53770⟩
  exact Filter.mem_of_superset ((ne_zero_of_mvpoly_lem_13 hτ AB.2).mem_nhds h_step_53770)
    fun v aux_sym_6589 => ⟨AB, hB, hk, aux_sym_6589⟩

private theorem nhds_of_mvpoly_ring_hom_lem (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    {k : F} {A B : MvPolynomial (aux_sym_10374 g M) L} (hB : ρ B ≠ 0) (hk : k = ρ A / ρ B)
    {u : Fin g → ℂ} (h_step_53770 : mvpolyMatrixRingHomDef_3 s τ σ ε B u ≠ 0) :
    mvpolyMatrixRingHomDef_15 s τ σ ε ρ k =ᶠ[𝓝 u]
      fun v => mvpolyMatrixRingHomDef_3 s τ σ ε A v / mvpolyMatrixRingHomDef_3 s τ σ ε B v := by
  filter_upwards [(ne_zero_of_mvpoly_lem_13 hτ B).mem_nhds h_step_53770] with v aux_sym_6589
  exact eq_of_mvpoly_ring_hom_lem_16 aux_sym_5181 hB hk aux_sym_6589

private theorem complex_deriv_of_ring_hom_lem (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) {k : F} {u : Fin g → ℂ}
    (hu : u ∈ auxDef_2459 s τ σ ε ρ k) :
    DifferentiableAt ℂ (mvpolyMatrixRingHomDef_15 s τ σ ε ρ k) u := by
  obtain ⟨⟨A, B⟩, hB, hk, h_step_53770⟩ := hu
  have hd : DifferentiableAt ℂ
      (fun v => mvpolyMatrixRingHomDef_3 s τ σ ε A v / mvpolyMatrixRingHomDef_3 s τ σ ε B v) u := by
    simp only [div_eq_mul_inv]
    exact ((complex_deriv_of_mvpoly_lem_11 hτ A) u).fun_mul
      (((complex_deriv_of_mvpoly_lem_11 hτ B) u).fun_inv h_step_53770)
  exact hd.congr_of_eventuallyEq (nhds_of_mvpoly_ring_hom_lem hτ aux_sym_5181 hB hk h_step_53770)

private theorem mvpoly_nhds_ne_zero_of_ring_hom_lem (hτ : AuxNs1421 τ)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) {k : F}
    (hex : ∃ PQ : MvPolynomial (aux_sym_10374 g M) L × MvPolynomial (aux_sym_10374 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2) :
    ∃ Q : MvPolynomial (aux_sym_10374 g M) L, (∀ᵐ u, mvpolyMatrixRingHomDef_3 s τ σ ε Q u ≠ 0) ∧
      ∀ u, mvpolyMatrixRingHomDef_3 s τ σ ε Q u ≠ 0 →
        mvpolyMatrixRingHomDef_22 s τ σ ε ρ k =ᶠ[𝓝 u] mvpolyMatrixRingHomDef_15 s τ σ ε ρ k := by
  refine ⟨hex.choose.2, ne_zero_of_mvpoly_ring_hom_lem_4 hτ aux_sym_5181 hex.choose_spec.1, fun u hu => ?_⟩
  have h_step_55675 : mvpolyMatrixRingHomDef_22 s τ σ ε ρ k = fun v =>
      mvpolyMatrixRingHomDef_3 s τ σ ε hex.choose.1 v / mvpolyMatrixRingHomDef_3 s τ σ ε hex.choose.2 v := by
    funext v
    rw [mvpolyMatrixRingHomDef_22, dite_eq_left hex]
  rw [h_step_55675]
  exact (nhds_of_mvpoly_ring_hom_lem hτ aux_sym_5181 hex.choose_spec.1 hex.choose_spec.2 hu).symm

end Values

section Points

variable {g M : ℕ} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F} {s : L →+* ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ} {σ : aux_sym_10374 g M ≃ aux_sym_10374 g M}
  {ε : aux_sym_10374 g M → ℂ}

private theorem eval_eq_of_ring_hom_lem_6 {S : Type} [CommSemiring S] (f : L →+* S) {d : ℕ}
    {B : MvPolynomial (aux_sym_10374 g M) L} (hB : B.IsHomogeneous d) (a : S)
    (x : aux_sym_10374 g M → S) :
    eval₂ f (fun c => a * x c) B = a ^ d * eval₂ f x B := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have aux_sym_8921 : ∑ i, e i = d := by
    rw [← Finsupp.degree_eq_sum]
    by_contra h
    exact (mem_support_iff.mp he) (hB.coeff_eq_zero h)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

private def algHomDef_49 {hM : 0 < M} (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) :
    m.ring →ₐ[L] F :=
  (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val.comp m.ring.val

private theorem aux_injective_lem_239 {hM : 0 < M}
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) : Function.Injective (algHomDef_49 m) :=
  Subtype.val_injective.comp Subtype.val_injective

private theorem aeval_of_mvpoly_lem_13 {hM : 0 < M}
    {m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g} (hm : ∀ c, auxDef_13540 hM ρ c ∈ m.ring)
    {d : ℕ} {B : MvPolynomial (aux_sym_10374 g M) L} (hB : B.IsHomogeneous d) :
    algHomDef_49 m (aeval (fun c => (⟨auxDef_13540 hM ρ c, hm c⟩ : m.ring)) B) =
      ρ B / ρ (X (aux_sym_5276 hM)) ^ d := by
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  have ht : (fun c => algHomDef_49 m (⟨auxDef_13540 hM ρ c, hm c⟩ : m.ring)) =
      fun c => (ρ (X (aux_sym_5276 hM)))⁻¹ * ρ (X c) := by
    funext c
    exact div_eq_inv_mul _ _
  rw [ht, aeval_def, eval_eq_of_ring_hom_lem_6 _ hB, ← aeval_def, inv_pow, inv_mul_eq_div]
  congr 1
  exact (DFunLike.congr_fun (aeval_unique ρ) B).symm

private theorem aeval_eq_zero_of_mvpoly_ring_hom_lem_3 {hM : 0 < M}
    {m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g} (hm : ∀ c, auxDef_13540 hM ρ c ∈ m.ring)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    {P : MvPolynomial (aux_sym_10374 g M) L} (hP : P ∈ RingHom.ker ρ) :
    aeval (fun c => (⟨auxDef_13540 hM ρ c, hm c⟩ : m.ring)) P = 0 := by
  apply aux_injective_lem_239 m
  rw [map_zero, ← MvPolynomial.sum_homogeneousComponent P, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [aeval_of_mvpoly_lem_13 hm (homogeneousComponent_isHomogeneous i P),
    RingHom.mem_ker.1 (hhom P hP i), zero_div]

private theorem eq_of_complex_lem_896 [IsEmpty (Fin g)] (z : Fin g → ℂ)
    (c : aux_sym_10374 g M) : aux_sym_3667 M τ z c = 1 := by
  rw [aux_sym_3667, tsum_eq_single 0 fun n hn => absurd (Subsingleton.elim n 0) hn]
  simp [dotProduct]

private theorem ne_zero_of_ring_hom_norm_lem (hM : 0 < M)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε) (hε : ∀ c, ‖ε c‖ = 1)
    (m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g) : ρ (X (aux_sym_5276 hM)) ≠ 0 := by
  intro h0
  have hbot : ∀ k : intermediateFieldMvpolyAlgHomDef_5 hM ρ, ∃ a : L, algebraMap L _ a = k := by
    intro k
    have hle : intermediateFieldMvpolyAlgHomDef_5 hM ρ ≤ ⊥ := by
      rw [intermediateFieldMvpolyAlgHomDef_5, IntermediateField.adjoin_le_iff]
      rintro _ ⟨c, rfl⟩
      have h_step_51736 : ρ (X (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)) = 0 := h0
      simp only [h_step_51736, div_zero]
      exact zero_mem _
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 (hle k.2)
    exact ⟨a, Subtype.ext ha⟩
  have hempty : IsEmpty (Fin g) := ⟨fun j => by
    obtain ⟨a, ha⟩ := hbot (m.coord j)
    apply m.isTranscendenceBasis.1.transcendental j
    rw [← ha]
    exact isAlgebraic_algebraMap a⟩
  have h1 := eq_zero_of_mvpoly_ring_hom_lem_3 (σ := σ) (ε := ε) aux_sym_5181 h0 0
  rw [mvpolyMatrixRingHomDef_3, eval₂_X, eq_of_complex_lem_896, mul_one] at h1
  have h2 := hε (aux_sym_5276 hM)
  rw [h1, norm_zero] at h2
  exact zero_ne_one h2

private theorem eq_of_ring_hom_alg_hom_lem_9 (hM : 0 < M) (hτ : AuxNs1421 τ)
    (hshift : matrixComplexDef_137) (h_step_6180 : matrixComplexDef_124)
    (aux_sym_5181 : RingHom.ker ρ = mvpolyMatrixIdealDef_7 L s τ M σ ε)
    (hhom : ∀ P ∈ RingHom.ker ρ, ∀ d, homogeneousComponent d P ∈ RingHom.ker ρ)
    (himage : mvpolyMatrixRingHomDef_11 ρ s τ σ ε) {m : AuxNs1953 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g}
    (h_step_206 : mvpolyAlgHomDef_13 hM m) (h_step_54353 : ρ (X (aux_sym_5276 hM)) ≠ 0)
    (φ : m.ring →+* ℂ) (hφ : φ.comp (algebraMap L m.ring) = s) :
    ∃ u ∈ matrixComplexDef_210 τ M, ∀ r : m.ring,
      u ∈ auxDef_2459 s τ σ ε ρ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) ∧
        φ r = mvpolyMatrixRingHomDef_15 s τ σ ε ρ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) u := by
  set w := ρ (X (aux_sym_5276 hM)) with hw
  let t : aux_sym_10374 g M → m.ring := fun c => ⟨auxDef_13540 hM ρ c, h_step_206.1 c⟩
  let p : aux_sym_10374 g M → ℂ := fun c => φ (t c)
  have hφa : ∀ P, φ (aeval t P) = eval₂ s p P := by
    intro P
    rw [aeval_def, eval₂_comp_left, hφ]
    rfl
  have aux_sym_9449 : t (aux_sym_5276 hM) = 1 := by
    apply aux_injective_lem_239 m
    rw [map_one]
    exact div_self h_step_54353
  have hp0 : p ≠ 0 := by
    intro h
    have h1 := congrFun h (aux_sym_5276 hM)
    simp only [p, aux_sym_9449, map_one, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have h_step_28708 : ∀ P ∈ RingHom.ker ρ, eval₂ s p P = 0 := by
    intro P hP
    rw [← hφa, aeval_eq_zero_of_mvpoly_ring_hom_lem_3 h_step_206.1 hhom hP, map_zero]
  obtain ⟨z, κ, hκ, hpz⟩ := himage p hp0 h_step_28708
  obtain ⟨a, b, hab⟩ := hshift g M τ hM hτ z
  obtain ⟨e, he, h_step_35465⟩ := h_step_6180 g M τ σ ε hM hτ z a b
  refine ⟨z + matrixComplexDef_147 τ M a b, hab, fun r => ?_⟩
  set u := z + matrixComplexDef_147 τ M a b with hu
  have h_step_40064 : p = fun c => (κ * e⁻¹) * matrixComplexDef_204 M τ σ ε u c := by
    funext c
    have h1 := congrFun hpz c
    have h2 := congrFun h_step_35465 c
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, mul_assoc κ, inv_mul_cancel_left₀ he]
  have aux_sym_1515 : ∀ {d : ℕ} {A : MvPolynomial (aux_sym_10374 g M) L}, A.IsHomogeneous d →
      eval₂ s p A = (κ * e⁻¹) ^ d * mvpolyMatrixRingHomDef_3 s τ σ ε A u := by
    intro d A hA
    rw [h_step_40064, eval_eq_of_ring_hom_lem_6 s hA]
    rfl
  obtain ⟨d, A, B, hA, hB, h_step_42846, hr, β, hβ, h_step_18296⟩ := h_step_206.2 (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) r.2
  have h_step_40688 : w ^ d ≠ 0 := pow_ne_zero _ h_step_54353
  have hBt : algHomDef_49 m (aeval t B) = ρ B / w ^ d := aeval_of_mvpoly_lem_13 h_step_206.1 hB
  have h_step_31185 : algHomDef_49 m (aeval t A) = ρ A / w ^ d := aeval_of_mvpoly_lem_13 h_step_206.1 hA
  have hinv : aeval t B * (⟨β, hβ⟩ : m.ring) = 1 := by
    apply aux_injective_lem_239 m
    rw [map_mul, map_one, hBt]
    change ρ B / w ^ d * ((β : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = 1
    rw [h_step_18296, ← hw]
    field_simp
  have h_step_16523 : r * aeval t B = aeval t A := by
    apply aux_injective_lem_239 m
    rw [map_mul, hBt, h_step_31185]
    change ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) * (ρ B / w ^ d) = ρ A / w ^ d
    rw [hr]
    field_simp
  have h_step_30491 : φ (aeval t B) ≠ 0 := by
    intro h
    have h1 := congrArg φ hinv
    rw [map_mul, h, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have h_step_53770 : mvpolyMatrixRingHomDef_3 s τ σ ε B u ≠ 0 := by
    intro h
    apply h_step_30491
    rw [hφa, aux_sym_1515 hB, h, mul_zero]
  have hk : (κ * e⁻¹) ^ d ≠ 0 := pow_ne_zero _ (mul_ne_zero hκ (inv_ne_zero he))
  have h_step_16293 : φ r = mvpolyMatrixRingHomDef_3 s τ σ ε A u / mvpolyMatrixRingHomDef_3 s τ σ ε B u := by
    have h1 := congrArg φ h_step_16523
    rw [map_mul, hφa, hφa, aux_sym_1515 hB, aux_sym_1515 hA] at h1
    rw [eq_div_iff h_step_53770]
    apply mul_left_cancel₀ hk
    linear_combination h1
  exact ⟨⟨(A, B), h_step_42846, hr, h_step_53770⟩, by rw [h_step_16293, eq_of_mvpoly_ring_hom_lem_16 aux_sym_5181 h_step_42846 hr h_step_53770]⟩

end Points

theorem aux_lem_665 : auxDef_11597 := by
  intro hshift h_step_6180 g M hM L _ F _ _ ρ s τ σ ε m hτ hε aux_sym_5181 hhom himage h_step_206
  have h_step_54353 := ne_zero_of_ring_hom_norm_lem hM aux_sym_5181 hε m
  set aux_sym_5389 : F := ((m.coeff : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) with h_step_20863
  set aux_sym_10451 : Fin g → F := fun j => ((m.coord j : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) with hxF
  set U := auxDef_2459 s τ σ ε ρ aux_sym_5389 ∩ ⋂ j, auxDef_2459 s τ σ ε ρ (aux_sym_10451 j) with hU
  set aux_sym_10491 : (Fin g → ℂ) → Fin g → ℂ := fun u j => mvpolyMatrixRingHomDef_15 s τ σ ε ρ (aux_sym_10451 j) u with h_step_35875
  set H := mvpolyMatrixRingHomDef_15 s τ σ ε ρ aux_sym_5389 with hH
  refine ⟨U, aux_sym_10491, H, ?_, ?_, ?_, ?_, ?_⟩
  · exact (aux_lem_3258 hτ _).inter (isOpen_iInter_of_finite fun j => aux_lem_3258 hτ _)
  · exact differentiableOn_pi.2 fun j u hu =>
      (complex_deriv_of_ring_hom_lem hτ aux_sym_5181 (Set.mem_iInter.1 hu.2 j)).differentiableWithinAt
  · exact fun u hu => (complex_deriv_of_ring_hom_lem hτ aux_sym_5181 hu.1).differentiableWithinAt
  · have hrep : ∀ r : m.ring, ∃ PQ : MvPolynomial (aux_sym_10374 g M) L ×
        MvPolynomial (aux_sym_10374 g M) L,
        ρ PQ.2 ≠ 0 ∧ ((r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) : F) = ρ PQ.1 / ρ PQ.2 := by
      intro r
      obtain ⟨d, A, B, -, -, hB, hr, -⟩ := h_step_206.2 (r : intermediateFieldMvpolyAlgHomDef_5 hM ρ) r.2
      exact ⟨(A, B), hB, hr⟩
    obtain ⟨aux_sym_6353, hQf, hf⟩ := mvpoly_nhds_ne_zero_of_ring_hom_lem hτ aux_sym_5181 (hrep m.coeff)
    choose h_step_24266 hQx hx using fun j => mvpoly_nhds_ne_zero_of_ring_hom_lem hτ aux_sym_5181 (hrep (m.coord j))
    filter_upwards [hQf, ae_all_iff.2 hQx] with u hu1 hu2 _
    rw [mvpolyMatrixDetDef_8, (hf u hu1).eq_of_nhds]
    congr 2
    ext j k
    simp only [Matrix.of_apply]
    rw [(hx j u (hu2 j)).fderiv_eq]
  · intro z
    choose h_step_38111 h_step_41377 h_step_1129 using fun φ : {φ : m.ring →+* ℂ //
        φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} =>
      eq_of_ring_hom_alg_hom_lem_9 hM hτ hshift h_step_6180 aux_sym_5181 hhom himage h_step_206 h_step_54353 φ.1 φ.2.1
    let ψ : {φ : m.ring →+* ℂ // φ.comp (algebraMap L m.ring) = s ∧ ∀ j, φ (m.coord j) = z j} →
        {u // u ∈ U ∩ matrixComplexDef_210 τ M ∧ aux_sym_10491 u = z} := fun φ =>
      ⟨h_step_38111 φ, ⟨⟨(h_step_1129 φ m.coeff).1, Set.mem_iInter.2 fun j => (h_step_1129 φ (m.coord j)).1⟩, h_step_41377 φ⟩,
        funext fun j => (h_step_1129 φ (m.coord j)).2.symm.trans (φ.2.2 j)⟩
    have hinj : Function.Injective ψ := by
      intro φ₁ φ₂ h
      have hu : h_step_38111 φ₁ = h_step_38111 φ₂ := congrArg Subtype.val h
      apply Subtype.ext
      apply RingHom.ext
      intro r
      rw [(h_step_1129 φ₁ r).2, (h_step_1129 φ₂ r).2, hu]
    refine le_trans (le_of_eq (tsum_congr fun φ => ?_))
      (ENNReal.tsum_comp_le_tsum_of_injective hinj fun u => (‖H u.1‖₊ : ENNReal) ^ 2)
    rw [(h_step_1129 φ m.coeff).2]

end aux_sym_5167.aux_sym_6953
