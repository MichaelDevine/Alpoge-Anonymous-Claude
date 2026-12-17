import Proofs.IntermediateField.IntermediateFieldPolyMatrix21

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace aux_sym_6671.LT.M
open Matrix Complex NormedSpace
variable {ι μ : Type} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ] {E : IntermediateField ℚ ℂ}
  {β : Matrix ι μ ℂ} {γ : Matrix μ ι ℂ} {X Y : (ℂ ≃+* ℂ) → Matrix ι ι ℂ} {c g : Matrix μ μ ℂ} {α : ℂ} {K : AuxStruct41 E}

theorem exp_eq_lem_72 {𝔸 𝔹 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedRing 𝔹]
    [NormedAlgebra ℝ 𝔹] [CompleteSpace 𝔹] (Φ : 𝔸 →ₗ[ℝ] 𝔹) {A : 𝔸} {δ : 𝔹} (h : ∀ b, Φ (A * b) = δ * Φ b - Φ b * δ) :
    exp (-δ) * Φ (exp A) * exp δ = Φ 1 := by
  have d : ∀ t : ℝ, HasDerivAt (fun t : ℝ => exp (t • -δ) * Φ (exp (t • A)) * exp (t • δ)) 0 t := fun t =>
    (((hasDerivAt_exp_smul_const (-δ) t).mul (Φ.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_exp_smul_const' A t))).mul (hasDerivAt_exp_smul_const' δ t)).congr_deriv (by
        simp only [Pi.mul_apply, Function.comp, LinearMap.coe_toContinuousLinearMap', h]; noncomm_ring)
  simpa using is_const_of_deriv_eq_zero (fun t => (d t).differentiableAt) (fun t => (d t).deriv) 1 0
open scoped Matrix.Norms.Operator in
theorem exp_eq_of_matrix_linear_map_lem (ϱ : (ι → ℝ) →ₗ[ℝ] Matrix μ μ ℝ) {A : Matrix ι ι ℝ} {δ : Matrix μ μ ℝ} (h : ∀ x, ϱ (A *ᵥ x) = δ * ϱ x - ϱ x * δ)
    (x : ι → ℝ) : exp (-δ) * ϱ (exp A *ᵥ x) * exp δ = ϱ x :=
  (exp_eq_lem_72 (ϱ ∘ₗ (mulVecBilin ℝ ℝ).flip x) fun b => (congrArg ϱ (mulVec_mulVec x A b).symm).trans (h _)).trans
    (congrArg ϱ (one_mulVec x))
theorem pm {P A A' : Matrix ι ι ℂ} {w : ℂ} (p : P * P = P) (a : A' * A = 1) (h : (1 - (P + P)) * A' * (1 - (P + P)) * A = w • 1) :
    ∃ P', (P' = P ∨ P' = 1 - P) ∧ P'.trace = P.trace ∧ A * P = P' * A ∧ P * A' = A' * P' := by
  have a' := mul_eq_one_comm.1 a
  refine ⟨A * P * A', ?_, by rw [trace_mul_comm, ← mul_assoc, a, one_mul], by rw [mul_assoc, a, mul_one], by
    rw [← mul_assoc, ← mul_assoc, a, one_mul]⟩
  nontriviality Matrix ι ι ℂ
  have t : (1 - (P + P)) * (1 - (P + P)) = 1 := by linear_combination (norm := noncomm_ring) p + p + p + p
  have e : A * (1 - (P + P)) * A' = w • (1 - (P + P)) := by
    have := congrArg (A * · * A' * (1 - (P + P))) h
    simpa only [mul_assoc, a', t, mul_one, mul_smul_comm, smul_mul_assoc, one_mul, ← mul_assoc A A'] using this
  have s : (w * w) • (1 : Matrix ι ι ℂ) = (1 : ℂ) • 1 := by
    rw [← t, ← smul_mul_smul_comm, ← e, t, one_smul]
    simp only [mul_assoc, ← mul_assoc A' A, a, one_mul, ← mul_assoc (1 - (P + P)), t, a']
  rw [mul_sub, sub_mul, mul_one, a', mul_add, add_mul] at e
  refine (mul_self_eq_one_iff.1 (smul_left_injective ℂ one_ne_zero s)).imp (fun q => ?_) fun q => ?_ <;> rw [q] at e <;>
    linear_combination (norm := module) (-2⁻¹ : ℂ) • e
theorem aux_sym_5461 {A B τ : Type} [CommRing A] [CommRing B] (θ : A →+* B) (v : τ → A) (p : MvPolynomial τ ℤ) :
    θ (MvPolynomial.aeval v p) = MvPolynomial.aeval (fun i => θ (v i)) p := MvPolynomial.comp_aeval_apply v θ.toIntAlgHom p
theorem AuxStruct41.mvpoly_alg_hom_eq_lem_34 {τ : Type} (p : MvPolynomial τ E) : ∃ q : MvPolynomial τ ℚ, ∀ v : τ → ℂ,
    MvPolynomial.aeval v q = ∑ t, MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) v p := by
  induction p using MvPolynomial.induction_on with
  | C b => obtain ⟨q, h⟩ := K.rat b b.2; exact ⟨.C q, fun v => by simpa using h.symm⟩
  | add p q u w =>
    obtain ⟨⟨p, u⟩, q, w⟩ := And.intro u w
    exact ⟨p + q, fun v => by simp only [map_add, u, w, Finset.sum_add_distrib]⟩
  | mul_X p i u =>
    obtain ⟨p, u⟩ := u
    exact ⟨p * .X i, fun v => by simp only [map_mul, u, MvPolynomial.aeval_X, MvPolynomial.eval₂Hom_X', Finset.sum_mul]⟩
namespace aux_sym_2504
variable (f : aux_sym_2504 β γ K)
include f
theorem aux_lem_29 {M : Matrix μ μ ℝ} (h : Q β X (M.map ofReal)) (σ) : X (aux_sym_2528 σ) = (X σ).map star := by
  rw [← f.inj h.star h (Matrix.ext fun _ _ => conj_ofReal _) σ]
  exact Matrix.ext fun _ _ => (star_star _).symm
theorem aux_lem_22144 [Nonempty ι] [FiniteDimensional ℚ E] {a : Matrix μ μ ℚ} (m : α ∈ E)
    (pr : ∀ σ τ : ℂ ≃+* ℂ, σ α = τ α → ∀ x ∈ E, σ x = τ x) (aux_sym_4055 : Q β (fun σ => σ α • 1) (a.map (Rat.cast : ℚ → ℂ))) :
    Irreducible (minpoly ℚ a) ∧ K.d ≤ (minpoly ℚ a).natDegree := by
  have i : IsIntegral ℚ α := (IsIntegral.of_finite ℚ (⟨α, m⟩ : E)).map E.val
  have : Nonempty μ := not_isEmpty_iff.1 fun _ => by
    simpa [mul_apply] using congrFun₂ (f.aux_sym_62 (RingEquiv.refl ℂ)) (Classical.arbitrary ι) (Classical.arbitrary ι)
  have r : ∀ σ : ℂ ≃+* ℂ, Polynomial.aeval (σ α) (minpoly ℚ α) = 0 := fun σ =>
    (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom α _).trans (by simp)
  rw [← minpoly.eq_of_irreducible_of_monic (minpoly.irreducible i) (map_injective (algebraMap ℚ ℂ).injective
    ((Polynomial.aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix a _).symm.trans ((Polynomial.aeval_map_algebraMap ℂ _ _).symm.trans
      ((f.ext (aux_sym_4055.aeval _) .aux_sym_256 fun σ => by simp [r]).trans (Matrix.map_zero _ (map_zero _)).symm)))) (minpoly.monic i)]
  refine ⟨minpoly.irreducible i, le_of_not_gt fun l => minpoly.ne_zero i ((Polynomial.map_eq_zero (algebraMap ℚ ℂ)).1
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun t => K.s t α) (fun t u d => AuxStruct41.aux_sym_1952 (pr _ _ d))
      (fun t => by simp [r]) (by simpa using l)))⟩
theorem exp_of_matrix_ring_hom_lem {ψ j : Matrix μ μ ℝ} {d : (ℂ ≃+* ℂ) → ι → ℂ} {n : (ℂ ≃+* ℂ) → ℤ} {ν : (ℂ ≃+* ℂ) → ι → ℤ}
    (e : ψ.map ofReal = AuxNs4330 β (fun σ => diagonal (d σ)) K) (s : ∀ σ p, star (d σ p) = -d σ p)
    (h : Q β (fun σ => I • diagonal fun p => ((2 * n σ + 1 - 2 * ν σ p : ℤ) : ℂ)) (j.map ofReal))
    (p : ∀ σ p, 0 < (I * d σ p).re * (-1) ^ (n σ + ν σ p)) : (ψ * exp ((Real.pi / 2) • j)).PosDef := by
  have k : (ψ * exp ((Real.pi / 2) • j)).map ofReal =
      AuxNs4330 β (fun σ => diagonal fun p => ((I * d σ p).re * (-1) ^ (n σ + ν σ p) : ℝ)) K := by
    have := aux_eq_lem_6940 (Y := fun σ => diagonal (d σ)) (K := K) (h.smul (Real.pi / 2)).exp .aux_sym_62
    rw [transpose_one, one_mul, ← e, show ((Real.pi / 2 : ℂ) • j.map ofReal) = ((Real.pi / 2) • j).map ofReal by ext; simp,
      ← aux_lem_23175] at this
    refine (Matrix.map_mul (f := ofRealHom)).trans (this.trans (congrArg (AuxNs4330 β · K) (funext fun σ => ?_)))
    rw [transpose_one, one_mul, ← diagonal_smul, ← diagonal_smul, exp_diagonal, diagonal_mul_diagonal]
    congr; funext q
    rw [Pi.coe_exp, ← exp_eq_exp_ℂ, ofReal_mul, conj_eq_iff_re.1 (by rw [map_mul, conj_I, ← star_def, s, neg_mul_neg]),
      show ((Real.pi / 2 : ℂ) • I • fun p => ((2 * n σ + 1 - 2 * ν σ p : ℤ) : ℂ)) q = Real.pi / 2 * I + (n σ + ν σ q : ℤ) *
        (Real.pi * I) + (-ν σ q : ℤ) * (2 * Real.pi * I) by simp; ring, exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_int_mul,
      exp_pi_mul_I, exp_pi_div_two_mul_I]
    push_cast; ring
  refine .of_dotProduct_mulVec_pos (map_injective ofReal_injective ?_) fun v z => f.lt_of_matrix_ring_hom_lem k z fun σ q _ => p σ q
  refine (conjTranspose_map _ fun _ => (conj_ofReal _).symm).trans ?_
  simp only [k, aux_eq_lem_8685, diagonal_conjTranspose]
  exact congrArg (AuxNs4330 β · K) (funext fun σ => congrArg diagonal (funext fun _ => conj_ofReal _))
theorem aux_sym_303 (h : Q β X c) (u : IsUnit c) (σ) : IsUnit (X σ) := by
  obtain ⟨c', e⟩ := u.exists_right_inv
  exact .of_mul_eq_one (β.map σ * c' * γ.map σ) (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h, Matrix.mul_assoc _ c, e, Matrix.mul_one, f.aux_sym_62])
theorem spec (h : Q β X g) (s : ∀ ζ ∈ Submonoid.closure (spectrum ℂ g), IsOfFinOrder ζ → ζ = 1) (σ : ℂ ≃+* ℂ) :
    ∀ ζ ∈ Submonoid.closure (spectrum ℂ ((X σ).map σ.symm)), IsOfFinOrder ζ → ζ = 1 := fun ζ m o =>
  σ.injective ((s _ (Submonoid.closure_le (S := (Submonoid.closure (spectrum ℂ g)).comap σ).2 (fun l (q : l ∉ resolventSet ℂ ((X σ).map σ.symm)) =>
    Submonoid.subset_closure fun u => q (by
    rw [spectrum.mem_resolventSet_iff, Algebra.algebraMap_eq_smul_one] at u ⊢
    convert (f.aux_sym_303 ((Q.aux_sym_62.smul _).aux_sym_60 h) u σ).map σ.symm.toRingHom.mapMatrix using 1
    ext; simp [one_apply, apply_ite])) m) (MonoidHom.isOfFinOrder σ.toMonoidHom o)).trans (map_one σ).symm)
theorem det (h : Q β X g) (σ : ℂ ≃+* ℂ) : (1 - γ.map σ * β.map σ + γ.map σ * β.map σ * g).det = (X σ).det := by
  rw [Matrix.mul_assoc, h, sub_add, ← Matrix.mul_sub, det_one_sub_mul_comm, Matrix.sub_mul, Matrix.mul_assoc, f.aux_sym_62]
  simp
theorem mvpoly_matrix_exists_lem_2 (h_step_15726 : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) : ∃ Ψ : Matrix μ μ (MvPolynomial (μ × μ) ℚ), ∀ g X, Q β X g →
    Q β (fun σ => h_step_15726.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := by
  let b : Matrix ι μ (MvPolynomial (μ × μ) E) := of fun p q => .C ⟨_, f.aux_sym_9404 p q⟩
  let c : Matrix μ ι (MvPolynomial (μ × μ) E) := of fun p q => .C ⟨_, f.aux_sym_9945 p q⟩
  let x : Matrix μ μ (MvPolynomial (μ × μ) E) := of fun p q => .X (p, q)
  choose Ψ h using fun p q => K.mvpoly_alg_hom_eq_lem_34 ((c * h_step_15726.map (MvPolynomial.aeval fun i => (b * x * c) i.1 i.2) * b) p q)
  refine ⟨of Ψ, fun g X k => ?_⟩
  convert f.ex (X := fun σ => h_step_15726.map (MvPolynomial.aeval fun i => X σ i.1 i.2)) fun σ τ e => by
    rw [f.aux_sym_7739 k σ, f.aux_sym_7739 k τ, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9404 e, eq_of_matrix_ring_hom_lem_33 f.aux_sym_9945 e]
  refine Matrix.ext fun p q => (h p q _).trans ?_
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize e : MvPolynomial.eval₂Hom ((K.s t).toRingHom.comp (algebraMap E ℂ)) (fun i : μ × μ => g i.1 i.2) = θ
  have u : b.map θ = β.map (K.s t) ∧ c.map θ = γ.map (K.s t) ∧ x.map θ = g := by
    refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [← e, b, c, x]
  have v : (b * x * c).map θ = X (K.s t) := by rw [Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, u.2.2, ← f.aux_sym_7739 k]
  rw [← map_apply (f := θ), Matrix.map_mul, Matrix.map_mul, u.1, u.2.1, ← v]
  generalize b * x * c = y
  rw [show (h_step_15726.map (MvPolynomial.aeval fun i => y i.1 i.2)).map θ = h_step_15726.map (MvPolynomial.aeval fun i => y.map θ i.1 i.2) from
    Matrix.ext fun p q => aux_sym_5461 θ _ (h_step_15726 p q)]
end aux_sym_2504
end aux_sym_6671.LT.M
