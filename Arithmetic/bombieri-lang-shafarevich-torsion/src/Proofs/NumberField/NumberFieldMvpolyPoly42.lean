import Proofs.NumberField.NumberFieldMvpolyPolyDefs3
import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.MvPolynomial.MvpolyMatrixLinIndepDefs

namespace AuxNs4304.AuxNs108

open AuxNs2092.K aux_sym_1701 Matrix SchemeGaloisNs NumberField Height Module AuxNs3983 AuxNs98 aux_sym_5167.aux_sym_6953.AuxNs108
open scoped Polynomial AlgebraicGeometry

namespace NumberFieldMvpolyNs27

open CategoryTheory AlgebraicGeometry Filter Topology MvPolynomial

variable {G : ℕ}

noncomputable def aux_sym_7374 (D : ℕ) (P : MvPolynomial (Fin G) ℂ) : MvPolynomial (Option (Fin G)) ℂ :=
  ∑ m ∈ P.support, C (P.coeff m) * X none ^ (D - m.degree) * rename some (monomial m 1)

theorem aux_lem_19354 {D : ℕ} {P : MvPolynomial (Fin G) ℂ} (hD : P.totalDegree ≤ D) :
    (aux_sym_7374 D P).IsHomogeneous D := by
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have h := ((isHomogeneous_C _ (P.coeff m)).mul (isHomogeneous_X_pow (R := ℂ) none (D - m.degree))).mul
    ((isHomogeneous_monomial (d := m) (1 : ℂ) rfl).rename_isHomogeneous (f := some))
  have le : m.degree ≤ D := (le_totalDegree hm).trans hD
  rwa [show 0 + (D - m.degree) + m.degree = D by omega] at h

theorem option_eq_of_mvpoly_complex_lem (D : ℕ) (P : MvPolynomial (Fin G) ℂ) :
    bind₁ (fun o : Option (Fin G) => o.elim 1 X) (aux_sym_7374 D P) = P := by
  have e (q : MvPolynomial (Fin G) ℂ) : bind₁ (fun o : Option (Fin G) => o.elim 1 X) (rename some q) = q := by
    rw [bind₁_rename]
    exact congrFun (congrArg DFunLike.coe (bind₁_X_left (R := ℂ) (σ := Fin G))) q
  simp only [aux_sym_7374, map_sum, map_mul, map_pow, bind₁_C_right, bind₁_X_right, e, Option.elim_none, one_pow,
    mul_one, C_mul_monomial]
  exact support_sum_monomial_coeff P

theorem eval_eq_of_mvpoly_complex_lem_9 {D : ℕ} {P : MvPolynomial (Fin G) ℂ} (hD : P.totalDegree ≤ D) (y : Option (Fin G) → ℂ)
    (hy : y none ≠ 0) : eval y (aux_sym_7374 D P) = y none ^ D * eval (fun i => y (some i) / y none) P := by
  set v : Fin G → ℂ := fun i => y (some i) / y none
  have e : y = y none • fun o => o.elim 1 v := funext fun o => by
    cases o with
    | none => simp
    | some i => simp [v, mul_div_cancel₀ _ hy]
  conv_lhs => rw [e]
  rw [eval_eq_lem_43 (aux_lem_19354 hD)]
  congr 1
  have h := congrArg (aeval v) (option_eq_of_mvpoly_complex_lem D P)
  rw [aeval_bind₁] at h
  have h₂ : (fun o : Option (Fin G) => aeval v (o.elim (1 : MvPolynomial (Fin G) ℂ) X)) = fun o => o.elim 1 v := by
    funext o
    cases o <;> simp
  rw [h₂] at h
  simpa using h

theorem eval_ne_zero_of_mvpoly_matrix_lem {Ω : Matrix (Fin G) (Fin G) ℂ} (h_step_54887 : aux_sym_4990 Ω) {f : Option (Fin G) → aux_sym_6119 (Fin G) 4}
    (hf : AuxNs670 Ω f) {Q : MvPolynomial (Option (Fin G)) ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n) (Q₀ : Q ≠ 0) :
    IsOpen {b : V (Fin G) | eval (matrixComplexDef_130 Ω b ∘ f) Q ≠ 0} ∧ Dense {b : V (Fin G) | eval (matrixComplexDef_130 Ω b ∘ f) Q ≠ 0} := by
  obtain ⟨R, hR⟩ := h_step_54887.aux_lem_29120
  choose F h_step_55963 hF using fun o => (aux_lem_24613 h_step_54887 (by decide : Even 4) (f o)).aux_sym_5811
  let q : (Fin G → ℂ) → ℂ := fun z => eval (fun o => F o z) Q
  have hq : Differentiable ℂ q := by
    simp only [q, eval_eq]
    fun_prop
  have key (a : V (Fin G)) : eval (aux_sym_296 4 Ω a ∘ f) Q =
      ex ((((1 : ℕ) : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) ^ n * q (aux_sym_5201 Ω a) := by
    have : aux_sym_296 4 Ω a ∘ f = ex ((((1 : ℕ) : ℝ) : ℂ) * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) • fun o => F o (aux_sym_5201 Ω a) :=
      funext fun o => hF o a
    rw [this, eval_eq_lem_43 hQ]
  have h_step_3910 (z : ℂ) : ex z ≠ 0 := Complex.exp_ne_zero _
  let L : V (Fin G) →ₗ[ℝ] (Fin G → ℂ) := (R : V (Fin G) →ₗ[ℝ] (Fin G → ℂ)) ∘ₗ ((4 : ℝ) • LinearMap.id)
  have hL (b : V (Fin G)) : L b = aux_sym_5201 Ω ((4 : ℝ) • b) := by rw [← hR]; rfl
  have set_eq : {b : V (Fin G) | eval (matrixComplexDef_130 Ω b ∘ f) Q ≠ 0} = L ⁻¹' {z | q z ≠ 0} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hL]
    have : matrixComplexDef_130 Ω b ∘ f = aux_sym_296 4 Ω ((4 : ℝ) • b) ∘ f := by
      funext o
      simp [matrixComplexDef_182]
    rw [this, key, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (h_step_3910 _))]
  have aux_sym_625 : Function.Surjective L := fun z => by
    obtain ⟨a, rfl⟩ := (R : V (Fin G) ≃ₗ[ℝ] (Fin G → ℂ)).surjective z
    exact ⟨(4 : ℝ)⁻¹ • a, by simp [L]⟩
  have op : IsOpen {z | q z ≠ 0} := isOpen_ne_fun hq.continuous continuous_const
  have de : Dense {z | q z ≠ 0} := by
    refine dense_iff_inter_open.2 fun O hO ⟨z₀, hz₀⟩ => ?_
    by_contra h
    have zero : ∀ z ∈ O, q z = 0 := fun z hz => by_contra fun k => h ⟨z, hz, k⟩
    have all : Set.EqOn q 0 Set.univ := (aux_sym_2950.T.MvpolyComplexNs4.aux_sym_5950 isOpen_univ hq.differentiableOn).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z₀) (Filter.eventually_of_mem (hO.mem_nhds hz₀) zero)
    exact Q₀ (hf Q n hQ fun a => by rw [key, all (Set.mem_univ _), Pi.zero_apply, mul_zero])
  rw [set_eq]
  exact ⟨op.preimage (L.continuous_of_finiteDimensional), de.preimage (L.isOpenMap_of_finiteDimensional aux_sym_625)⟩


theorem complex_le_of_ring_hom_lem {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {g : ℕ} {U : A.X.left.Opens}
    {t : Fin g → Γ(A.X.left, U)} {u : (Fin g → ℂ) →+ aux_sym_3628 A σ} (hu : RingHomComplexDerivStruct t u) :
    ∃ (ι : Type) (_ : Countable ι) (S : ι → Set (Fin g → ℂ)), (∀ i, IsOpen (S i)) ∧ (∀ i, Dense (S i)) ∧
      ∀ z, (∀ i, z ∈ S i) → ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ O := by
  have hu' : AuxNs372.RingHomComplexDerivStruct (X := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) t u := ⟨hu.1, hu.2, hu.3, hu.4⟩
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨W₀, h_step_44149, w₁, -⟩ := exists_isAffineOpen_mem_and_subset (X := A.X.left) (U := ⊤) (x := (u 0).aux_decl_92 default) trivial
  have := AuxNs4304.aux_lem_21865 (A := aux_sym_4240.aux_sym_7528.aux_sym_3836 A) h_step_44149
  refine ⟨Γ(A.X.left, W₀), inferInstance, fun s => {z | (A.X.left.basicOpen s : Set A.X.left).Nonempty →
    ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ A.X.left.basicOpen s}, fun s => ?_, fun s => ?_, fun z hz O hO => ?_⟩
  · by_cases h : (A.X.left.basicOpen s : Set A.X.left).Nonempty
    · simpa [h] using (hu.aux_sym_5811 (A.X.left.basicOpen s) 0).1
    · simp [h]
  · by_cases h : (A.X.left.basicOpen s : Set A.X.left).Nonempty
    · exact fun z => mem_closure_iff_frequently.2 ((aux_sym_2950.T.frequently_nhds_le_of_complex_lem_3 hu' h z).mono fun w hw _ => hw)
    · simp [h]
  · obtain ⟨q, aux_sym_2538, h_step_22569⟩ := nonempty_preirreducible_inter O.2 W₀.2 (Set.nonempty_coe_sort.1 hO) ⟨_, w₁⟩
    obtain ⟨s, s₁, s₂⟩ := h_step_44149.exists_basicOpen_le (V := O) ⟨q, aux_sym_2538⟩ h_step_22569
    exact fun x hx => s₁ (hz s ⟨q, s₂⟩ hx)

end NumberFieldMvpolyNs27

open NumberFieldMvpolyNs27 MvPolynomial in
theorem aux_sym_174 : AuxNs6245 := by
  intro K _ A e m c U t u hu k Z X G W χ f hX hχ hf
  let _ := e.toAlgebra
  obtain ⟨ι, _, S, aux_sym_8519, aux_sym_2788, aux_sym_4990⟩ := complex_le_of_ring_hom_lem hu
  obtain ⟨R, hR⟩ := Z.aux_sym_5808.aux_lem_29120
  let φ : V (Fin G) →ₗ[ℝ] (Fin (dim A) → ℂ) :=
    (Matrix.mulVecLin Z.linear).restrictScalars ℝ ∘ₗ (R : V (Fin (dim A)) →ₗ[ℝ] (Fin (dim A) → ℂ)) ∘ₗ χ.real
  have hφ (b : V (Fin G)) : Z.cover (χ.real b) = u (φ b) := by
    rw [Z.aux_sym_7629, ← hR]
    rfl
  have φs : Function.Surjective φ := by
    intro z
    have hu : IsUnit Z.linear := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 Z.det_ne_zero)
    obtain ⟨a, ha⟩ := R.surjective (Z.linear⁻¹ *ᵥ z)
    obtain ⟨b, rfl⟩ := hχ a
    refine ⟨b, ?_⟩
    change Z.linear *ᵥ R (χ.real b) = z
    rw [ha, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu),
      Matrix.one_mulVec]
  let Q (P : MvPolynomial (Fin G) aux_sym_4014) : MvPolynomial (Option (Fin G)) ℂ :=
    MvPolynomial.X none * NumberFieldMvpolyNs27.aux_sym_7374 (P.map e).totalDegree (P.map e)
  have hQ (P) : (Q P).IsHomogeneous (1 + (P.map e).totalDegree) :=
    (isHomogeneous_X ℂ none).mul (NumberFieldMvpolyNs27.aux_lem_19354 le_rfl)
  have Q₀ (P : MvPolynomial (Fin G) aux_sym_4014) (h : P ≠ 0) : Q P ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) fun h' => h (map_injective e e.injective ?_)
    rw [← NumberFieldMvpolyNs27.option_eq_of_mvpoly_complex_lem (P.map e).totalDegree (P.map e), h', map_zero, map_zero]
  let T (P : MvPolynomial (Fin G) aux_sym_4014) : Set (V (Fin G)) := {b | P ≠ 0 → eval (matrixComplexDef_130 W.Ω b ∘ f) (Q P) ≠ 0}
  have hT (P : MvPolynomial (Fin G) aux_sym_4014) : IsOpen (T P) ∧ Dense (T P) := by
    by_cases h : P = 0
    · simp [T, h]
    · simpa [T, h] using eval_ne_zero_of_mvpoly_matrix_lem W.aux_sym_5808 hf (hQ P) (Q₀ P h)
  have : Countable aux_sym_4014 := aux_sym_2950.T.aux_lem_20802
  let F : ι ⊕ MvPolynomial (Fin G) aux_sym_4014 → Set (V (Fin G)) := Sum.elim (fun i => φ ⁻¹' S i) T
  have dense := dense_iInter_of_isOpen (f := F)
    (by rintro (i | P); exacts [(aux_sym_8519 i).preimage φ.continuous_of_finiteDimensional, (hT P).1])
    (by rintro (i | P); exacts [(aux_sym_2788 i).preimage (φ.isOpenMap_of_finiteDimensional φs), (hT P).2])
  obtain ⟨b, hb⟩ := dense.nonempty
  rw [Set.mem_iInter] at hb
  have y₀ : matrixComplexDef_130 W.Ω b (f none) ≠ 0 := by
    have := hb (Sum.inr 1) one_ne_zero
    simp only [Q, map_mul, MvPolynomial.eval_X, Function.comp_apply] at this
    exact left_ne_zero_of_mul this
  refine ⟨b, y₀, algebraicIndependent_iff.2 fun P hP => by_contra fun h => hb (Sum.inr P) h ?_, fun O hO => ?_⟩
  · simp only [Q, map_mul, MvPolynomial.eval_X]
    rw [NumberFieldMvpolyNs27.eval_eq_of_mvpoly_complex_lem_9 le_rfl (matrixComplexDef_130 W.Ω b ∘ f) y₀]
    have : eval (fun i => (matrixComplexDef_130 W.Ω b ∘ f) (some i) / (matrixComplexDef_130 W.Ω b ∘ f) none) (P.map e) =
        aeval (aux_decl_202 (matrixComplexDef_130 W.Ω) f b) P := by
      rw [eval_map, aeval_def]
      rfl
    rw [this, hP, mul_zero, mul_zero]
  · rw [hφ]
    exact aux_sym_4990 _ (fun i => hb (Sum.inl i)) O hO

end AuxNs4304.AuxNs108
