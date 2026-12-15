import Proofs.MatrixLinear.SMatrixEq2202

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.MatrixLinearNs1342.S
open Matrix Complex PureShimura.L PureShimura.LT.M
open W (coreArithmeticDef_224 artin_galois_iff_lem_86 IsMvpolyPolyExistsPred54 CoreArithmeticNs4008)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 matrix_linear_eq_lem_5424 ConvexMeasureCellNs6)
open LT.A (LinearRecurrenceNs94 CoreArithmeticNs226)
open Top.U (polynomialRingsDef_1212 mvpolyPolyMvpolyDef_106)
variable {D : PolynomialRingsNs280} {J : IsPolynomialRingsEqPred490 D.n ℝ} {E : CoreArithmeticNs2402} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : LinearRecurrenceNs94 → ι → ℤ}
  {𝔪 : Submodule ℂ (CombinatoricsGraphNs978 ι)} {ρ : IsPolynomialRingsEqPred490 D.n ℂ →ₗ[ℂ] CombinatoricsGraphNs978 ι} {m : ℕ} {β : Matrix ι (Fin m) ℂ} {ϱ : Fin D.n → CoreArithmeticNs1920 m ℚ} {ψ a : CoreArithmeticNs1920 m ℚ}
  {z : CoreArithmeticNs1920 m ℝ} {n : LinearRecurrenceNs94 → ℤ} {K : ArtinGaloisNs206 E} {γ : Matrix (Fin m) ι ℂ} {α δ : ℂ} {X : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι} {c : CoreArithmeticNs1920 m ℂ}

theorem core_arithmetic_exists_of_log_surj_lem (R : ArtinGaloisNs912 D J E h ν 𝔪 ρ) {Y : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι} (d : δ ≠ 0) (e : ∀ σ τ, (∀ x ∈ E, σ x = τ x) → Y σ = Y τ)
    (b : ∀ σ, mvpoly_poly_eq_lem_12 σ.symm (Y σ) ∈ 𝔪) (s : ∀ σ, (Y (IsPolynomialRingsExistsPred102 σ))ᵀ * (diagonal fun p => σ (δ * h p)) +
      (diagonal fun p => σ (δ * h p)) * Y σ = 0) : ∃ x, ∀ σ, mvpoly_poly_coeff_ne_zero_lem ρ σ x = Y σ := by
  have cm := R.mem.2.1
  have := cm.1
  obtain ⟨F, _, hF⟩ := matrix_linear_iff_lem_442 E
  obtain ⟨K⟩ := matrix_sum_eq_lem_130 F
  choose x u v using fun σ => R.lift _ (b σ)
  refine ⟨∑ t, K.s t ∘ x (K.s t), fun σ => ?_⟩
  obtain ⟨t, a⟩ := K.polynomial_rings_iff_lem_290 σ
  have c : ∀ σ τ x, (∀ x ∈ E, σ x = τ x) → mvpoly_poly_coeff_ne_zero_lem ρ σ x = mvpoly_poly_coeff_ne_zero_lem ρ τ x := fun σ τ x k => by simp only [sum_eq_lem_2266, matrix_mem_lem_226 (R.artinGaloisDef_934 _) k]
  have y : mvpoly_poly_coeff_ne_zero_lem ρ (K.s t) (K.s t ∘ x (K.s t)) = Y (K.s t) := by rw [mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_zero_lem_384, u, matrix_linear_eq_lem_10090]
  rw [show mvpoly_poly_coeff_ne_zero_lem ρ σ _ = ∑ t, mvpoly_poly_coeff_ne_zero_lem ρ σ (K.s t ∘ x (K.s t)) by
    simp only [sum_eq_lem_2266, Finset.sum_apply, Finset.sum_smul]; exact Finset.sum_comm, Finset.sum_eq_single
    (f := fun t => mvpoly_poly_coeff_ne_zero_lem ρ σ (K.s t ∘ x (K.s t))) t (fun t' _ n =>
      (congrArg (mvpoly_poly_eq_lem_12 σ) ((v _ ((K.s t').trans σ.symm)).resolve_left fun k => n (ArtinGaloisNs206.cont_eq_zero_lem fun w m =>
        (σ.symm_apply_eq.1 (k w ((hF w).1 m).1 ((hF w).1 m).2)).trans (a w m)))).trans (map_zero _)) (by simp)]
  rcases CoreArithmeticNs226.IsCoreArithmeticEqPred2 (σ := K.s t) (ρ := σ) cm fun b u v => (a b ((hF b).2 ⟨u, v⟩)).symm with k | k
  · rw [c _ _ _ k, e _ _ k, y]
  · rw [c σ (IsPolynomialRingsExistsPred102 (K.s t)) _ k, e σ (IsPolynomialRingsExistsPred102 (K.s t)) k]
    have := add_right_cancel ((y ▸ matrix_linear_eq_zero_lem_792 R δ (K.s t) (K.s t ∘ x (K.s t))).trans (s (K.s t)).symm)
    refine Matrix.ext fun p q => mul_right_cancel₀ ((K.s t).map_ne_zero_iff.2 (mul_ne_zero d (R.mem.2.2.2 p).2.2)) ?_
    simpa only [mul_diagonal, transpose_apply] using congrFun₂ this q p
section
variable (k : WittSubspaceNs754 J h ν 𝔪 ρ β ϱ ψ a z n K γ α δ) {H : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {J' : IsPolynomialRingsEqPred490 H.n ℝ} {h_submodule_hyp_14 : Submodule ℂ (CombinatoricsGraphNs978 ι)}
  (R : ArtinGaloisNs912 H J' E h ν h_submodule_hyp_14 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin))
include k
theorem tensor_liouville_eq_lem_36 (x) : Q β (fun σ => mvpoly_poly_coeff_ne_zero_lem (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 φ).mulVecLin) σ x) (matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x)) := (k.submoduleMatrixMatrixDef_2 _).congr fun σ => by
  rw [mvpoly_poly_coeff_ne_zero_lem, mvpoly_poly_coeff_ne_zero_lem, matrix_eq_lem_1194]; rfl
theorem matrix_linear_prop_lem_1082 (u : Q β X c) {P : LinearRecurrenceNs94 → CombinatoricsGraphNs978 ι → Prop} (e : ∀ σ τ Y, (∀ x ∈ E, σ x = τ x) → P τ Y → P σ Y)
    (b : ∀ t, P (K.s t) (X (K.s t))) (σ) : P σ (X σ) := by
  obtain ⟨t, d⟩ := K.polynomial_rings_iff_lem_290 σ
  rw [k.f.core_arithmetic_eq_lem_17920 u, matrix_mem_lem_226 k.f.coreArithmeticDef_2492 d, matrix_mem_lem_226 k.f.coreArithmeticDef_2634 d, ← k.f.core_arithmetic_eq_lem_17920 u]
  exact e _ _ _ d (b t)
include R
theorem matrix_linear_eq_lem_4056 (b : c ∈ ConvexMeasureCellNs6 ϱ a φ) : ∃ X, Q β X c ∧ ∀ σ, CoreArithmeticNs782 h_submodule_hyp_14 (mvpoly_poly_eq_lem_12 σ.symm (X σ)) :=
  (k.matrix_linear_prop_of_prime_lem_26 b.1).imp fun _ q => ⟨q, fun σ => (submodule_exists_lem_18 R).2 fun x => k.f.inj (q.mul (tensor_liouville_eq_lem_36 k x)) ((tensor_liouville_eq_lem_36 k x).mul q) (b.2 x) σ⟩
theorem matrix_linear_exists_lem_1050 (q : Q β X c) (b : ∀ t, CoreArithmeticNs782 h_submodule_hyp_14 (mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)))) : c ∈ ConvexMeasureCellNs6 ϱ a φ :=
  ⟨(k.matrix_linear_eq_of_mvpoly_poly_lem_4 k.matrix_linear_prop_lem_860 q).symm, fun x => k.f.ext' (q.mul (tensor_liouville_eq_lem_36 k x)) ((tensor_liouville_eq_lem_36 k x).mul q) fun t => (submodule_exists_lem_18 R).1 (b t) x⟩
theorem matrix_linear_prop_lem_2132 {G : CoreArithmeticNs1920 m ℂ} (q : Q β X G) (s : Gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * G = polynomial_rings_eq_of_matrix_lem_166 ψ)
    (b : ∀ t, ∃ G', G' * mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)) = 1 ∧ ∀ Y ∈ h_submodule_hyp_14, mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)) * Y * G' ∈ h_submodule_hyp_14) (x) :
    ∃ x', G * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) = matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x') * G := by
  choose W mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using b
  obtain ⟨G', X', q', e⟩ := k.f.polynomial_rings_exists_of_mvpoly_poly_lem_112 fun t => mvpoly_poly_eq_lem_12 (K.s t) (W t)
  have i := k.f.ext' (q'.mul q) .mvpoly_poly_eq_lem fun t => by simpa only [map_mul, matrix_linear_eq_lem_10090, map_one, e] using congrArg (mvpoly_poly_eq_lem_12 (K.s t)) (mvpoly_poly_eq_lem_1986 t)
  have i' := mul_eq_one_comm.1 i
  have it := congrArg transpose i'
  have u := (q.mul (tensor_liouville_eq_lem_36 k (φ := φ) x)).mul q'
  have w := k.mvpolyPolySumDef_28 (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x)
  rw [transpose_mul, transpose_one] at it
  have y : (G * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) * G')ᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * 1 + 1ᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * (G * matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) * G') = MatrixLinearNs1734 β (fun _ => 0) K := by
    rw [transpose_mul, transpose_mul, transpose_one, show MatrixLinearNs1734 β (fun _ => 0) K = 0 by simp [MatrixLinearNs1734]]
    generalize matrix_linear_eq_lem_5424 ϱ (polynomial_rings_eq_of_matrix_lem_166 φ *ᵥ x) = r at w
    linear_combination (norm := noncomm_ring) G'ᵀ * w * G' + G'ᵀ * rᵀ * s * G' - G'ᵀ * rᵀ * Gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * i' + G'ᵀ * s * r * G' -
      it * polynomial_rings_eq_of_matrix_lem_166 ψ * G * r * G'
  rw [k.mvpolyPolyIdealDef_138, matrix_eq_lem_1290 .mvpoly_poly_eq_lem u, matrix_eq_lem_1290 u .mvpoly_poly_eq_lem, matrix_eq_lem_478] at y
  have cg : ∀ σ τ : LinearRecurrenceNs94, (∀ x ∈ E, σ x = τ x) → _ = _ := fun σ τ d => (k.f.core_arithmetic_eq_lem_17920 u σ).trans ((by
    rw [matrix_mem_lem_226 k.f.coreArithmeticDef_2492 d, matrix_mem_lem_226 k.f.coreArithmeticDef_2634 d] : _ = _).trans (k.f.core_arithmetic_eq_lem_17920 u τ).symm)
  have := matrix_linear_eq_lem_13222 R
  refine (core_arithmetic_exists_of_log_surj_lem R (δ := δ) (left_ne_zero_of_mul (k.convex_measure_eq_zero_lem_18 (.refl ℂ) (Classical.arbitrary ι))) cg (matrix_linear_prop_lem_1082 k u
    (P := fun σ Y => mvpoly_poly_eq_lem_12 σ.symm Y ∈ h_submodule_hyp_14) (fun σ τ Y d y => ?_) fun t => by
      simpa only [map_mul, e, mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_11648] using polynomial_rings_eq_lem_4406 t _ (R.ran _)) fun σ => ?_).imp fun x' v => by
    rw [k.f.ext (tensor_liouville_eq_lem_36 k x') u v, mul_assoc _ G', i, mul_one]
  · obtain ⟨w, y, -⟩ := R.lift _ y
    rw [← matrix_linear_eq_lem_10090 τ Y, ← y, ← matrix_linear_eq_zero_lem_384 τ w, ← mvpoly_poly_coeff_ne_zero_lem, sum_eq_lem_2266]
    simp only [← matrix_mem_lem_226 (R.artinGaloisDef_934 _) d, ← sum_eq_lem_2266]
    rw [mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_11648]; exact R.ran _
  · obtain ⟨t, d⟩ := K.polynomial_rings_iff_lem_290 σ
    have := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) y
    rw [cg _ _ d, cg (IsPolynomialRingsExistsPred102 σ) (IsPolynomialRingsExistsPred102 (K.s t)) fun x m => congrArg star (d x m), funext fun p => d _ (k.IsConvexMeasureEqPred148 p)]
    simpa only [k.f.matrix_sum_eq_lem_26, mul_one, transpose_one, one_mul] using this
variable {U : Finset ι} {e g : CoreArithmeticNs1920 m ℂ} (q : Q β (fun _ => idealSumDef U) e)
include q
theorem matrix_linear_eq_lem_11360 (u : ∀ σ C, CoreArithmeticNs782 h_submodule_hyp_14 C → idealSumDef U * C * idealSumDef U * matrix_linear_le_lem_12 (ν σ) = matrix_linear_le_lem_12 (ν σ) * (idealSumDef U * C * idealSumDef U)) (y : c ∈ ConvexMeasureCellNs6 ϱ a φ) :
    e * c * e * matrix_linear_eq_lem_5424 ϱ (mvpoly_poly_eq_lem_10 J) = matrix_linear_eq_lem_5424 ϱ (mvpoly_poly_eq_lem_10 J) * (e * c * e) := by
  obtain ⟨w, matrixLinearDef_906⟩ := k.matrixLinearDef_906
  obtain ⟨X, v, y⟩ := matrix_linear_eq_lem_4056 k R y
  replace v := (q.mul v).mul q
  have b := k.f.ext (v.mul k.matrix_linear_exists_lem_1350) (k.matrix_linear_exists_lem_1350.mul v) fun σ => by
    have := congrArg (mvpoly_poly_eq_lem_12 σ) (u σ _ (y σ))
    simp only [map_mul, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794, matrix_linear_eq_lem_11530] at this
    generalize idealSumDef U * X σ * idealSumDef U = Y at this
    ext p p'
    replace this := congrFun₂ this p p'
    simp only [matrix_linear_le_lem_12, ← diagonal_smul, mul_diagonal, diagonal_mul, Pi.smul_apply, smul_eq_mul] at this ⊢
    push_cast; linear_combination -2 * I * this
  rw [matrixDetDef_42, two_smul, map_add, map_add, tensor_liouville_eq_of_sum_lem_2, mul_add, add_mul, k.matrix_linear_eq_of_mvpoly_poly_lem_4 matrixLinearDef_906 v, add_left_inj, mul_add, add_mul, ← two_smul ℂ,
    ← two_smul ℂ] at b
  exact smul_right_injective _ two_ne_zero b
theorem matrix_linear_eq_lem_9962 (v : Q β X g) (s : ∀ c ∈ ConvexMeasureCellNs6 ϱ a φ, e * c * e * g = g * (e * c * e)) (t C) (y : CoreArithmeticNs782 h_submodule_hyp_14 C) :
    idealSumDef U * C * idealSumDef U * mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)) = mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)) * (idealSumDef U * C * idealSumDef U) := by
  obtain ⟨c, X', v', b⟩ := k.f.polynomial_rings_exists_of_mvpoly_poly_lem_112 (Pi.single t (mvpoly_poly_eq_lem_12 (K.s t) C))
  have := s c (matrix_linear_exists_lem_1050 k R v' fun t' => by
    rw [b]
    obtain rfl | d := eq_or_ne t' t
    · rwa [Pi.single_eq_same, matrix_linear_eq_lem_11648]
    · rw [Pi.single_eq_of_ne d, map_zero]; exact fun _ _ => by rw [zero_mul, mul_zero])
  replace v' := (q.mul v').mul q
  simpa only [map_mul, b, Pi.single_eq_same, matrix_linear_eq_lem_11648, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 (K.s t).symm)
    (k.f.inj (v'.mul v) (v.mul v') this (K.s t))
omit R in
theorem matrix_linear_exists_lem_1408 (s2 : g * (1 - e) = 1 - e) (s : ∀ c ∈ ConvexMeasureCellNs6 ϱ a φ, e * c * e * g = g * (e * c * e)) : ∃ X, Q β X g := by
  have e1 := k.f.ext (q.mul q) q fun _ => matrix_linear_lt_lem_364 U
  have matrix_linear_eq_lem_9940 := k.matrix_linear_eq_of_mvpoly_poly_lem_4 k.matrix_linear_prop_lem_860 q
  have c1 := s 1 ⟨by rw [one_mul, mul_one], fun _ => by rw [one_mul, mul_one]⟩
  have c2 := s _ ⟨rfl, fun x => k.matrix_linear_eq_of_mvpoly_poly_lem_4 k.matrix_linear_prop_lem_860 (k.submoduleMatrixMatrixDef_2 _)⟩
  rw [mul_one, e1] at c1
  rw [mul_assoc e, matrix_linear_eq_lem_9940, ← mul_assoc e, e1] at c2
  exact k.matrix_linear_prop_of_prime_lem_26 (by linear_combination (norm := noncomm_ring) s2 * polynomial_rings_eq_of_matrix_lem_166 a - polynomial_rings_eq_of_matrix_lem_166 a * s2 - c2 + polynomial_rings_eq_of_matrix_lem_166 a * c1 - matrix_linear_eq_lem_9940 * g + matrix_linear_eq_lem_9940)
omit R q in
theorem det_eq_lem_352 (v : Q β X g) (s : ∀ p ∈ Algebra.adjoin ℂ {polynomial_rings_eq_of_matrix_lem_166 a}, p * p = p → (1 - p + p * g).det = 1) (t) :
    (mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t))).det = 1 := by
  obtain ⟨p, b⟩ := k.f.witt_subspace_eq_of_mvpoly_poly_lem k.pr k.matrix_linear_prop_lem_860 (k.f.mk' (c := γ.map (K.s t) * β.map (K.s t)) fun t' => ⟨if t' = t then 1 else 0, by
    rw [← Matrix.mul_assoc, k.f.abs_lt_lem_418]; split_ifs with d <;> simp [d]⟩) fun t' => ⟨if t' = t then 1 else 0, by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (β.map _), k.f.abs_lt_lem_418, k.f.abs_lt_lem_418]; split_ifs <;> simp_all⟩
  have := s _ (by rw [b]; exact Polynomial.aeval_mem_adjoin_singleton ℂ _) (show γ.map (K.s t) * β.map (K.s t) * _ = _ by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (β.map _), k.f.mvpoly_poly_eq_lem, Matrix.one_mul])
  rw [k.f.det v] at this
  exact ((K.s t).symm.toRingHom.map_det (X (K.s t))).symm.trans (by rw [this, map_one])
omit q in
theorem matrix_linear_eq_lem_10850 {G : CoreArithmeticNs1920 m ℂ} {Γ : CombinatoricsGraphNs978 ι → CombinatoricsGraphNs978 ι} (v : Q β X g) (h_step_hyp_33472 : Q β (fun σ => Γ (X σ)) G) (s : gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * g = polynomial_rings_eq_of_matrix_lem_166 ψ)
    (o : ∀ (σ : LinearRecurrenceNs94) Y, Γ (mvpoly_poly_eq_lem_12 σ Y) = mvpoly_poly_eq_lem_12 σ (Γ Y)) (y : ∀ t g', g'ᵀ * diagonal h * mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t)) = diagonal h →
      (Γ g')ᵀ * diagonal h * mvpoly_poly_eq_lem_12 (K.s t).symm (Γ (X (K.s t))) = diagonal h) : Gᵀ * polynomial_rings_eq_of_matrix_lem_166 ψ * G = polynomial_rings_eq_of_matrix_lem_166 ψ := by
  rw [k.mvpolyPolyIdealDef_138, matrix_eq_lem_1290 v v] at s
  rw [k.mvpolyPolyIdealDef_138, matrix_eq_lem_1290 h_step_hyp_33472 h_step_hyp_33472]
  refine Finset.sum_congr rfl fun t _ => congrArg (fun Y : CombinatoricsGraphNs978 ι => (β.map (K.s t))ᴴ * Y * β.map (K.s t)) ?_
  have b := congrArg (fun Y => (γ.map (K.s t))ᴴ * Y * γ.map (K.s t)) s
  have d : (diagonal fun p => K.s t (δ * h p)) = K.s t δ • mvpoly_poly_eq_lem_12 (K.s t) (diagonal h) := by
    rw [matrix_linear_eq_lem_10352, ← diagonal_smul]; exact congrArg _ (funext fun p => map_mul _ _ _)
  have := matrix_linear_eq_lem_13222 R
  have tr : ∀ (σ : LinearRecurrenceNs94) (Y : CombinatoricsGraphNs978 ι), mvpoly_poly_eq_lem_12 σ Yᵀ = (mvpoly_poly_eq_lem_12 σ Y)ᵀ := fun _ _ => rfl
  simp only [k.f.matrix_sum_eq_lem_26, d, mul_smul_comm, smul_mul_assoc] at b ⊢
  have := congrArg (mvpoly_poly_eq_lem_12 (K.s t)) (y t (mvpoly_poly_eq_lem_12 (K.s t).symm (X (IsPolynomialRingsExistsPred102 (K.s t)))) (by
    simpa only [map_mul, matrix_linear_eq_lem_11648, tr] using congrArg (mvpoly_poly_eq_lem_12 (K.s t).symm) (smul_right_injective _ (left_ne_zero_of_mul
      ((map_mul _ _ _).symm.trans_ne (k.convex_measure_eq_zero_lem_18 (K.s t) (Classical.arbitrary ι)))) b)))
  simp only [o, map_mul, tr, matrix_linear_eq_lem_10090] at this
  rw [this]
end
theorem mvpoly_poly_eq_lem_1534 (σ : LinearRecurrenceNs94) (Ψ : Matrix ι ι (MvPolynomial (ι × ι) ℤ)) (Y : CombinatoricsGraphNs978 ι) :
    Ψ.map (MvPolynomial.aeval fun i => Y.map σ i.1 i.2) = (Ψ.map (MvPolynomial.aeval fun i => Y i.1 i.2)).map σ := by
  ext p q
  simpa only [Matrix.map_apply, RingHom.coe_coe] using (mvpoly_poly_supp_le_lem_98 (σ : ℂ →+* ℂ) (fun i => Y i.1 i.2) (Ψ p q)).symm
theorem threeSiteGhzOrWittVar : MatrixStruct62 := fun D J E ι _ _ h ν 𝔪 ρ m β ϱ ψ a z n M H H' φ φ' J' val_fld_1388 h_submodule_hyp_14 h_submodule_hyp_28 U U' e R' R u r => by
  obtain ⟨K, γ, α, δ, k⟩ := mvpolyPolyDef_32 M
  obtain ⟨e', (r' : ArtinGaloisNs3170 β _ e')⟩ := k.f.matrix_eq_lem_686 (matrix_linear_eq_lem_584 U')
  have q := matrix_linear_eq_lem_6776 r'
  obtain ⟨e1, e2, -⟩ := k.matrix_linear_eq_lem_12274 r'
  obtain ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4⟩ := u.sub
  obtain ⟨h_eq_hyp_2736, matrixLinearDef_936⟩ := u.ext
  obtain ⟨Ψ, hΨ⟩ := k.f.mvpoly_poly_matrix_eq_lem_78 h_eq_hyp_2736
  extract_lets Γ at matrixLinearDef_936
  replace hΨ : ∀ g X, Q β X g → Q β (fun σ => Γ (X σ)) (Ψ.map (MvPolynomial.aeval fun i => g i.1 i.2)) := hΨ
  have o : ∀ (σ : LinearRecurrenceNs94) Y, Γ (mvpoly_poly_eq_lem_12 σ Y) = mvpoly_poly_eq_lem_12 σ (Γ Y) := fun σ Y => by simp only [Γ, ← matrix_linear_eq_lem_1956, mvpoly_poly_eq_lem_1534]
  clear_value Γ
  refine ⟨e', matrix_eq_lem_1524 ((matrix_eq_lem_2202 _ _).trans (k.f.ext (q.mul (matrix_linear_eq_lem_6776 r)) q fun _ => ?_)), fun b y => ?_, ⟨e1, e2, matrix_linear_exists_lem_1050 k R q fun t => by
    rwa [matrix_linear_eq_lem_11794], fun x y => R.inj x fun σ => u4 _ (R.ran _) ?_⟩, fun c => matrix_linear_eq_lem_11360 k R q u.iso, Ψ, fun g G hG s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180 witt_subspace_le_lem_560 => ?_⟩
  · rw [idealSumDef, idealSumDef, diagonal_mul_diagonal]
    refine congrArg _ (funext fun p => ?_)
    by_cases d : p ∈ U' <;> simp [d, @u1 p]
  · obtain ⟨X, v, y⟩ := matrix_linear_eq_lem_4056 k R' y
    exact k.f.ext (v.mul q) (q.mul v) fun σ => by simpa only [map_mul, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 σ) (wittMvpolyPolyDef_84 _ (y σ))
  · simpa only [map_mul, mvpoly_poly_coeff_ne_zero_lem, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794, map_zero, RingEquiv.symm_symm] using congrArg (mvpoly_poly_eq_lem_12 σ)
      (k.f.inj ((tensor_liouville_eq_lem_36 k x).mul q) .mvpoly_poly_eq_lem_20 y σ.symm)
  obtain ⟨X, v⟩ := matrix_linear_exists_lem_1408 k q s2 witt_subspace_eq_lem_2272
  have h_step_hyp_33472 := hΨ g X v
  rw [← hG] at h_step_hyp_33472
  have y := fun t => matrixLinearDef_936.2 (mvpoly_poly_eq_lem_12 (K.s t).symm (X (K.s t))) (by
    simpa only [map_mul, map_sub, map_one, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 (K.s t).symm)
      (k.f.inj (v.mul (Q.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 q)) (Q.mvpoly_poly_eq_lem.core_arithmetic_prop_lem_12 q) s2 (K.s t))) (matrix_linear_eq_lem_9962 k R q v witt_subspace_eq_lem_2272 t) (det_eq_lem_352 k v witt_subspace_eq_lem_3180 t) (k.f.spec v witt_subspace_le_lem_560 _)
  simp only [o] at y
  have s := matrix_linear_eq_lem_10850 k R v h_step_hyp_33472 s1 o fun t => (y t).2.2.2
  have R₁ : ArtinGaloisNs912 D J E h ν 𝔪 (ρ ∘ₗ (polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ)).mulVecLin) := by
    rw [show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Top.U.matrix_eq_lem_1778, mulVecLin_one, LinearMap.comp_id]; exact M.separable_eq_lem_16.1
  refine ⟨fun d => k.f.ext h_step_hyp_33472 .mvpoly_poly_eq_lem fun σ => by rw [k.f.inj v .mvpoly_poly_eq_lem d σ, matrixLinearDef_936.1], k.f.ext' (h_step_hyp_33472.mul q) (v.mul q) fun t => by
    simpa only [map_mul, matrix_linear_eq_lem_10090, matrix_linear_eq_lem_11794] using congrArg (mvpoly_poly_eq_lem_12 (K.s t)) (y t).1, s, fun c b => ?_, fun x => ?_,
    matrix_linear_prop_lem_2132 k R h_step_hyp_33472 s fun t => (y t).2.2.1 _ R.mem.2.2.1.lie⟩
  · obtain ⟨X', v', b⟩ := matrix_linear_eq_lem_4056 k R b
    exact k.f.ext' (v'.mul h_step_hyp_33472) (h_step_hyp_33472.mul v') fun t => by
      simpa only [map_mul, matrix_linear_eq_lem_10090] using congrArg (mvpoly_poly_eq_lem_12 (K.s t)) ((y t).2.1 _ (b (K.s t)))
  · simpa only [show polynomial_rings_eq_of_matrix_lem_166 (1 : CoreArithmeticNs1920 D.n ℚ) = 1 from Top.U.matrix_eq_lem_1778, one_mulVec] using matrix_linear_prop_lem_2132 k R₁ h_step_hyp_33472 s (fun t => (y t).2.2.1 _
      fun Y b => M.separable_eq_lem_16.1.mem.2.2.1.lie _ ((R.lift Y b).elim fun x d => (congrArg (· ∈ 𝔪) d.1).mp (M.separable_eq_lem_16.1.ran _))) x
end PureShimura.MatrixLinearNs1342.S
