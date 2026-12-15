import Proofs.MatrixLinear.CoreArithmeticNs3214MatrixLinearNs42

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open SmoothHypersurfaces.CoreArithmeticNs3214

namespace ProjectiveVarieties.CoreArithmeticNs3214.WittSubspaceNs1172

theorem sum_eq_lem_20 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (prop_fld_2216 : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (val_fld_3842 : ⁅N, Λ⁆ = 0) (h_step_hyp_17454 : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (h_step_hyp_1050 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have h_step_hyp_20608 : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, prop_fld_2216, h_step_hyp_17454, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have h_step_hyp_23068 : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, val_fld_3842, h_step_hyp_1050, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, prop_fld_2216, h_step_hyp_20608, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, h_step_hyp_1050, h_step_hyp_17454, h_step_hyp_20608, h_step_hyp_23068, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, h_step_hyp_1050, h_step_hyp_17454, h_step_hyp_20608, h_step_hyp_23068, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem artin_galois_eq_lem_4406 {ε : ℂ} (prop_fld_2216 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (val_fld_3842 : Commute N Λ) (h_step_hyp_17454 : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (h_step_hyp_1050 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact sum_eq_lem_20 (𝔤 := A) prop_fld_2216 hΛ (sub_eq_zero.2 val_fld_3842.eq) (sub_eq_zero.2 h_step_hyp_17454.eq) hX h_step_hyp_1050 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem core_arithmetic_eq_zero_lem_428 (prop_fld_2216 : L * Λ - Λ * L = h) (val_fld_682 : Commute N L) (val_fld_3842 : Commute N Λ) (sq : d * d = 0) (ArtinGaloisNs1516 : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (ArtinGaloisNs452 : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := prop_fld_2216 ▸ ((val_fld_682.mul_right val_fld_3842).sub_right (val_fld_3842.mul_right val_fld_682)).eq
  have PolynomialRingsNs2010 : Commute L c := hc ▸ (val_fld_682.symm.mul_right ArtinGaloisNs1516).sub_right (ArtinGaloisNs1516.mul_right val_fld_682.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have supp_coeff_eq_lem_16 : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * supp_coeff_eq_lem_16 - supp_coeff_eq_lem_16 * N - d * ArtinGaloisNs452 - ArtinGaloisNs452 * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (ArtinGaloisNs1516.add_right PolynomialRingsNs2010).smul_right _, (ArtinGaloisNs1516.sub_right PolynomialRingsNs2010).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • supp_coeff_eq_lem_16 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • supp_coeff_eq_lem_16 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • ArtinGaloisNs452 - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • ArtinGaloisNs452) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem core_arithmetic_eq_lem_3620 (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem core_arithmetic_eq_lem_17636 (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem core_arithmetic_eq_zero_lem_22 (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have val_lt_lem_128 : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, val_lt_lem_128, pp, mul_zero, zero_mul], by rw [hp, val_lt_lem_128, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, val_lt_lem_128, val_lt_lem_128]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem core_arithmetic_eq_lem_8380 : MatrixLinearNs42 (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem core_arithmetic_eq_lem_2566 (a : MatrixLinearNs42 X X') (b : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem core_arithmetic_eq_lem_11906 (a : MatrixLinearNs42 X X') (b : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem core_arithmetic_eq_lem_12912 (a : MatrixLinearNs42 X X') (b : MatrixLinearNs42 Y Y') : MatrixLinearNs42 (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem core_arithmetic_eq_lem_10484 (c : ℂ) (a : MatrixLinearNs42 X X') : MatrixLinearNs42 (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem core_arithmetic_eq_lem_4270 (c : ℝ) (a : MatrixLinearNs42 X X') : MatrixLinearNs42 ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := core_arithmetic_eq_lem_10484 c a
  rwa [conj_ofReal] at b
theorem core_arithmetic_eq_lem_12562 {N L Λ : Module.End ℂ S} (a : MatrixLinearNs42 N N) (b : MatrixLinearNs42 L Λ) : MatrixLinearNs42 (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := core_arithmetic_eq_lem_2566 a (core_arithmetic_eq_lem_10484 I (core_arithmetic_eq_lem_11906 b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem norm_eq_zero_lem_44 (a : MatrixLinearNs42 X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem matrixNormSumDef (a : MatrixLinearNs42 X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := core_arithmetic_eq_lem_2566 a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem ideal_exists_of_prime_lem {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (prop_fld_2216 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (val_fld_682 : Commute N L) (val_fld_3842 : Commute N Λ) (sq : d * d = 0) (ArtinGaloisNs1516 : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (ArtinGaloisNs452 : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (coreArithmeticDef_1432 : MatrixLinearNs42 N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (MatrixLinearStruct78 q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := core_arithmetic_eq_zero_lem_428 prop_fld_2216 val_fld_682 val_fld_3842 sq ArtinGaloisNs1516 hd hc ArtinGaloisNs452 hp hq
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_eq_lem_4406 prop_fld_2216 hΛ val_fld_3842 r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := artin_galois_eq_lem_4406 prop_fld_2216 hΛ val_fld_3842 r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at linear_recurrence_eq_lem_486
  rw [sub_self, zero_smul, sub_eq_zero] at linear_recurrence_eq_lem_500
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at linear_recurrence_eq_lem_320
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at linear_recurrence_eq_lem_844
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ core_arithmetic_eq_lem_17636 s (s0 _ linear_recurrence_eq_lem_320) (s2 _ linear_recurrence_eq_lem_844)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ core_arithmetic_eq_lem_3620 s (s1 _ linear_recurrence_eq_lem_486) (s0 _ linear_recurrence_eq_lem_500)
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩ := core_arithmetic_eq_zero_lem_22 pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : MatrixLinearNs42 d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have h_step_hyp_36070 : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((val_fld_682.sub_right val_fld_3842).smul_right I)).symm.eq)
  have ac : MatrixLinearNs42 c (σ * c * σ) := by
    have z := core_arithmetic_eq_lem_11906 (core_arithmetic_eq_lem_12912 coreArithmeticDef_1432 ad) (core_arithmetic_eq_lem_12912 ad coreArithmeticDef_1432)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * h_step_hyp_36070) - h_step_hyp_36070 * d * σ
    rwa [← hc, y] at z
  have det_eq_lem_278 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : MatrixLinearNs42 p p' := by
    have z := core_arithmetic_eq_lem_4270 (1 / 2) (core_arithmetic_eq_lem_2566 ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [det_eq_lem_278, ← hp, y] at z
  have artin_galois_le_lem_2152 : MatrixLinearNs42 q q' := by
    have z := core_arithmetic_eq_lem_4270 (1 / 2) (core_arithmetic_eq_lem_11906 ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [det_eq_lem_278, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + core_arithmetic_exists_lem_182 - qq - witt_subspace_eq_lem_336 + core_arithmetic_eq_lem_8902
  have sqrtNormIntegralDef : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + matrix_linear_ne_zero_lem_334 + core_arithmetic_exists_lem_1208 + polynomial_rings_eq_lem_2634
  refine ⟨⟨⟨artin_galois_le_lem_2152, qq, ap, pp, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, qp, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902⟩, e, e'⟩, r, a, b, fun u =>
    ⟨norm_eq_zero_lem_44 ad sq u, norm_eq_zero_lem_44 artin_galois_le_lem_2152 qq u, norm_eq_zero_lem_44 ap pp u, ?_, ?_⟩⟩
  · have z := matrixNormSumDef ad u
    rw [sqrtNormIntegralDef, LinearMap.add_apply (_ * _), inner_add_right, ← matrixNormSumDef artin_galois_le_lem_2152 u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := matrixNormSumDef ap u
    rw [l1, ← matrixNormSumDef artin_galois_le_lem_2152 u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end ProjectiveVarieties.CoreArithmeticNs3214.WittSubspaceNs1172
