import Proofs.Submodule.SubmoduleLinearMapComplex4

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
open Complex
open scoped InnerProductSpace
open aux_sym_4033.aux_sym_8701

namespace aux_sym_7646.aux_sym_8701.aux_sym_10729

theorem aux_sym_110 {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] {N L Λ h X : 𝔤} {ε : ℂ} (aux_sym_10223 : ⁅L, Λ⁆ = h) (hΛ : ⁅h, Λ⁆ = (-2 : ℂ) • Λ)
    (aux_sym_6417 : ⁅N, Λ⁆ = 0) (h_step_15396 : ⁅L, X⁆ = 0) (hX : ⁅h, X⁆ = (1 : ℂ) • X) (h_step_871 : ⁅N, X⁆ = ε • X)
    (sl : ∀ Z : 𝔤, ⁅L, Z⁆ = 0 → ⁅h, Z⁆ = (-3 : ℂ) • Z → Z = 0) :
    ⁅N + I • (L - Λ), X - I • ⁅Λ, X⁆⁆ = (ε + 1) • (X - I • ⁅Λ, X⁆) ∧
      ⁅N + I • (L - Λ), X + I • ⁅Λ, X⁆⁆ = (ε - 1) • (X + I • ⁅Λ, X⁆) := by
  rw [one_smul] at hX
  have h_step_18226 : ⁅L, ⁅Λ, X⁆⁆ = X := by rw [leibniz_lie, aux_sym_10223, h_step_15396, hX, lie_zero, add_zero]
  have hY : ⁅h, ⁅Λ, X⁆⁆ = -⁅Λ, X⁆ := by rw [leibniz_lie, hΛ, hX, smul_lie]; module
  have h_step_20425 : ⁅N, ⁅Λ, X⁆⁆ = ε • ⁅Λ, X⁆ := by rw [leibniz_lie, aux_sym_6417, h_step_871, zero_lie, zero_add, lie_smul]
  have Z : ⁅Λ, ⁅Λ, X⁆⁆ = 0 := sl _ (by rw [leibniz_lie, aux_sym_10223, h_step_18226, hY, neg_add_cancel])
    (by rw [leibniz_lie h, hΛ, hY, smul_lie, lie_neg]; module)
  constructor
  · simp only [add_lie, sub_lie, smul_lie, lie_sub, lie_smul, h_step_871, h_step_15396, h_step_18226, h_step_20425, Z]
    linear_combination (norm := module) -(I_mul_I • X)
  · simp only [add_lie, sub_lie, smul_lie, lie_add, lie_smul, h_step_871, h_step_15396, h_step_18226, h_step_20425, Z]
    linear_combination (norm := module) I_mul_I • X

section ring
variable {A : Type} [Ring A] [Algebra ℂ A] {N L Λ h d σ c p q p' q' X Y : A}

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
theorem aux_sym_4918 {ε : ℂ} (aux_sym_10223 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ) (aux_sym_6417 : Commute N Λ) (h_step_15396 : Commute L X)
    (hX : h * X - X * h = (1 : ℂ) • X) (h_step_871 : N * X - X * N = ε • X)
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) {T : A} (hT : T = N + I • (L - Λ)) (hY : Y = Λ * X - X * Λ) :
    T * (X - I • Y) - (X - I • Y) * T = (ε + 1) • (X - I • Y) ∧ T * (X + I • Y) - (X + I • Y) * T = (ε - 1) • (X + I • Y) := by
  subst hT hY
  exact aux_sym_110 (𝔤 := A) aux_sym_10223 hΛ (sub_eq_zero.2 aux_sym_6417.eq) (sub_eq_zero.2 h_step_15396.eq) hX h_step_871 fun Z a b => sl Z (sub_eq_zero.1 a) b

theorem complex_eq_zero_lem_21 (aux_sym_10223 : L * Λ - Λ * L = h) (aux_sym_1420 : Commute N L) (aux_sym_6417 : Commute N Λ) (sq : d * d = 0) (aux_sym_5268 : Commute L d)
    (hd : h * d - d * h = (1 : ℂ) • d) (hc : c = N * d - d * N) (AuxStruct65 : N * c - c * N = d)
    (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c)) :
    (p * p = 0 ∧ q * q = 0 ∧ q * p + p * q = 0 ∧ d = p + q) ∧ N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧
      h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧ Commute L p ∧ Commute L q := by
  rw [one_smul] at hd
  have e : N * h = h * N := aux_sym_10223 ▸ ((aux_sym_1420.mul_right aux_sym_6417).sub_right (aux_sym_6417.mul_right aux_sym_1420)).eq
  have aux_sym_9593 : Commute L c := hc ▸ (aux_sym_1420.symm.mul_right aux_sym_5268).sub_right (aux_sym_5268.mul_right aux_sym_1420.symm)
  have hc' : h * c - c * h = c := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * hd - hd * N - e * d + d * e
  have aux_sym_7769 : d * c + c * d = 0 := by
    rw [hc]; linear_combination (norm := noncomm_ring) N * sq - sq * N
  have cc : c * c + c * c = 0 := by
    linear_combination (norm := noncomm_ring) N * aux_sym_7769 - aux_sym_7769 * N - d * AuxStruct65 - AuxStruct65 * d - sq - sq + hc * c + c * hc
  subst hp hq
  refine ⟨⟨?_, ?_, ?_, by module⟩, ?_, ?_, ?_, ?_, (aux_sym_5268.add_right aux_sym_9593).smul_right _, (aux_sym_5268.sub_right aux_sym_9593).smul_right _⟩
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq + (1 / 4 : ℂ) • aux_sym_7769 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 4 : ℂ) • sq - (1 / 4 : ℂ) • aux_sym_7769 + (1 / 8 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • sq - (1 / 4 : ℂ) • cc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • AuxStruct65 - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      -((1 / 2 : ℂ) • AuxStruct65) - (1 / 2 : ℂ) • hc
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd + (1 / 2 : ℂ) • hc'
  · linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • hd - (1 / 2 : ℂ) • hc'

theorem aux_eq_lem_2474 (s : σ * σ = 1) (a : σ * (X - I • Y) = -((X - I • Y) * σ)) (b : σ * (X + I • Y) = (X + I • Y) * σ) :
    Y = I • -(σ * X * σ) := by
  have e : σ * X = I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y
theorem aux_eq_lem_11374 (s : σ * σ = 1) (a : σ * (X - I • Y) = (X - I • Y) * σ) (b : σ * (X + I • Y) = -((X + I • Y) * σ)) :
    Y = -I • -(σ * X * σ) := by
  have e : σ * X = -I • (Y * σ) := by
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      (1 / 2 : ℂ) • a + (1 / 2 : ℂ) • b
  rw [e, smul_mul_assoc, mul_assoc, s, mul_one]
  linear_combination (norm := module) I_mul_I • Y

theorem aux_eq_zero_lem_48 (pp : p * p = 0) (qq : q * q = 0) (qp : q * p + p * q = 0) (s : σ * σ = 1) (hp : p' = -(σ * q * σ))
    (hq : q' = -(σ * p * σ)) (a : Λ * q - q * Λ = -I • p') (b : Λ * p - p * Λ = I • q') :
    q' * q' = 0 ∧ p' * p' = 0 ∧ q * p' + p' * q = 0 ∧ q' * p + p * q' = 0 ∧ q' * p' + p' * q' = 0 ∧
      p * p' + p' * p = q * q' + q' * q := by
  have a' : p' = I • (Λ * q - q * Λ) := by rw [a]; linear_combination (norm := module) I_mul_I • p'
  have b' : q' = -I • (Λ * p - p * Λ) := by rw [b]; linear_combination (norm := module) I_mul_I • q'
  have aux_sym_4629 : ∀ x y : A, -(σ * x * σ) * -(σ * y * σ) = σ * (x * y) * σ := fun x y => by
    linear_combination (norm := noncomm_ring) σ * x * s * y * σ
  refine ⟨by rw [hq, aux_sym_4629, pp, mul_zero, zero_mul], by rw [hp, aux_sym_4629, qq, mul_zero, zero_mul], ?_, ?_, ?_, ?_⟩
  · rw [a']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qq) - I • (qq * Λ)
  · rw [b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (pp * Λ) - I • (Λ * pp)
  · rw [hp, hq, aux_sym_4629, aux_sym_4629]
    linear_combination (norm := noncomm_ring) σ * qp * σ
  · rw [a', b']
    linear_combination (norm := (simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, neg_mul, mul_neg, mul_zero, zero_mul]; module))
      I • (Λ * qp) - I • (qp * Λ)
end ring

variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {X X' Y Y' : Module.End ℂ S}

theorem aux_lem_10833 : AuxStruct17 (1 : Module.End ℂ S) 1 := fun _ _ => rfl
theorem aux_lem_3450 (a : AuxStruct17 X X') (b : AuxStruct17 Y Y') : AuxStruct17 (X + Y) (X' + Y') := fun u v => by
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_left, inner_add_right, a, b]
theorem aux_lem_15436 (a : AuxStruct17 X X') (b : AuxStruct17 Y Y') : AuxStruct17 (X - Y) (X' - Y') := fun u v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, inner_sub_left, inner_sub_right, a, b]
theorem aux_lem_16729 (a : AuxStruct17 X X') (b : AuxStruct17 Y Y') : AuxStruct17 (X * Y) (Y' * X') := fun u v => by
  rw [Module.End.mul_apply, Module.End.mul_apply, a, b]
theorem complex_lem_161 (c : ℂ) (a : AuxStruct17 X X') : AuxStruct17 (c • X) ((starRingEnd ℂ c) • X') := fun u v => by
  rw [LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left, inner_smul_right, a]
theorem complex_lem_63 (c : ℝ) (a : AuxStruct17 X X') : AuxStruct17 ((c : ℂ) • X) ((c : ℂ) • X') := by
  have b := complex_lem_161 c a
  rwa [conj_ofReal] at b
theorem of_complex_lem_428 {N L Λ : Module.End ℂ S} (a : AuxStruct17 N N) (b : AuxStruct17 L Λ) : AuxStruct17 (N + I • (L - Λ)) (N + I • (L - Λ)) := by
  have c := aux_lem_3450 a (complex_lem_161 I (aux_lem_15436 b b.symm))
  rwa [conj_I, neg_smul, ← smul_neg, neg_sub] at c
theorem aux_sym_9522 (a : AuxStruct17 X X') (s : X * X = 0) (u : S) : ‖(X + X') u‖ ^ 2 = ‖X u‖ ^ 2 + ‖X' u‖ ^ 2 := by
  have z : ⟪X u, X' u⟫_ℂ = 0 := by
    rw [← a (X u) u, ← Module.End.mul_apply, s, LinearMap.zero_apply, inner_zero_left]
  rw [LinearMap.add_apply, sq, sq, sq]
  exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ z
theorem aux_sym_1914 (a : AuxStruct17 X X') (u : S) : ((‖(X + X') u‖ ^ 2 : ℝ) : ℂ) = ⟪u, ((X + X') * (X + X')) u⟫_ℂ := by
  have b := aux_lem_3450 a a.symm
  rw [add_comm X'] at b
  rw [Module.End.mul_apply, ← b, inner_self_eq_norm_sq_to_K]
  simp

theorem aux_decl_21 {N L Λ h d σ T c p q d' p' q' : Module.End ℂ S} (aux_sym_10223 : L * Λ - Λ * L = h) (hΛ : h * Λ - Λ * h = (-2 : ℂ) • Λ)
    (aux_sym_1420 : Commute N L) (aux_sym_6417 : Commute N Λ) (sq : d * d = 0) (aux_sym_5268 : Commute L d) (hd : h * d - d * h = (1 : ℂ) • d)
    (hc : c = N * d - d * N) (AuxStruct65 : N * c - c * N = d) (hp : p = (1 / 2 : ℂ) • (d + c)) (hq : q = (1 / 2 : ℂ) • (d - c))
    (hT : T = N + I • (L - Λ)) (hd' : d' = -(σ * d * σ)) (hp' : p' = -(σ * q * σ)) (hq' : q' = -(σ * p * σ))
    (sl : ∀ Z, Commute L Z → h * Z - Z * h = (-3 : ℂ) • Z → Z = 0) (s : σ * σ = 1)
    (s0 : ∀ X, T * X = X * T → σ * X = X * σ) (s1 : ∀ X, T * X - X * T = (2 : ℂ) • X → σ * X = -(X * σ))
    (s2 : ∀ X, T * X - X * T = (-2 : ℂ) • X → σ * X = -(X * σ)) (aux_sym_5446 : AuxStruct17 N N)
    (st : ∀ u v, ⟪d u, σ v⟫_ℂ = -⟪u, σ (d v)⟫_ℂ) :
    (ComplexStruct4 q q' p p' ∧ d = p + q ∧ d' = p' + q') ∧
    (N * p - p * N = (1 : ℂ) • p ∧ N * q - q * N = (-1 : ℂ) • q ∧ h * p - p * h = (1 : ℂ) • p ∧ h * q - q * h = (1 : ℂ) • q ∧
      Commute L p ∧ Commute L q) ∧ Λ * q - q * Λ = -I • p' ∧ Λ * p - p * Λ = I • q' ∧
    ∀ u, ‖(d + d') u‖ ^ 2 = ‖d u‖ ^ 2 + ‖d' u‖ ^ 2 ∧ ‖(q + q') u‖ ^ 2 = ‖q u‖ ^ 2 + ‖q' u‖ ^ 2 ∧
      ‖(p + p') u‖ ^ 2 = ‖p u‖ ^ 2 + ‖p' u‖ ^ 2 ∧ ‖(d + d') u‖ ^ 2 = 2 * ‖(q + q') u‖ ^ 2 ∧ ‖(p + p') u‖ = ‖(q + q') u‖ := by
  obtain ⟨⟨pp, qq, qp, e⟩, r⟩ := complex_eq_zero_lem_21 aux_sym_10223 aux_sym_1420 aux_sym_6417 sq aux_sym_5268 hd hc AuxStruct65 hp hq
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_4918 aux_sym_10223 hΛ aux_sym_6417 r.2.2.2.2.1 r.2.2.1 r.1 sl hT rfl
  obtain ⟨aux_sym_3657, aux_sym_9236⟩ := aux_sym_4918 aux_sym_10223 hΛ aux_sym_6417 r.2.2.2.2.2 r.2.2.2.1 r.2.1 sl hT rfl
  rw [one_add_one_eq_two] at aux_sym_5336
  rw [sub_self, zero_smul, sub_eq_zero] at aux_sym_5555
  rw [neg_add_cancel, zero_smul, sub_eq_zero] at aux_sym_3657
  rw [show (-1 - 1 : ℂ) = -2 by norm_num] at aux_sym_9236
  have a : Λ * q - q * Λ = -I • p' := hp' ▸ aux_eq_lem_11374 s (s0 _ aux_sym_3657) (s2 _ aux_sym_9236)
  have b : Λ * p - p * Λ = I • q' := hq' ▸ aux_eq_lem_2474 s (s1 _ aux_sym_5336) (s0 _ aux_sym_5555)
  obtain ⟨aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩ := aux_eq_zero_lem_48 pp qq qp s hp' hq' a b
  have e' : d' = p' + q' := by rw [hd', hp', hq', e]; noncomm_ring
  have ad : AuxStruct17 d d' := fun u v => by
    have z := st u (σ v)
    rw [← Module.End.mul_apply σ σ, s, Module.End.one_apply] at z
    rw [z, hd', LinearMap.neg_apply, inner_neg_right, Module.End.mul_apply, Module.End.mul_apply]
  have h_step_31814 : σ * N = N * σ := s0 N (hT ▸ ((Commute.refl N).add_right ((aux_sym_1420.sub_right aux_sym_6417).smul_right I)).symm.eq)
  have ac : AuxStruct17 c (σ * c * σ) := by
    have z := aux_lem_15436 (aux_lem_16729 aux_sym_5446 ad) (aux_lem_16729 ad aux_sym_5446)
    have y : d' * N - N * d' = σ * c * σ := by
      rw [hd', hc]; linear_combination (norm := noncomm_ring) -(σ * d * h_step_31814) - h_step_31814 * d * σ
    rwa [← hc, y] at z
  have aux_sym_8482 : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by simp
  have ap : AuxStruct17 p p' := by
    have z := complex_lem_63 (1 / 2) (aux_lem_3450 ad ac)
    have y : (1 / 2 : ℂ) • (d' + σ * c * σ) = p' := by
      rw [hd', hp', hq]; simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [aux_sym_8482, ← hp, y] at z
  have aux_sym_6480 : AuxStruct17 q q' := by
    have z := complex_lem_63 (1 / 2) (aux_lem_15436 ad ac)
    have y : (1 / 2 : ℂ) • (d' - σ * c * σ) = q' := by
      rw [hd', hq', hp]; simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]; module
    rwa [aux_sym_8482, ← hq, y] at z
  have l1 : (p + p') * (p + p') = (q + q') * (q + q') := by
    linear_combination (norm := noncomm_ring) pp + aux_sym_1492 - qq - aux_sym_1323 + aux_sym_3922
  have aux_sym_1247 : (d + d') * (d + d') = (q + q') * (q + q') + (q + q') * (q + q') := by
    rw [e', e]; linear_combination (norm := noncomm_ring) l1 + qp + aux_sym_4257 + aux_sym_9620 + aux_sym_4065
  refine ⟨⟨⟨aux_sym_6480, qq, ap, pp, aux_sym_1323, aux_sym_1492, qp, aux_sym_4257, aux_sym_9620, aux_sym_4065, aux_sym_3922⟩, e, e'⟩, r, a, b, fun u =>
    ⟨aux_sym_9522 ad sq u, aux_sym_9522 aux_sym_6480 qq u, aux_sym_9522 ap pp u, ?_, ?_⟩⟩
  · have z := aux_sym_1914 ad u
    rw [aux_sym_1247, LinearMap.add_apply (_ * _), inner_add_right, ← aux_sym_1914 aux_sym_6480 u, ← ofReal_add, ofReal_inj] at z
    rw [z, two_mul]
  · have z := aux_sym_1914 ap u
    rw [l1, ← aux_sym_1914 aux_sym_6480 u, ofReal_inj] at z
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 z

end aux_sym_7646.aux_sym_8701.aux_sym_10729
