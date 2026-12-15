import Proofs.SchemesCurves.MatrixLinearNs2048ContEq14
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs2048.P
open Matrix Finset PureShimura.L
open CoreArithmeticNs3762 (WittSubspaceNs8)
variable {A B R : Type} [CommRing A] [CommRing B] [CommRing R] {N N' n : ℕ} {c : Fin N → CoreArithmeticNs1920 N B} {L : MatrixMatrixSumStruct N}

theorem sum_eq_of_has_deriv_lem {S ι : Type} [CommRing S] [Algebra S B] (s : Finset ι) (D : ι → Derivation S B B) (x : B) :
    (∑ i ∈ s, D i) x = ∑ i ∈ s, D i x := map_sum (AddMonoidHom.mk' (fun D : Derivation S B B => D x) fun _ _ => rfl) D s
def coreArithmeticDef_2028 (c : Fin N → CoreArithmeticNs1920 N B) : IsPolynomialRingsEqPred490 N B →ₗ[B] CoreArithmeticNs1920 N B := Fintype.linearCombination B c
theorem core_arithmetic_eq_lem_11254 (c : Fin N → CoreArithmeticNs1920 N B) (x : IsPolynomialRingsEqPred490 N B) : cont_eq_lem_14 c x = coreArithmeticDef_2028 c x := rfl
theorem core_arithmetic_eq_lem_3796 (c : Fin N → CoreArithmeticNs1920 N B) (j : Fin N) : cont_eq_lem_14 c (Pi.single j 1) = c j := by simp [cont_eq_lem_14, Pi.single_apply]
theorem matrix_eq_lem_374 (β : B →+* R) (c : Fin N → CoreArithmeticNs1920 N B) (x : IsPolynomialRingsEqPred490 N B) : (cont_eq_lem_14 c x).map β = cont_eq_lem_14 (fun i => (c i).map β) (β ∘ x) := by
  ext p q; simp [cont_eq_lem_14, Matrix.sum_apply]
theorem matrix_sum_eq_lem_132 (β : B →+* R) (x : IsPolynomialRingsEqPred490 N B) : (ad L B x).map β = ad L R (β ∘ x) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem sum_eq_lem_322 {ι κ : Type} [Fintype κ] (β : B →+* R) (g : Matrix ι κ B) (x : κ → B) : β ∘ (g *ᵥ x) = g.map β *ᵥ (β ∘ x) :=
  funext fun i => β.map_mulVec g x i
theorem Lie.map (h : Lie c) (β : B →+* R) : Lie fun i => (c i).map β :=
  ⟨fun i j k => (congrArg β (h.1 i j k)).trans (map_neg β _), fun i j => by
    have := congrArg β.mapMatrix (h.2 i j)
    rw [map_sub, map_mul, map_mul] at this
    exact this.trans (matrix_eq_lem_374 β c fun k => c i k j)⟩
theorem core_arithmetic_eq_lem_24766 (h : Lie c) (x y : IsPolynomialRingsEqPred490 N B) : cont_eq_lem_14 c (cont_eq_lem_14 c x *ᵥ y) = cont_eq_lem_14 c x * cont_eq_lem_14 c y - cont_eq_lem_14 c y * cont_eq_lem_14 c x := by
  have e : ∀ i j, coreArithmeticDef_2028 c (c i *ᵥ Pi.single j 1) = c i * c j - c j * c i := fun i j => by
    rw [h.2, mulVec_single_one]; rfl
  conv_lhs => rw [core_arithmetic_eq_lem_11254, cont_eq_lem_14, pi_eq_sum_univ' y]
  simp only [cont_eq_lem_14, sum_mulVec, smul_mulVec, mulVec_sum, mulVec_smul, map_sum, map_smul, e, smul_sub, sum_sub_distrib,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sum, smul_smul]
  congr 1
  all_goals first | rfl | exact sum_comm.trans (by simp only [mul_comm])
theorem core_arithmetic_eq_of_matrix_lem_736 {c' : Fin N' → CoreArithmeticNs1920 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ j, g * c j = cont_eq_lem_14 c' (g *ᵥ Pi.single j 1) * g)
    (x : IsPolynomialRingsEqPred490 N B) : g * cont_eq_lem_14 c x = cont_eq_lem_14 c' (g *ᵥ x) * g := by
  conv_rhs => rw [core_arithmetic_eq_lem_11254, pi_eq_sum_univ' x]
  simp only [cont_eq_lem_14, mulVec_sum, mulVec_smul, map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h j)
theorem core_arithmetic_eq_of_matrix_lem_398 {c' : Fin N' → CoreArithmeticNs1920 N' B} {g : Matrix (Fin N') (Fin N) B} (h : ∀ x, g * cont_eq_lem_14 c x = cont_eq_lem_14 c' (g *ᵥ x) * g) (β : B →+* R) :
    ∀ x, g.map β * cont_eq_lem_14 (fun i => (c i).map β) x = cont_eq_lem_14 (fun i => (c' i).map β) (g.map β *ᵥ x) * g.map β := core_arithmetic_eq_of_matrix_lem_736 fun j => by
  have := congrArg (·.map β) (h (Pi.single j 1))
  simp only [Matrix.map_mul, core_arithmetic_eq_lem_3796, matrix_eq_lem_374, mulVec_single_one] at this ⊢
  exact this

section
variable (u : IsUnit (matrix_linear_mem_lem_2370 L B).det)
include u
theorem det_eq_lem_130 {S T : CoreArithmeticNs1920 N B} (h : ∀ z x, z ⬝ᵥ matrix_linear_mem_lem_2370 L B *ᵥ S *ᵥ x = z ⬝ᵥ matrix_linear_mem_lem_2370 L B *ᵥ T *ᵥ x) : S = T :=
  ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (mvpoly_poly_coeff_eq_lem_76 fun z x => by rw [← mulVec_mulVec, ← mulVec_mulVec, h])
theorem inj_eq_lem_48 {x y : IsPolynomialRingsEqPred490 N B} (e : ad L B x = ad L B y) : x = y :=
  mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 u) (funext fun i => by
    have := matrix_linear_eq_lem_12614 (L := L) (Pi.single i 1) x
    rwa [e, ← matrix_linear_eq_lem_12614, single_one_dotProduct, single_one_dotProduct] at this)
theorem tot_deg_ne_zero_lem_2 {δ : CoreArithmeticNs1920 N B} (d : ∀ x, ad L B (δ *ᵥ x) = δ * ad L B x - ad L B x * δ) : ∃ y, δ = ad L B y := by
  let φ : IsPolynomialRingsEqPred490 N B →ₗ[B] B := traceLinearMap _ B B ∘ₗ LinearMap.mulRight B δ ∘ₗ matrixDef_478 L B
  obtain ⟨y, e⟩ : ∃ y, ∀ x, x ⬝ᵥ matrix_linear_mem_lem_2370 L B *ᵥ y = (ad L B x * δ).trace := ⟨(matrix_linear_mem_lem_2370 L B)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  refine ⟨y, det_eq_lem_130 u fun a b => ?_⟩
  have := e (ad L B b *ᵥ a)
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996] at this
  rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, d, matrix_linear_eq_lem_4996]
  simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B a) _ (ad L B b)] at this ⊢
  exact this.symm
end

theorem core_arithmetic_eq_lem_13930 (s : WittSubspaceNs8) (β : B →+* R) : (convexMeasureDef_422 s B).map β = convexMeasureDef_422 s R := by
  rw [convexMeasureDef_422, diagonal_map (map_zero β)]; simp [convexMeasureDef_422]
theorem core_arithmetic_lt_lem_150 (s : WittSubspaceNs8) : convexMeasureDef_422 s B ^ 3 = convexMeasureDef_422 s B := by
  rw [convexMeasureDef_422, diagonal_pow]
  refine congrArg _ (funext fun a => ?_)
  rw [Pi.pow_apply]
  generalize s.w a = w
  fin_cases w <;> norm_num
theorem matrix_eq_zero_lem_188 (s : WittSubspaceNs8) (x : IsPolynomialRingsEqPred490 s.N B) : ad s.L B (convexMeasureDef_422 s B *ᵥ x) = convexMeasureDef_422 s B * ad s.L B x - ad s.L B x * convexMeasureDef_422 s B := by
  ext p q
  simp only [convexMeasureDef_422, ad, mulVec_diagonal, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.sum_apply, Matrix.smul_apply,
    map_apply, smul_eq_mul, mul_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  by_cases z : s.L.c a p q = 0
  · simp [z]
  · have := congrArg (Nat.cast : ℕ → B) (s.matrixLinearDef_1292 a q p z)
    push_cast at this
    linear_combination (-(x a * (s.L.c a p q : B))) * this

section
variable {I : Ideal B} (hI : I * I = ⊥)
local notation "q" => RingHom.mapMatrix (Ideal.Quotient.mk I)
theorem matrix_eq_zero_lem_4 {S : CoreArithmeticNs1920 N B} : q S = 0 ↔ ∀ i j, S i j ∈ I := by
  simp only [← Matrix.ext_iff, RingHom.mapMatrix_apply, map_apply, Matrix.zero_apply, Ideal.Quotient.eq_zero_iff_mem]
include hI
theorem matrix_linear_eq_zero_lem_2 {a b : B} (h : a ∈ I) (h' : b ∈ I) : a * b = 0 := hI.le (Ideal.mul_mem_mul h h')
theorem primeDef {S T : CoreArithmeticNs1920 N B} (h : q S = 0) (h' : q T = 0) : S * T = 0 :=
  Matrix.ext fun i j => mul_apply.trans (sum_eq_zero fun k _ => matrix_linear_eq_zero_lem_2 hI (matrix_eq_zero_lem_4.1 h i k) (matrix_eq_zero_lem_4.1 h' k j))
theorem ideal_eq_lem_464 {g : CoreArithmeticNs1920 N B} (h : IsUnit (q g)) : IsUnit g := by
  obtain ⟨b, e⟩ := ((isUnit_iff_isUnit_det _).1 h).exists_right_inv
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← RingHom.map_det, ← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at e
  exact (isUnit_iff_isUnit_det _).2 (.of_mul_eq_one (b * (2 - g.det * b)) (by linear_combination -matrix_linear_eq_zero_lem_2 hI e e))

theorem core_arithmetic_exists_of_det_lem_6 (u : IsUnit (matrix_linear_mem_lem_2370 L B).det) (ρ : IsPolynomialRingsEqPred490 N B →ₗ[B] CoreArithmeticNs1920 N B) (h : ∀ x y, ρ (ρ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x)
    (e : ∀ x, q (ρ x) = q (ad L B x)) {η : CoreArithmeticNs1920 N B} (a : ∀ x, ad L B (η *ᵥ x) = η * ad L B x - ad L B x * η)
    (b : ∀ x, ρ (η *ᵥ x) = η * ρ x - ρ x * η) :
    ∃ ψ, q ψ = 0 ∧ ψ * η = η * ψ ∧ ∀ x, (1 + ψ) * ρ x = ad L B ((1 + ψ) *ᵥ x) * (1 + ψ) := by
  obtain ⟨φ, rfl⟩ : ∃ φ, ρ = matrixDef_478 L B + φ := ⟨ρ - matrixDef_478 L B, (add_sub_cancel _ _).symm⟩
  simp only [LinearMap.add_apply, ← matrix_linear_eq_lem_13338] at h e b ⊢
  replace e : ∀ x, q (φ x) = 0 := fun x => add_eq_left.1 ((map_add _ _ _).symm.trans (e x))
  obtain ⟨T, hT⟩ := toBilin'.surjective (((LinearMap.mul B (CoreArithmeticNs1920 N B)).compl₁₂ (matrixDef_478 L B) φ).compr₂ (traceLinearMap _ B B))
  have k : ∀ z x, z ⬝ᵥ matrix_linear_mem_lem_2370 L B *ᵥ ((matrix_linear_mem_lem_2370 L B)⁻¹ * T) *ᵥ x = (ad L B z * φ x).trace := fun z x => by
    rw [mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ u, ← toBilin'_apply', hT]; rfl
  have t : q T = 0 := matrix_eq_zero_lem_4.2 fun i j => by
    rw [← toBilin'_single T i j, hT]
    exact I.sum_mem (t := univ) fun p _ => matrix_eq_zero_lem_4.1 (show q (ad L B (Pi.single i 1) * φ (Pi.single j 1)) = 0 by
      rw [map_mul, e, mul_zero]) p p
  have z : q ((matrix_linear_mem_lem_2370 L B)⁻¹ * T) = 0 := by rw [map_mul, t, mul_zero]
  generalize (matrix_linear_mem_lem_2370 L B)⁻¹ * T = ψ at k z
  have v : ∀ S, q S = 0 → ∀ y, φ (S *ᵥ y) = 0 ∧ q (ad L B (S *ᵥ y)) = 0 := fun S p y => by
    have m : ∀ i, (S *ᵥ y) i ∈ I := fun i => I.sum_mem (t := univ) fun j _ => I.mul_mem_right _ (matrix_eq_zero_lem_4.1 p i j)
    refine ⟨?_, matrix_eq_zero_lem_4.2 fun i j => ?_⟩
    · rw [pi_eq_sum_univ' (S *ᵥ y), map_sum]
      exact sum_eq_zero fun i _ => (map_smul _ _ _).trans (Matrix.ext fun _ _ => matrix_linear_eq_zero_lem_2 hI (m i) (matrix_eq_zero_lem_4.1 (e _) _ _))
    · rw [ad, Matrix.sum_apply]
      exact I.sum_mem fun l _ => I.mul_mem_right _ (m l)
  refine ⟨ψ, z, det_eq_lem_130 u fun z x => ?_, fun x => ?_⟩
  · have p : φ (η *ᵥ x) = η * φ x - φ x * η := by linear_combination (norm := noncomm_ring) b x - a x
    have r := k (η *ᵥ z) x
    rw [matrix_linear_eq_lem_12614, a] at r
    rw [← mulVec_mulVec, ← mulVec_mulVec, k, p, matrix_linear_eq_lem_12614, a]
    simp only [mul_sub, sub_mul, trace_sub, ← mul_assoc, trace_mul_cycle (ad L B z) _ η] at r ⊢
    linear_combination r
  · have p : φ x + ψ * ad L B x = ad L B (ψ *ᵥ x) + ad L B x * ψ := det_eq_lem_130 u fun z y => by
      have r : ad L B (φ x *ᵥ y) + φ (ad L B x *ᵥ y) = ad L B x * φ y - φ y * ad L B x + (φ x * ad L B y - ad L B y * φ x) := by
        have := h x y
        rw [add_mulVec, matrix_linear_eq_lem_7480, map_add, (v _ (e x) y).1, matrix_linear_eq_lem_4996] at this
        linear_combination (norm := noncomm_ring) this + primeDef hI (e x) (e y) - primeDef hI (e y) (e x)
      have r1 := k (ad L B z *ᵥ x) y
      have r2 := k (ad L B y *ᵥ z) x
      rw [matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996] at r1 r2
      rw [add_mulVec, add_mulVec, mulVec_add, mulVec_add, dotProduct_add, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, k,
        matrix_linear_eq_lem_12614, ← trace_add, ← mul_add, r, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_12614, matrix_linear_eq_lem_4996, matrix_linear_eq_lem_4996]
      simp only [mul_sub, mul_add, sub_mul, trace_sub, trace_add, ← mul_assoc, trace_mul_cycle (ad L B z) _ (ad L B x),
        trace_mul_cycle (ad L B z) _ (ad L B y)] at r1 r2 ⊢
      linear_combination -r1 - r2
    rw [add_mulVec, one_mulVec, matrix_linear_eq_lem_7480]
    linear_combination (norm := noncomm_ring) p + primeDef hI z (e x) - primeDef hI (v _ z x).2 z
end

theorem core_arithmetic_eq_lem_3378 : IsIdealExistsPred28 := fun s A B _ _ P φ ok un I g hI ⟨g1, g2, coreArithmeticDef_2204⟩ => by
  obtain ⟨b, hb⟩ := un.1.exists_left_inv
  have lie := Lie.map ok.lie φ
  have matrix_linear_eq_lem_12938 : P.ad φ (φ ∘ P.h) ^ 3 = P.ad φ (φ ∘ P.h) := by
    have := congrArg φ.mapMatrix ok.matrixLinearDef_1292.1
    rwa [map_pow, RingHom.mapMatrix_apply, matrix_eq_lem_374] at this
  have mp : ∀ x, (Ideal.Quotient.mk I).mapMatrix (P.ad φ x) = P.ad ((Ideal.Quotient.mk I).comp φ) (Ideal.Quotient.mk I ∘ x) :=
    fun x => matrix_eq_lem_374 _ _ x
  have matrix_linear_eq_lem_9940 := core_arithmetic_lt_lem_150 (B := B) s
  have linear_recurrence_eq_lem_320 : (Ideal.Quotient.mk I).mapMatrix (g * P.ad φ (φ ∘ P.h) - convexMeasureDef_422 s B * g) = 0 := by
    rw [map_sub, map_mul, map_mul, mp, sub_eq_zero]
    exact coreArithmeticDef_2204.trans (congrArg (· * _) (core_arithmetic_eq_lem_13930 s _).symm)
  have polynomialRingsDef_188 := core_arithmetic_eq_lem_24766 lie (φ ∘ P.h)
  change ∀ y, P.ad φ (P.ad φ _ *ᵥ y) = P.ad φ _ * P.ad φ y - P.ad φ y * P.ad φ _ at polynomialRingsDef_188
  unfold ArtinGaloisNs1534
  generalize P.ad φ (φ ∘ P.h) = θ at matrix_linear_eq_lem_12938 linear_recurrence_eq_lem_320 polynomialRingsDef_188
  have de := matrix_eq_zero_lem_188 (B := B) s
  generalize convexMeasureDef_422 s B = η at matrix_linear_eq_lem_9940 linear_recurrence_eq_lem_320 de
  obtain ⟨g₀, a1, a2⟩ : ∃ g₀, g₀ * θ = η * g₀ ∧ (Ideal.Quotient.mk I).mapMatrix g₀ = (Ideal.Quotient.mk I).mapMatrix g := by
    refine ⟨(1 - η ^ 2) * g * (1 - θ ^ 2) + b • (η ^ 2 * g * θ ^ 2 + η * g * θ), ?_, ?_⟩
    · rw [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul]
      exact congrArg₂ (· + b • ·) (by linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_9940 * g * (1 - θ ^ 2) - (1 - η ^ 2) * g * matrix_linear_eq_lem_12938)
        (by linear_combination (norm := noncomm_ring) η ^ 2 * g * matrix_linear_eq_lem_12938 - matrix_linear_eq_lem_9940 * g * θ ^ 2)
    · obtain ⟨W, hW⟩ : ∃ W, W = g * θ - η * g := ⟨_, rfl⟩
      have e1 : η ^ 2 * g * θ ^ 2 + η * g * θ = η ^ 2 * g + η ^ 2 * g + (η ^ 2 * (η * W + W * θ) + η * W) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * matrix_linear_eq_lem_9940 * g
      have e2 : (1 - η ^ 2) * g * (1 - θ ^ 2) + η ^ 2 * g = g - (1 - η ^ 2) * (η * W + W * θ) := by
        rw [hW]; linear_combination (norm := noncomm_ring) η * matrix_linear_eq_lem_9940 * g
      rw [← hW] at linear_recurrence_eq_lem_320
      rw [e1, smul_add, ← two_smul B (η ^ 2 * g), smul_smul, hb, one_smul, ← add_assoc, e2, Algebra.smul_def]
      simp only [map_add, map_sub, map_mul, linear_recurrence_eq_lem_320, mul_zero, zero_mul, add_zero, sub_zero]
  obtain ⟨G, rfl⟩ := ideal_eq_lem_464 hI ((congrArg IsUnit a2).mpr g1)
  have a3 : θ * G⁻¹.1 = G⁻¹.1 * η := by rw [Units.mul_inv_eq_iff_eq_mul, mul_assoc, ← a1, Units.inv_mul_cancel_left]
  obtain ⟨ψ, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_exists_of_det_lem_6 hI un.2 (LinearMap.mulLeft B G.1 ∘ₗ LinearMap.mulRight B G⁻¹.1 ∘ₗ coreArithmeticDef_2028 _ ∘ₗ G⁻¹.1.mulVecLin)
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, mulVecLin_apply, ← core_arithmetic_eq_lem_11254]
      rw [mulVec_mulVec, Units.inv_mul_cancel_left, ← mulVec_mulVec, core_arithmetic_eq_lem_24766 lie]
      simp only [mul_sub, sub_mul, mul_assoc, Units.inv_mul_cancel_left]) (fun x => by
      have := g2 (Ideal.Quotient.mk I ∘ (G⁻¹.1 *ᵥ x))
      rw [← mp, ← RingHom.mapMatrix_apply, ← a2, RingHom.mapMatrix_apply _ G.1, ← sum_eq_lem_322, mulVec_mulVec, Units.mul_inv,
        one_mulVec, ← matrix_sum_eq_lem_132] at this
      refine ((map_mul _ _ _).trans (congrArg _ (map_mul _ _ _))).trans ((mul_assoc _ _ _).symm.trans
        ((congrArg (· * _) this).trans ?_))
      rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, Units.mul_inv_cancel_right]) de fun x => by
      change G.1 * (P.ad φ (G⁻¹.1 *ᵥ η *ᵥ x) * _) = η * (G.1 * (P.ad φ _ * _)) - G.1 * (P.ad φ _ * _) * η
      rw [mulVec_mulVec, ← a3, ← mulVec_mulVec, polynomialRingsDef_188, ← mul_assoc η, ← a1]
      simp only [mul_sub, sub_mul, mul_assoc, a3]
      rfl
  refine ⟨(1 + ψ) * G.1, ⟨(ideal_eq_lem_464 hI (by rw [map_add, p1, add_zero, map_one]; exact isUnit_one)).mul G.isUnit, fun x => ?_,
    by rw [mul_assoc, a1, ← mul_assoc, add_mul, p2, ← mul_assoc, mul_add, one_mul, mul_one]⟩,
    matrix_eq_zero_lem_4.1 (by rw [map_sub, map_mul, map_add, p1, add_zero, map_one, one_mul, a2, sub_self])⟩
  have := core_arithmetic_ne_zero_lem_70 (G.1 *ᵥ x)
  change _ * (G.1 * (P.ad φ (G⁻¹.1 *ᵥ G.1 *ᵥ x) * _)) = _ at this
  rw [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_mulVec] at this
  rw [← mul_assoc (ad _ _ _), ← this]
  simp only [mul_assoc, Units.inv_mul, mul_one]

end PureShimura.MatrixLinearNs2048.P
