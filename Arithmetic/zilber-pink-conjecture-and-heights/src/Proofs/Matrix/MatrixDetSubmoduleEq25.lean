import Mathlib
import Proofs.Matrix.MatrixSubmoduleComplex18

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_2639
open Matrix
open W (aux_sym_816 aux_sym_8415 auxDef_194)
open aux_sym_7836 (aux_sym_3395)

section
variable {R : Type} [CommRing R]

theorem eq_of_ring_hom_lem_114 {m : ℕ} (L : MatrixSumStruct m) {S : Type} [CommRing S] (φ : R →+* S) (x : aux_sym_3583 m R) :
    (ad L R x).map φ = ad L S (fun i => φ (x i)) := by
  ext a b
  simp [ad, Matrix.map_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, map_intCast]

theorem aux_sym_1019 {m : ℕ} (L : MatrixSumStruct m) (v : aux_sym_3583 m R) :
    ad L R v = ∑ i, v i • ad L R (Pi.single i 1) := by
  unfold ad
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

theorem eq_of_ring_hom_lem_364 {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁} (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
    (φ : ℚ →+* R) (z : aux_sym_3583 D.n R) : ι.map φ * ad D.L R z = ad D₁.L R (ι.map φ *ᵥ z) * ι.map φ := by
  have base : ∀ i, ι.map φ * ad D.L R (Pi.single i 1) = ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) * ι.map φ := by
    intro i
    have e := congrArg (fun A => A.map φ) (h (Pi.single i 1))
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_114] at e
    have s1 : (fun j => φ ((Pi.single i (1 : ℚ) : aux_sym_3583 D.n ℚ) j)) = (Pi.single i 1 : aux_sym_3583 D.n R) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    have s2 : (fun j => φ ((ι *ᵥ (Pi.single i (1 : ℚ) : aux_sym_3583 D.n ℚ)) j)) = ι.map φ *ᵥ (Pi.single i 1 : aux_sym_3583 D.n R) := by
      ext j; simp [Matrix.mulVec_single]
    rw [s1, s2] at e
    exact e
  rw [aux_sym_1019 D.L z, Matrix.mul_sum]
  rw [aux_sym_1019 D₁.L (ι.map φ *ᵥ z), Matrix.sum_mul]
  have col : ∀ i, ad D₁.L R (ι.map φ *ᵥ Pi.single i 1) = ∑ k, ι.map φ k i • ad D₁.L R (Pi.single k 1) := by
    intro i; rw [aux_sym_1019 D₁.L]; simp [Matrix.mulVec_single]
  simp only [Matrix.mul_smul, base, col, Matrix.mulVec, dotProduct, Finset.sum_smul, Matrix.sum_mul, Matrix.smul_mul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm]
end

open Complex

theorem complex_eq_zero_lem_42 {m : ℕ} (L : MatrixSumStruct m) (x : aux_sym_3583 m ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  have e : (ad L ℂ x *ᵥ x) k = ∑ i, ∑ j, x i * x j * (L.c i k j : ℂ) := by
    simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hS : (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = -(∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  have h2 : (2 : ℂ) * (∑ i, ∑ j, x i * x j * (L.c i k j : ℂ)) = 0 := by linear_combination hS
  rw [e, Pi.zero_apply]
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

theorem aux_eq_zero_lem_1972 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.pm y *ᵥ aux_sym_135 y = 0 := by
  have a : D.aux_sym_905 y *ᵥ aux_sym_135 y = 0 := complex_eq_zero_lem_42 D.L (aux_sym_135 y)
  unfold AuxStruct54.pm
  rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec, a,
    Matrix.mulVec_zero, smul_zero, sub_zero, smul_zero]

theorem aux_eq_zero_lem_1028 (D : AuxStruct54) (y : aux_sym_3583 D.n ℝ) : D.co y y = 0 := by
  unfold AuxStruct54.co; rw [aux_eq_zero_lem_1972, Matrix.mulVec_zero, smul_zero]

theorem eq_of_matrix_complex_lem_214 {m n : ℕ} {A₁ : aux_sym_5046 m ℂ} {A : aux_sym_5046 n ℂ} {T : Matrix (Fin m) (Fin n) ℂ} (h : A₁ * T = T * A) :
    A₁ ^ 2 * T = T * A ^ 2 := by
  rw [pow_two, pow_two, Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

abbrev matrixComplexDef_75 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) : Matrix (Fin m) (Fin n) ℂ := ι.map (Rat.castHom ℂ)

section
variable {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁}

theorem aux_eq_lem_15561 (y : aux_sym_3583 D.n ℝ) : aux_sym_135 (aux_sym_816 ι y) = matrixComplexDef_75 ι *ᵥ aux_sym_135 y := by
  ext i
  simp [aux_sym_135, aux_sym_816, matrixComplexDef_75, Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem aux_eq_lem_5176 (y : aux_sym_3583 D.n ℝ) : D₁.aux_sym_905 (aux_sym_816 ι y) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * D.aux_sym_905 y := by
  unfold AuxStruct54.aux_sym_905; rw [aux_eq_lem_15561]; exact (eq_of_ring_hom_lem_364 h (Rat.castHom ℂ) (aux_sym_135 y)).symm

theorem aux_eq_lem_12195 (y : aux_sym_3583 D.n ℝ) : D₁.pm (aux_sym_816 ι y) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * D.pm y := by
  have a := aux_eq_lem_5176 h y
  have a2 := eq_of_matrix_complex_lem_214 a
  unfold AuxStruct54.pm
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem aux_eq_lem_13517 (y : aux_sym_3583 D.n ℝ) : D₁.aux_sym_68 (aux_sym_816 ι y) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * D.aux_sym_68 y := by
  have a := aux_eq_lem_5176 h y
  have a2 := eq_of_matrix_complex_lem_214 a
  unfold AuxStruct54.aux_sym_68
  rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, a, a2]

theorem eq_of_complex_lem_1105 (Z : aux_sym_3583 D.n ℂ) : D₁.e2 (matrixComplexDef_75 ι *ᵥ Z) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * D.e2 Z := by
  have a := (eq_of_ring_hom_lem_364 h (Rat.castHom ℂ) Z).symm
  have a2 := eq_of_matrix_complex_lem_214 a
  unfold AuxStruct54.e2
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, a,
    Matrix.smul_mul, Matrix.mul_smul, a2]

abbrev complexDef_206 (D : AuxStruct54) (y₁ y : aux_sym_3583 D.n ℝ) : aux_sym_5046 D.n ℂ := D.pm y * D.pm y₁ + (1 - D.pm y) * (1 - D.pm y₁)

theorem aux_eq_lem_3030 (y₁ y : aux_sym_3583 D.n ℝ) : complexDef_206 D₁ (aux_sym_816 ι y₁) (aux_sym_816 ι y) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * complexDef_206 D y₁ y := by
  have p := aux_eq_lem_12195 h y
  have p₁ := aux_eq_lem_12195 h y₁
  have q : (1 - D₁.pm (aux_sym_816 ι y)) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * (1 - D.pm y) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p]
  have q₁ : (1 - D₁.pm (aux_sym_816 ι y₁)) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * (1 - D.pm y₁) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p₁]
  simp only [complexDef_206]
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, p₁, ← Matrix.mul_assoc, p, Matrix.mul_assoc,
    Matrix.mul_assoc (1 - _), q₁, ← Matrix.mul_assoc (1 - D₁.pm (aux_sym_816 ι y)) (matrixComplexDef_75 ι), q]
  simp only [Matrix.mul_assoc]

theorem eq_of_matrix_det_lem_90 (inj : Function.Injective (matrixComplexDef_75 ι).mulVec) (y₁ y : aux_sym_3583 D.n ℝ)
    (hM : IsUnit (complexDef_206 D₁ (aux_sym_816 ι y₁) (aux_sym_816 ι y)).det) :
    D₁.co (aux_sym_816 ι y₁) (aux_sym_816 ι y) = matrixComplexDef_75 ι *ᵥ D.co y₁ y := by
  have h_step_24407 := aux_eq_lem_3030 h y₁ y
  set M₁ := complexDef_206 D₁ (aux_sym_816 ι y₁) (aux_sym_816 ι y)
  set M := complexDef_206 D y₁ y
  have i₁ : Function.Injective M₁.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hM)
  have iM : Function.Injective M.mulVec := by
    intro u v e
    apply inj; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h_step_24407, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]
  have h_step_19339 : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 iM)
  have key : ∀ w, M₁⁻¹ *ᵥ (matrixComplexDef_75 ι *ᵥ w) = matrixComplexDef_75 ι *ᵥ (M⁻¹ *ᵥ w) := by
    intro w; apply i₁
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec, Matrix.mulVec_mulVec, h_step_24407,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ h_step_19339, Matrix.mul_one]
  have hw : D₁.pm (aux_sym_816 ι y) *ᵥ aux_sym_135 (aux_sym_816 ι y₁) = matrixComplexDef_75 ι *ᵥ (D.pm y *ᵥ aux_sym_135 y₁) := by
    rw [aux_eq_lem_15561, Matrix.mulVec_mulVec, aux_eq_lem_12195 h y, ← Matrix.mulVec_mulVec]
  unfold AuxStruct54.co
  rw [hw, key, Matrix.mulVec_smul]
end

section
variable {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι)
include h

theorem of_complex_lem_745 (β₁ : aux_sym_5046 D₁.n ℂ) (g : aux_sym_5046 D.n ℂ) (hβ : β₁ * matrixComplexDef_75 ι = matrixComplexDef_75 ι * g) (y₀ : aux_sym_3583 D.n ℝ)
    (Z : aux_sym_3583 D.n ℂ) :
    (D₁.aux_sym_68 (aux_sym_816 ι y₀) * β₁ * D₁.e2 (matrixComplexDef_75 ι *ᵥ Z) * D₁.aux_sym_68 (aux_sym_816 ι y₀) + (1 - D₁.aux_sym_68 (aux_sym_816 ι y₀))) * matrixComplexDef_75 ι =
      matrixComplexDef_75 ι * (D.aux_sym_68 y₀ * g * D.e2 Z * D.aux_sym_68 y₀ + (1 - D.aux_sym_68 y₀)) := by
  have p := aux_eq_lem_13517 h y₀
  have e := eq_of_complex_lem_1105 h Z
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, p,
    Matrix.mul_assoc _ (D₁.aux_sym_68 _), p, ← Matrix.mul_assoc, Matrix.mul_assoc _ (D₁.e2 _), e, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ β₁, hβ, ← Matrix.mul_assoc, p]
  simp only [Matrix.mul_assoc]
end

theorem injective_of_matrix_lem_5 {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁} (inj : Function.Injective (matrixComplexDef_75 ι).mulVec) :
    Function.Injective (aux_sym_816 ι : aux_sym_3583 D.n ℝ → aux_sym_3583 D₁.n ℝ) := by
  intro u v e
  have e' : matrixComplexDef_75 ι *ᵥ aux_sym_135 u = matrixComplexDef_75 ι *ᵥ aux_sym_135 v := by rw [← aux_eq_lem_15561, ← aux_eq_lem_15561, e]
  have := inj e'
  funext i
  exact Complex.ofReal_injective (congrFun this i)

section
variable {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁}
variable (h : ∀ x, ι * ad D.L ℚ x = ad D₁.L ℚ (ι *ᵥ x) * ι) (inj : Function.Injective (matrixComplexDef_75 ι).mulVec)
  (hX : ∀ y ∈ D.X, aux_sym_816 ι y ∈ D₁.X) (hy : D₁.y₀ = aux_sym_816 ι D.y₀) (hinj : Set.InjOn (D₁.co D₁.y₀) D₁.X)
include h inj hX hy hinj

theorem aux_eq_lem_4810 {y : aux_sym_3583 D.n ℝ} (h_step_44705 : y ∈ D.X) : D₁.co D₁.y₀ (aux_sym_816 ι y) = matrixComplexDef_75 ι *ᵥ D.co D.y₀ y := by
  have m0 : D₁.y₀ ∈ D₁.X := show D₁.y₀ ∈ connectedComponentIn (aux_sym_8060 D₁.L) D₁.y₀ from mem_connectedComponentIn D₁.mem
  by_cases hM : IsUnit (complexDef_206 D₁ (aux_sym_816 ι D.y₀) (aux_sym_816 ι y)).det
  · rw [hy]; exact eq_of_matrix_det_lem_90 h inj _ _ hM
  · have z : D₁.co D₁.y₀ (aux_sym_816 ι y) = D₁.co D₁.y₀ D₁.y₀ := by
      rw [aux_eq_zero_lem_1028, hy]; unfold AuxStruct54.co; rw [Matrix.nonsing_inv_apply_not_isUnit _ hM]; simp
    have e := hinj (hX y h_step_44705) m0 z
    rw [hy] at e
    have := injective_of_matrix_lem_5 inj e
    subst this
    rw [hy, aux_eq_zero_lem_1028, aux_eq_zero_lem_1028, Matrix.mulVec_zero]

theorem mem_of_complex_lem_45 {f : aux_sym_3583 D₁.n ℝ → ℂ} (hf : f ∈ D₁.aux_sym_4913) : (fun y => f (aux_sym_816 ι y)) ∈ D.aux_sym_4913 := by
  obtain ⟨⟨φ, hφ, hfe⟩, C, k, hC⟩ := hf
  refine ⟨⟨fun z => φ (matrixComplexDef_75 ι *ᵥ z), ?_, ?_⟩, ?_⟩
  · have lin : Differentiable ℂ (fun z : aux_sym_3583 D.n ℂ => matrixComplexDef_75 ι *ᵥ z) := by
      have : (fun z : aux_sym_3583 D.n ℂ => matrixComplexDef_75 ι *ᵥ z) =
          ⇑(LinearMap.toContinuousLinearMap (Matrix.mulVecLin (matrixComplexDef_75 ι))) := by
        funext z; simp
      rw [this]; exact ContinuousLinearMap.differentiable _
    refine hφ.comp lin.differentiableOn ?_
    rintro _ ⟨y, h_step_44705, rfl⟩
    exact ⟨aux_sym_816 ι y, hX y h_step_44705, aux_eq_lem_4810 h inj hX hy hinj h_step_44705⟩
  · intro y h_step_44705
    show f (aux_sym_816 ι y) = φ (matrixComplexDef_75 ι *ᵥ D.co D.y₀ y)
    rw [hfe _ (hX y h_step_44705), aux_eq_lem_4810 h inj hX hy hinj h_step_44705]
  · set L := LinearMap.toContinuousLinearMap (Matrix.mulVecLin (ι.map (Rat.cast : ℚ → ℝ)))
    have hL : ∀ y, aux_sym_816 ι y = L y := by intro y; simp [L, aux_sym_816]
    refine ⟨max C 0 * (1 + ‖L‖) ^ k, k, fun y h_step_44705 => ?_⟩
    have b : 1 + ‖aux_sym_816 ι y‖ ≤ (1 + ‖L‖) * (1 + ‖y‖) := by
      rw [hL]; nlinarith [L.le_opNorm y, norm_nonneg y, norm_nonneg L]
    calc ‖f (aux_sym_816 ι y)‖ ≤ C * (1 + ‖aux_sym_816 ι y‖) ^ k := hC _ (hX y h_step_44705)
      _ ≤ max C 0 * (1 + ‖aux_sym_816 ι y‖) ^ k := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 0 * ((1 + ‖L‖) * (1 + ‖y‖)) ^ k := by gcongr
      _ = max C 0 * (1 + ‖L‖) ^ k * (1 + ‖y‖) ^ k := by rw [mul_pow]; ring
end

theorem matrix_injective_lem_23 {m n : ℕ} (ι : Matrix (Fin m) (Fin n) ℚ) (hr : ι.rank = n) :
    Function.Injective (matrixComplexDef_75 ι).mulVec := by
  have iq : Function.Injective ι.mulVec := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin ι)
    rw [← Matrix.rank, hr, Module.finrank_fin_fun] at h1
    have h0 : LinearMap.ker (Matrix.mulVecLin ι) = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
    exact LinearMap.ker_eq_bot.1 h0
  have G : IsUnit (ιᵀ * ι).det := by
    have h_step_49723 : Function.Injective (ιᵀ * ι).mulVec := by
      intro a b hab
      have hz : ι *ᵥ (a - b) = 0 := by
        have h0 : (ιᵀ * ι) *ᵥ (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
        have h1 : (a - b) ⬝ᵥ ((ιᵀ * ι) *ᵥ (a - b)) = (ι *ᵥ (a - b)) ⬝ᵥ (ι *ᵥ (a - b)) := by
          rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        rw [h0, dotProduct_zero] at h1
        exact dotProduct_self_eq_zero.1 h1.symm
      exact sub_eq_zero.1 (iq (by rw [hz, Matrix.mulVec_zero]))
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 h_step_49723)
  have Gc : IsUnit ((matrixComplexDef_75 ι)ᵀ * matrixComplexDef_75 ι).det := by
    have : (matrixComplexDef_75 ι)ᵀ * matrixComplexDef_75 ι = (ιᵀ * ι).map (Rat.castHom ℂ) := by
      rw [Matrix.map_mul, Matrix.transpose_map]
    rw [this]
    have hd := RingHom.map_det (Rat.castHom ℂ) (ιᵀ * ι)
    rw [RingHom.mapMatrix_apply] at hd
    rw [← hd]; exact G.map _
  have h_step_34496 := Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 Gc)
  intro u v e
  apply h_step_34496
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, e]

theorem aux_mem_lem_1194 (D : AuxStruct54) : D.y₀ ∈ D.X :=
  show D.y₀ ∈ connectedComponentIn (aux_sym_8060 D.L) D.y₀ from mem_connectedComponentIn D.mem

theorem aux_lem_5894 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) (D : AuxStruct54) : Set.InjOn (D.co D.y₀) D.X := by
  obtain ⟨-, -, aux_sym_8282⟩ := coe D D.y₀ (aux_mem_lem_1194 D)
  have hb := (hc D.n D.L D.y₀ D.mem).1
  intro y hy y' hy' e
  obtain ⟨b, hb1, rfl⟩ := hb.surjOn hy
  obtain ⟨b', h_step_27555, rfl⟩ := hb.surjOn hy'
  rw [(aux_sym_8282 b hb1).1, (aux_sym_8282 b' h_step_27555).1] at e
  have : b = b' := by
    funext i
    have := congrArg (fun v => (v i).re) e
    simpa [Lie.aux_sym_6817, aux_sym_135] using this
  rw [this]

def auxDef_9739 (D : AuxStruct54) (y₁ : aux_sym_3583 D.n ℝ) (m : y₁ ∈ D.X) : AuxStruct54 := ⟨D.n, D.L, y₁, connectedComponentIn_subset _ _ m⟩

theorem aux_eq_lem_7414 (D : AuxStruct54) (y₁ : aux_sym_3583 D.n ℝ) (m : y₁ ∈ D.X) : (auxDef_9739 D y₁ m).X = D.X :=
  (connectedComponentIn_eq m).symm

theorem aux_eq_lem_10349 (D : AuxStruct54) (y₁ : aux_sym_3583 D.n ℝ) (m : y₁ ∈ D.X) (M : ℕ) : (auxDef_9739 D y₁ m).aux_sym_5807 M = D.aux_sym_5807 M := by
  have e : aux_sym_94 (auxDef_9739 D y₁ m).L (auxDef_9739 D y₁ m).y₀ = aux_sym_94 D.L D.y₀ := aux_eq_lem_7414 D y₁ m
  simp only [AuxStruct54.aux_sym_5807, auxDef_4889]
  rw [e]
  rfl

def subgroupComplexDef_5 : Prop := ∀ (D : AuxStruct54) (y₁ : aux_sym_3583 D.n ℝ) (m : y₁ ∈ D.X), ∃ j : aux_sym_3583 D.n ℝ → ℂ, (∀ y ∈ D.X, j y ≠ 0) ∧
  ∀ Γ : Subgroup (aux_sym_5527 D.n), Γ ≤ D.aux_sym_5807 3 → ∀ k, ∀ f ∈ aux_sym_98 D Γ k, (fun y => j y ^ k * f y) ∈ aux_sym_98 (auxDef_9739 D y₁ m) Γ k

def complexDef_308 : Prop := ∀ D D₁ (ι : aux_sym_3340 D D₁) N X, auxDef_194 D → auxDef_194 D₁ → aux_sym_8415 D D₁ ι N X → D₁.y₀ = aux_sym_816 ι D.y₀ →
  ∃ e : ℕ, 0 < e ∧ e ≤ D₁.n ∧ ∀ (β : aux_sym_5527 D₁.n) (γ : aux_sym_5527 D.n), β ∈ D₁.aux_sym_5807 3 → γ ∈ D.aux_sym_5807 3 → ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι →
    ∀ y ∈ D.X, D₁.aux_sym_9256 (β.1.map (Int.cast : ℤ → ℂ)) (aux_sym_816 ι y) = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e

theorem aux_eq_lem_5023 {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁} {γ : aux_sym_5527 D.n} {β : aux_sym_5527 D₁.n} (e : ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι)
    (y : aux_sym_3583 D.n ℝ) : aux_sym_816 ι (aux_sym_47 γ y) = aux_sym_47 β (aux_sym_816 ι y) := by
  have e' : (ι * aux_sym_3395 γ.1).map (Rat.castHom ℝ) = (aux_sym_3395 β.1 * ι).map (Rat.castHom ℝ) := by rw [e]
  rw [Matrix.map_mul, Matrix.map_mul] at e'
  have aux_sym_7014 : (aux_sym_3395 γ.1).map (Rat.castHom ℝ) = γ.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [aux_sym_7836.aux_sym_3395]
  have aux_sym_619 : (aux_sym_3395 β.1).map (Rat.castHom ℝ) = β.1.map (Int.cast : ℤ → ℝ) := by
    ext a b; simp [aux_sym_7836.aux_sym_3395]
  rw [aux_sym_7014, aux_sym_619, Rat.coe_castHom] at e'
  simp only [aux_sym_816, aux_sym_47, Matrix.mulVec_mulVec, e']

theorem mem_of_subgroup_complex_lem_2 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) {D D₁ : AuxStruct54} {ι : aux_sym_3340 D D₁} {N X : ℕ} (hB : aux_sym_8415 D D₁ ι N X)
    (hy : D₁.y₀ = aux_sym_816 ι D.y₀) {e : ℕ}
    (hd : ∀ (β : aux_sym_5527 D₁.n) (γ : aux_sym_5527 D.n), β ∈ D₁.aux_sym_5807 3 → γ ∈ D.aux_sym_5807 3 → ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι →
      ∀ y ∈ D.X, D₁.aux_sym_9256 (β.1.map (Int.cast : ℤ → ℂ)) (aux_sym_816 ι y) = D.aux_sym_9256 (γ.1.map (Int.cast : ℤ → ℂ)) y ^ e)
    (Γ : Subgroup (aux_sym_5527 D.n)) (hΓ : Γ ≤ D.aux_sym_5807 3) (Γ₁ : Subgroup (aux_sym_5527 D₁.n)) (h_step_29188 : Γ₁ ≤ D₁.aux_sym_5807 3)
    (hc' : ∀ γ ∈ Γ, ∃ β ∈ Γ₁, ι * aux_sym_3395 γ.1 = aux_sym_3395 β.1 * ι) (k : ℕ) (g : aux_sym_3583 D₁.n ℝ → ℂ) (hg : g ∈ aux_sym_98 D₁ Γ₁ k) :
    (fun y => g (aux_sym_816 ι y)) ∈ aux_sym_98 D Γ (e * k) := by
  obtain ⟨-, hr, h, hX, -⟩ := hB
  have inj := matrix_injective_lem_23 ι hr
  refine ⟨mem_of_complex_lem_45 h inj hX hy (aux_lem_5894 hc coe D₁) hg.1, fun γ hγ y h_step_44705 => ?_⟩
  obtain ⟨β, hβ, eβ⟩ := hc' γ hγ
  show g (aux_sym_816 ι (aux_sym_47 γ y)) = _ * g (aux_sym_816 ι y)
  rw [aux_eq_lem_5023 eβ, hg.2 β hβ _ (hX y h_step_44705), hd β γ (h_step_29188 hβ) (hΓ hγ) eβ y h_step_44705, ← pow_mul]

theorem aux_lem_31912 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) (mv : subgroupComplexDef_5) (dt : complexDef_308) : complexDef_209 := by
  intro D D₁ ι N X h_step_31792 h_step_16470 hB
  have m : aux_sym_816 ι D.y₀ ∈ D₁.X := hB.2.2.2.1 _ (aux_mem_lem_1194 D)
  obtain ⟨j₁, h_step_16688, hj₁⟩ := mv D₁ _ m
  have hX' := aux_eq_lem_7414 D₁ _ m
  have hB' : aux_sym_8415 D (auxDef_9739 D₁ _ m) ι N X := by
    obtain ⟨a, b, c, d, e, f⟩ := hB
    exact ⟨a, b, c, fun y hy => hX' ▸ d y hy, e, f⟩
  have h_step_37484 : auxDef_194 (auxDef_9739 D₁ _ m) := by
    refine ⟨fun h0 => h_step_31792.1 (injective_of_matrix_lem_5 (matrix_injective_lem_23 ι hB.2.1) ?_), h_step_16470.2⟩
    have : aux_sym_816 ι (0 : aux_sym_3583 D.n ℝ) = 0 := by simp [aux_sym_816]
    rw [this]; exact h0
  obtain ⟨e, e0, en, aux_sym_6395⟩ := dt D (auxDef_9739 D₁ _ m) ι N X h_step_31792 h_step_37484 hB' rfl
  refine ⟨e, fun y => j₁ (aux_sym_816 ι y), e0, en, fun y hy => h_step_16688 _ (hB.2.2.2.1 y hy), ?_⟩
  intro Γ hΓ Γ₁ h_step_29188 hc' k f hf
  have hf' := hj₁ Γ₁ h_step_29188 k f hf
  have h_step_22972 : Γ₁ ≤ (auxDef_9739 D₁ _ m).aux_sym_5807 3 := by rw [aux_eq_lem_10349]; exact h_step_29188
  exact mem_of_subgroup_complex_lem_2 hc coe hB' rfl aux_sym_6395 Γ hΓ Γ₁ h_step_22972 hc' k _ hf'

def matrixLinearMapSumDef_4 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ) :
    (Fin e → Fin n → ℚ) →ₗ[ℚ] (Fin n₁ → ℚ) :=
  ∑ a, (Matrix.mulVecLin (ω a * ι)).comp (LinearMap.proj a)

theorem sum_eq_of_matrix_lem_72 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (v : Fin e → Fin n → ℚ) : matrixLinearMapSumDef_4 ι ω v = ∑ a, (ω a * ι) *ᵥ v a := by
  simp [matrixLinearMapSumDef_4]

theorem matrix_eq_of_submodule_lem_3 {n n₁ : ℕ} (L : MatrixSumStruct n) (L₁ : MatrixSumStruct n₁) (ι : Matrix (Fin n₁) (Fin n) ℚ) (hn : 0 < n)
    (h : ∀ x, ι * ad L ℚ x = ad L₁ ℚ (ι *ᵥ x) * ι)
    (aux_sym_10448 : ∀ U : Submodule ℚ (Fin n → ℚ), (∀ x, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) → U = ⊥ ∨ U = ⊤)
    (sp : ⊤ ≤ Submodule.span ℚ {v | ∃ (ω : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω * ad L₁ ℚ z = ad L₁ ℚ z * ω) ∧ v = ω *ᵥ ι *ᵥ x}) :
    ∃ (e : ℕ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ), (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧
      Function.Bijective (matrixLinearMapSumDef_4 ι ω) := by
  classical
  let P : ℕ → Prop := fun e => ∃ ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ,
    (∀ a z, ω a * ad L₁ ℚ z = ad L₁ ℚ z * ω a) ∧ Function.Injective (matrixLinearMapSumDef_4 ι ω)
  have bound : ∀ e, P e → e ≤ n₁ := by
    rintro e ⟨ω, -, hi⟩
    have := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi_fintype] at this
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    nlinarith
  have P0 : P 0 := ⟨Fin.elim0, fun a => Fin.elim0 a, fun u v _ => funext fun a => Fin.elim0 a⟩
  set e₀ := Nat.findGreatest P n₁ with he₀
  have aux_sym_1315 : P e₀ := Nat.findGreatest_spec (P := P) (Nat.zero_le n₁) P0
  obtain ⟨ω, hω, hi⟩ := aux_sym_1315
  refine ⟨e₀, ω, hω, hi, ?_⟩
  rw [← LinearMap.range_eq_top]
  by_contra hR
  set R := LinearMap.range (matrixLinearMapSumDef_4 ι ω)
  have aux_sym_8248 : ∀ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ), (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') → ∀ x w,
      ad L₁ ℚ (ι *ᵥ x) *ᵥ ((ω' * ι) *ᵥ w) = (ω' * ι) *ᵥ (ad L ℚ x *ᵥ w) := by
    intro ω' hc x w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, Matrix.mul_assoc, h]
  have h_step_10809 : ∀ x, ∀ r ∈ R, ad L₁ ℚ (ι *ᵥ x) *ᵥ r ∈ R := by
    rintro x _ ⟨v, rfl⟩
    refine ⟨fun a => ad L ℚ x *ᵥ v a, ?_⟩
    rw [sum_eq_of_matrix_lem_72, sum_eq_of_matrix_lem_72, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun a _ => (aux_sym_8248 (ω a) (hω a) x (v a)).symm
  obtain ⟨ω', x₀, hc', hx₀⟩ : ∃ (ω' : Matrix (Fin n₁) (Fin n₁) ℚ) (x : Fin n → ℚ),
      (∀ z, ω' * ad L₁ ℚ z = ad L₁ ℚ z * ω') ∧ (ω' * ι) *ᵥ x ∉ R := by
    by_contra hno
    push_neg at hno
    apply hR
    refine eq_top_iff.2 (le_trans sp (Submodule.span_le.2 ?_))
    rintro _ ⟨ω', x, hc, rfl⟩
    have := hno ω' x hc
    rwa [Matrix.mulVec_mulVec] at *
  set K := Submodule.comap (Matrix.mulVecLin (ω' * ι)) R
  have hK : K = ⊥ ∨ K = ⊤ := aux_sym_10448 K fun x y hy => by
    show (ω' * ι) *ᵥ (ad L ℚ x *ᵥ y) ∈ R
    rw [← aux_sym_8248 ω' hc' x y]; exact h_step_10809 x _ hy
  have K0 : K = ⊥ := hK.resolve_right fun ht => hx₀ (show x₀ ∈ K by rw [ht]; trivial)
  have aux_sym_918 : P (e₀ + 1) := by
    refine ⟨Fin.snoc ω ω', fun a => Fin.lastCases (by simpa using hc') (fun i => by simpa using hω i) a, ?_⟩
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v aux_sym_6589
    rw [sum_eq_of_matrix_lem_72, Fin.sum_univ_castSucc] at aux_sym_6589
    simp only [Fin.snoc_castSucc, Fin.snoc_last] at aux_sym_6589
    have hl : v (Fin.last e₀) ∈ K := by
      show (ω' * ι) *ᵥ v (Fin.last e₀) ∈ R
      have : (ω' * ι) *ᵥ v (Fin.last e₀) = matrixLinearMapSumDef_4 ι ω (fun a : Fin e₀ => -v a.castSucc) := by
        rw [sum_eq_of_matrix_lem_72]
        simp only [Matrix.mulVec_neg, Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right aux_sym_6589
      rw [this]; exact LinearMap.mem_range_self _ _
    rw [K0, Submodule.mem_bot] at hl
    rw [hl, Matrix.mulVec_zero, add_zero] at aux_sym_6589
    have hc0 : (fun a : Fin e₀ => v a.castSucc) = 0 := hi (by rw [map_zero, sum_eq_of_matrix_lem_72]; exact aux_sym_6589)
    funext a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · exact hl
    · exact congrFun hc0 i
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self e₀) (bound _ aux_sym_918) aux_sym_918

theorem matrix_of_complex_lem_3 {n n₁ e : ℕ} (W : Fin e → Matrix (Fin n₁) (Fin n) ℂ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : ∀ a, A₁ * W a = W a * A) :
    A₁ * Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) =
      Matrix.of (fun r (t : Fin n × Fin e) => W t.2 r t.1) * Matrix.blockDiagonal (fun _ => A) := by
  classical
  ext r ⟨i, a⟩
  refine (congrFun (congrFun (hA a) r) i).trans (Eq.trans ?_ (Matrix.mul_apply (M := Matrix.of fun r (t : Fin n × Fin e) => W t.2 r t.1)).symm)
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]

theorem eq_of_matrix_lem_730 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixLinearMapSumDef_4 ι ω)) : e * n = n₁ := by
  have aux_sym_4613 := LinearEquiv.finrank_eq (LinearEquiv.ofBijective (matrixLinearMapSumDef_4 ι ω) hb)
  rw [Module.finrank_pi_fintype] at aux_sym_4613
  simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at aux_sym_4613
  exact aux_sym_4613

theorem det_eq_of_matrix_complex_lem_26 {n n₁ e : ℕ} (ι : Matrix (Fin n₁) (Fin n) ℚ) (ω : Fin e → Matrix (Fin n₁) (Fin n₁) ℚ)
    (hb : Function.Bijective (matrixLinearMapSumDef_4 ι ω)) (A₁ : Matrix (Fin n₁) (Fin n₁) ℂ) (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ a, A₁ * (ω a * ι).map (Rat.castHom ℂ) = (ω a * ι).map (Rat.castHom ℂ) * A) : A₁.det = A.det ^ e := by
  classical
  let W : Fin e → Matrix (Fin n₁) (Fin n) ℂ := fun a => (ω a * ι).map (Rat.castHom ℂ)
  let aux_sym_3623 : Matrix (Fin n₁) (Fin n × Fin e) ℚ := Matrix.of fun r t => (ω t.2 * ι) r t.1
  have hP : ∀ w, aux_sym_3623 *ᵥ w = matrixLinearMapSumDef_4 ι ω (fun a i => w (i, a)) := by
    intro w; ext r
    rw [sum_eq_of_matrix_lem_72, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, aux_sym_3623, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have card : Fintype.card (Fin n × Fin e) = Fintype.card (Fin n₁) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, mul_comm]
    exact eq_of_matrix_lem_730 ι ω hb
  let σ : Fin n × Fin e ≃ Fin n₁ := Fintype.equivOfCardEq card
  let Q : Matrix (Fin n₁) (Fin n₁) ℚ := aux_sym_3623.submatrix id σ.symm
  have aux_sym_6111 : Function.Injective Q.mulVec := by
    intro u v huv
    have hQ : ∀ u, Q *ᵥ u = aux_sym_3623 *ᵥ (u ∘ σ) := by
      intro u; ext r
      simp only [Matrix.mulVec, dotProduct, Q, Matrix.submatrix_apply, id, Function.comp]
      rw [← Equiv.sum_comp σ]
      simp only [Equiv.symm_apply_apply]
    rw [hQ, hQ, hP, hP] at huv
    have := hb.1 huv
    funext s
    have := congrFun (congrFun this (σ.symm s).2) (σ.symm s).1
    simpa using this
  have aux_sym_10281 : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.mulVec_injective_iff_isUnit.1 aux_sym_6111)
  let aux_sym_8100 : Matrix (Fin n₁) (Fin n × Fin e) ℂ := Matrix.of fun r t => W t.2 r t.1
  let aux_sym_10117 : Matrix (Fin n × Fin e) (Fin n × Fin e) ℂ := Matrix.blockDiagonal fun _ => A
  have key : A₁ * aux_sym_8100 = aux_sym_8100 * aux_sym_10117 := matrix_of_complex_lem_3 W A₁ A hA
  have aux_sym_9943 : aux_sym_8100.submatrix id σ.symm = Q.map (Rat.castHom ℂ) := by
    ext r s; simp [aux_sym_8100, W, Q, aux_sym_3623]
  have aux_sym_5555 : A₁ * aux_sym_8100.submatrix id σ.symm = aux_sym_8100.submatrix id σ.symm * aux_sym_10117.submatrix σ.symm σ.symm := by
    calc A₁ * aux_sym_8100.submatrix id σ.symm = (A₁ * aux_sym_8100).submatrix id σ.symm := by
          rw [Matrix.submatrix_mul A₁ aux_sym_8100 id id σ.symm Function.bijective_id, Matrix.submatrix_id_id]
      _ = (aux_sym_8100 * aux_sym_10117).submatrix id σ.symm := by rw [key]
      _ = _ := Matrix.submatrix_mul aux_sym_8100 aux_sym_10117 id σ.symm σ.symm σ.symm.bijective
  have h_step_42905 : (aux_sym_8100.submatrix id σ.symm).det ≠ 0 := by
    have hd := RingHom.map_det (Rat.castHom ℂ) Q
    rw [RingHom.mapMatrix_apply] at hd
    rw [aux_sym_9943, ← hd]
    exact (aux_sym_10281.map (Rat.castHom ℂ)).ne_zero
  have := congrArg Matrix.det aux_sym_5555
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, mul_comm] at this
  exact mul_left_cancel₀ h_step_42905 this

theorem complex_eq_of_matrix_lem_97 {m : ℕ} (L : MatrixSumStruct m) (ω : Matrix (Fin m) (Fin m) ℚ) (hc : ∀ z, ω * ad L ℚ z = ad L ℚ z * ω)
    (W : aux_sym_3583 m ℂ) : ω.map (Rat.castHom ℂ) * ad L ℂ W = ad L ℂ W * ω.map (Rat.castHom ℂ) := by
  have base : ∀ i, ω.map (Rat.castHom ℂ) * ad L ℂ (Pi.single i 1) = ad L ℂ (Pi.single i 1) * ω.map (Rat.castHom ℂ) := by
    intro i
    have e := congrArg (fun A => A.map (Rat.castHom ℂ)) (hc (Pi.single i 1))
    simp only [Matrix.map_mul, eq_of_ring_hom_lem_114] at e
    have s1 : (fun j => (Rat.castHom ℂ) ((Pi.single i (1 : ℚ) : aux_sym_3583 m ℚ) j)) = (Pi.single i 1 : aux_sym_3583 m ℂ) := by
      ext j; by_cases hj : j = i <;> simp [Pi.single_apply, hj]
    rw [s1] at e
    exact e
  rw [aux_sym_1019 L W, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, base]

def auxDef_6537 : Prop := ∀ D₁ : AuxStruct54, auxDef_194 D₁ → ∀ β ∈ D₁.aux_sym_5807 3, ∀ ω : aux_sym_5046 D₁.n ℚ,
  (∀ z, ω * ad D₁.L ℚ z = ad D₁.L ℚ z * ω) → aux_sym_3395 β.1 * ω = ω * aux_sym_3395 β.1

theorem aux_lem_27602 (hc : Lie.aux_sym_8163) (coe : Lie.AuxNs2224) (aux_sym_2757 : auxDef_6537) : complexDef_308 := by
  intro D D₁ ι N X h_step_31792 h_step_16470 hB hy
  obtain ⟨-, hr, h, hX, -, sp⟩ := hB
  have inj := matrix_injective_lem_23 ι hr
  have hinj := aux_lem_5894 hc coe D₁
  have pos : ∀ E : AuxStruct54, auxDef_194 E → 0 < E.n := by
    intro E aux_sym_4639
    by_contra h0
    apply aux_sym_4639.1
    funext i
    exact absurd i.2 (by omega)
  obtain ⟨e, ω, hω, hb⟩ := matrix_eq_of_submodule_lem_3 D.L D₁.L ι (pos D h_step_31792) h h_step_31792.2 sp
  have hcard := eq_of_matrix_lem_730 ι ω hb
  have n0 := pos D h_step_31792
  have n1 := pos D₁ h_step_16470
  refine ⟨e, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos e with h0 | h0
    · rw [h0, zero_mul] at hcard; omega
    · exact h0
  · rw [← hcard]; exact Nat.le_mul_of_pos_right e n0
  intro β γ hβ hγ eβ y h_step_44705
  have h_step_54648 : β.1.map (Int.cast : ℤ → ℂ) * matrixComplexDef_75 ι = matrixComplexDef_75 ι * γ.1.map (Int.cast : ℤ → ℂ) := by
    have e' : (ι * aux_sym_3395 γ.1).map (Rat.castHom ℂ) = (aux_sym_3395 β.1 * ι).map (Rat.castHom ℂ) := by rw [eβ]
    rw [Matrix.map_mul, Matrix.map_mul] at e'
    have aux_sym_7014 : (aux_sym_3395 γ.1).map (Rat.castHom ℂ) = γ.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [aux_sym_7836.aux_sym_3395]
    have aux_sym_619 : (aux_sym_3395 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [aux_sym_7836.aux_sym_3395]
    rw [aux_sym_7014, aux_sym_619] at e'
    exact e'.symm
  unfold AuxStruct54.aux_sym_9256
  rw [aux_eq_lem_4810 h inj hX hy hinj h_step_44705, hy]
  apply det_eq_of_matrix_complex_lem_26 ι ω hb
  intro a
  set A₁ := D₁.aux_sym_68 (aux_sym_816 ι D.y₀) * β.1.map (Int.cast : ℤ → ℂ) * D₁.e2 (matrixComplexDef_75 ι *ᵥ D.co D.y₀ y) * D₁.aux_sym_68 (aux_sym_816 ι D.y₀) +
    (1 - D₁.aux_sym_68 (aux_sym_816 ι D.y₀))
  have aux_sym_4323 : ∀ W : aux_sym_3583 D₁.n ℂ, Commute ((ω a).map (Rat.castHom ℂ)) (ad D₁.L ℂ W) := fun W => complex_eq_of_matrix_lem_97 D₁.L (ω a) (hω a) W
  have aux_sym_7045 : ∀ w, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.aux_sym_68 w) := by
    intro w; unfold AuxStruct54.aux_sym_68 AuxStruct54.aux_sym_905
    exact (((aux_sym_4323 _).smul_right I).add_right ((aux_sym_4323 _).pow_right 2)).smul_right _ |>.neg_right
  have h_step_41612 : ∀ W, Commute ((ω a).map (Rat.castHom ℂ)) (D₁.e2 W) := by
    intro W; unfold AuxStruct54.e2
    exact ((Commute.one_right _).add_right (aux_sym_4323 W)).add_right (((aux_sym_4323 W).pow_right 2).smul_right _)
  have cβ : Commute ((ω a).map (Rat.castHom ℂ)) (β.1.map (Int.cast : ℤ → ℂ)) := by
    have e1 := congrArg (fun A => A.map (Rat.castHom ℂ)) (aux_sym_2757 D₁ h_step_16470 β hβ (ω a) (hω a))
    simp only [Matrix.map_mul] at e1
    have aux_sym_619 : (aux_sym_3395 β.1).map (Rat.castHom ℂ) = β.1.map (Int.cast : ℤ → ℂ) := by ext a b; simp [aux_sym_7836.aux_sym_3395]
    rw [aux_sym_619] at e1
    exact e1.symm
  have aux_sym_10311 : Commute ((ω a).map (Rat.castHom ℂ)) A₁ :=
    ((((aux_sym_7045 _).mul_right cβ).mul_right (h_step_41612 _)).mul_right (aux_sym_7045 _)).add_right ((Commute.one_right _).sub_right (aux_sym_7045 _))
  have hj := of_complex_lem_745 h (β.1.map (Int.cast : ℤ → ℂ)) (γ.1.map (Int.cast : ℤ → ℂ)) h_step_54648 D.y₀ (D.co D.y₀ y)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, ← aux_sym_10311.eq, Matrix.mul_assoc, hj]
  exact (Matrix.mul_assoc _ _ _).symm

end aux_sym_6671.aux_sym_2639
