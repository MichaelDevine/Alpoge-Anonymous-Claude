import Proofs.Matrix.MatrixLinearMapSubgroupIff
import Proofs.NumberField.NumberFieldMatrixFinrank29
import Proofs.Matrix.MatrixRingHomComplex8
import Proofs.Matrix.MatrixRingHomComplex2
import Proofs.Matrix.MatrixDetLinearMap7
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq7
import Proofs.Scheme.SchemeNumberFieldMvpolyIff

namespace AuxNs4304.AuxNs98

open AuxNs2092.K SchemeGaloisNs Matrix CategoryTheory
open scoped ComplexOrder

namespace AuxNs6016

variable {g m : ℕ} {Ω N H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → Fin m → ℂ}

noncomputable def aux_sym_198 (Ω N H : Matrix (Fin g) (Fin g) ℂ) (ϑ : (Fin g → ℂ) → Fin m → ℂ) (i : Fin m)
    (a : V (Fin g)) : ℂ :=
  Complex.exp (-(Real.pi / 2) * aux_sym_2950.T.aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω a)) * ϑ (N *ᵥ aux_sym_5201 Ω a) i

theorem complex_eq_lem_579 (z y : Fin g → ℂ) :
    aux_sym_2950.T.aux_sym_106 ((16 : ℂ) • (Nᴴ * H * N)) z y = 16 * aux_sym_2950.T.aux_sym_106 H (N *ᵥ z) (N *ᵥ y) := by
  simp only [aux_sym_2950.T.aux_sym_106, smul_mulVec, ← mulVec_mulVec, dotProduct_smul, dotProduct_mulVec, star_mulVec, smul_eq_mul]

theorem aux_sym_5811 (h_step_54887 : aux_sym_4990 Ω) (aux_sym_8293 : H.IsHermitian) (diff : Differentiable ℂ ϑ)
    (hs : ∀ a b, (aux_sym_2950.T.aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω b)).im = sym a b) (i : Fin m) : aux_sym_8435 Ω 1 (aux_sym_198 Ω N H ϑ i) := by
  have h_step_38361 : ((16 : ℂ) • (Nᴴ * H * N)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, (isHermitian_conjTranspose_mul_mul N aux_sym_8293).eq, star_ofNat]
  obtain ⟨f, f1, f2⟩ := aux_sym_2950.T.MvpolyMatrixNs57.aux_sym_5811 h_step_54887 h_step_38361 fun a b => by
    rw [complex_eq_lem_579, Complex.mul_im, hs]
    norm_num
  refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ (N *ᵥ z) i,
    ((f1.const_mul _).cexp).mul ((differentiable_pi.1 diff i).comp
      (LinearMap.toContinuousLinearMap (mulVecLin N)).differentiable), fun a => ?_⟩
  simp only [aux_sym_198, f2, complex_eq_lem_579, ex, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring_nf

theorem aux_lem_422 {Λ : AddSubgroup (Fin g → ℂ)} (aux_sym_6746 : aux_sym_2950.T.aux_sym_3548 Λ H ϑ)
    (hs : ∀ a b, (aux_sym_2950.T.aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω b)).im = sym a b) {l : V (Fin g)}
    (hl : N *ᵥ aux_sym_5201 Ω l ∈ Λ) : ∃ χ : ℂ, ∀ i, aux_sym_79 1 l (aux_sym_198 Ω N H ϑ i) = χ • aux_sym_198 Ω N H ϑ i := by
  obtain ⟨χ, -, h⟩ := aux_sym_6746.aux_sym_5201 _ hl
  refine ⟨χ, fun i => funext fun a => ?_⟩
  set x := N *ᵥ aux_sym_5201 Ω a
  set y := N *ᵥ aux_sym_5201 Ω l
  have hs' : (aux_sym_2950.T.aux_sym_106 H x y).im = sym a l := hs a l
  have e : N *ᵥ aux_sym_5201 Ω (a + l) = x + y := by rw [aux_eq_lem_8190, mulVec_add]
  have key : ex (1 * sym l a) * Complex.exp (-(Real.pi / 2) * aux_sym_2950.T.aux_sym_106 H (x + y) (x + y)) *
      Complex.exp (Real.pi * (aux_sym_2950.T.aux_sym_106 H x y + aux_sym_2950.T.aux_sym_106 H y y / 2)) =
        Complex.exp (-(Real.pi / 2) * aux_sym_2950.T.aux_sym_106 H x x) := by
    rw [ex, ← Complex.exp_add, ← Complex.exp_add, aux_sym_2950.T.MvpolyMatrixNs57.eq_of_complex_lem_586, aux_sym_2950.T.MvpolyMatrixNs57.complex_eq_lem_631 aux_sym_6746.aux_sym_8293 x y]
    congr 1
    have c := Complex.sub_conj (aux_sym_2950.T.aux_sym_106 H x y)
    have s : sym l a = -sym a l := by simp only [sym, dotProduct_comm l.1, dotProduct_comm l.2]; ring
    rw [s, ← hs']
    push_cast at c ⊢
    linear_combination (Real.pi / 2 : ℂ) * c
  simp only [aux_sym_79, aux_sym_198, e, h, Pi.smul_apply, smul_eq_mul]
  linear_combination (χ * ϑ x i) * key

end AuxNs6016

theorem aux_sym_4888 : AuxNs6016 := by
  intro K _ A e m c U t u hu
  have hΛ := AuxNs6016.of_complex_lem_70 hu
  obtain ⟨H, ϑ, aux_sym_6746, co⟩ := AuxNs6016.aux_lem_24918 c hu hΛ
  have ne : ϑ ≠ 0 := fun z => by
    obtain ⟨j, -, hj, -⟩ := co 0
    exact hj.ne_zero (by rw [z]; rfl)
  obtain ⟨Ω, N, k, h_step_54887, hN, k₀, ker, exp, hs⟩ :=
    AuxNs6016.matrix_det_ne_zero_lem_18 hΛ (AuxNs6016.aux_lem_105 c hΛ aux_sym_6746 co) (aux_sym_2950.T.aux_sym_3548.aux_sym_233 aux_sym_6746 hΛ ne).2.1
  let cover : V (Fin (dim A)) →+ aux_sym_3628 A (e.comp (algebraMap K aux_sym_4014)) :=
    .mk' (fun a => u (N *ᵥ aux_sym_5201 Ω a)) fun a b => by rw [aux_eq_lem_8190, mulVec_add, map_add]
  exact ⟨k, ⟨{
    Ω := Ω
    linear := N
    cover := cover
    form := AuxNs6016.aux_sym_198 Ω N H ϑ
    aux_sym_5808 := h_step_54887
    det_ne_zero := hN
    ne_zero := k₀
    aux_sym_7629 := fun _ => rfl
    kernel := fun a h => ker a h
    exponent := fun l => exp l
    aux_sym_9165 := fun a => (AuxNs6103.AuxNs2941.aux_sym_372 (co (N *ᵥ aux_sym_5201 Ω a))).2
      ⟨Units.mk0 _ (Complex.exp_ne_zero (-(Real.pi / 2) * aux_sym_2950.T.aux_sym_106 H (N *ᵥ aux_sym_5201 Ω a) (N *ᵥ aux_sym_5201 Ω a))),
        funext fun _ => rfl⟩
    aux_sym_4241 := AuxNs6016.aux_sym_5811 h_step_54887 aux_sym_6746.aux_sym_8293 aux_sym_6746.diff hs
    periodic := fun l h => AuxNs6016.aux_lem_422 aux_sym_6746 hs h }⟩⟩

end AuxNs4304.AuxNs98
