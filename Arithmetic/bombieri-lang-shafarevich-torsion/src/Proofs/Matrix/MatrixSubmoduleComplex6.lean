import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixTrace7
import Proofs.Matrix.MatrixDetComplex13
set_option autoImplicit false

noncomputable section
namespace aux_sym_9078
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def AuxNs3223 (𝔩 : Lie g) (w : AuxNs196 g ℝ) : Prop := ∀ A ∈ 𝔩, w * toR A = toR A * w

private lemma AuxNs3223.aux_lem_21089 {𝔩 : Lie g} {w : AuxNs196 g ℝ} (hw : AuxNs3223 𝔩 w) :
    ∀ Y ∈ aux_sym_4713 𝔩, w * Y = Y * w := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem Y hY =>
    obtain ⟨A, hA, rfl⟩ := hY
    exact hw A hA
  | zero => simp
  | add Y Z _ _ hY aux_sym_5944 => rw [mul_add, add_mul, hY, aux_sym_5944]
  | smul c Y _ hY => rw [mul_smul_comm, smul_mul_assoc, hY]

private lemma AuxNs3223.add {𝔩 : Lie g} {v w : AuxNs196 g ℝ} (aux_sym_6589 : AuxNs3223 𝔩 v) (hw : AuxNs3223 𝔩 w) :
    AuxNs3223 𝔩 (v + w) := fun A hA => by rw [add_mul, mul_add, aux_sym_6589 A hA, hw A hA]

private lemma AuxNs3223.aux_sym_191 {𝔩 : Lie g} {w : AuxNs196 g ℝ} (hw : AuxNs3223 𝔩 w) : AuxNs3223 𝔩 (-w) :=
  fun A hA => by rw [neg_mul, mul_neg, hw A hA]

private lemma AuxNs3223.smul {𝔩 : Lie g} {w : AuxNs196 g ℝ} (c : ℝ) (hw : AuxNs3223 𝔩 w) : AuxNs3223 𝔩 (c • w) :=
  fun A hA => by rw [smul_mul_assoc, mul_smul_comm, hw A hA]

private lemma AuxNs3223.aux_decl_39 {𝔩 : Lie g} {τ : aux_sym_3628 g} (hN : aux_sym_5787 𝔩 τ) {w : AuxNs196 g ℝ} (hw : AuxNs3223 𝔩 w) :
    AuxNs3223 𝔩 (aux_sym_822 τ * w - w * aux_sym_822 τ) := by
  intro A hA
  have h := hw.aux_lem_21089 _ (hN.2.2 A hA)
  have hA' := hw A hA
  calc (aux_sym_822 τ * w - w * aux_sym_822 τ) * toR A
      = aux_sym_822 τ * (w * toR A) - w * (aux_sym_822 τ * toR A - toR A * aux_sym_822 τ) - w * toR A * aux_sym_822 τ := by
        simp only [mul_sub, sub_mul, mul_assoc]; abel
    _ = toR A * (aux_sym_822 τ * w - w * aux_sym_822 τ) := by
        rw [h, hA']; simp only [mul_sub, sub_mul, mul_assoc]; abel

private lemma aux_eq_lem_7760 : toR (J (Fin g) ℚ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [toR, Matrix.J, Matrix.one_apply, apply_ite]

private lemma aux_eq_lem_7575 {A : AuxNs196 g ℚ} (hA : aux_sym_2941 A) :
    J (Fin g) ℝ * toR A = -((toR A)ᵀ * J (Fin g) ℝ) := by
  have e : ∀ M : AuxNs196 g ℚ, (Rat.castHom ℝ).mapMatrix M = toR M := fun _ => rfl
  have aux_sym_4369 : toR Aᵀ = (toR A)ᵀ := rfl
  have h := congrArg (Rat.castHom ℝ).mapMatrix hA
  rw [map_add, map_mul, map_mul, map_zero] at h
  simp only [e, aux_eq_lem_7760, aux_sym_4369] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma aux_eq_lem_12981 {A : AuxNs196 g ℚ} (hA : aux_sym_2941 A) :
    toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
  have h2 := aux_eq_lem_7575 hA
  have aux_sym_5952 := J_squared (Fin g) ℝ
  calc toR A * J (Fin g) ℝ = -(J (Fin g) ℝ * J (Fin g) ℝ) * toR A * J (Fin g) ℝ := by
        rw [aux_sym_5952, neg_neg, one_mul]
    _ = -(J (Fin g) ℝ * (J (Fin g) ℝ * toR A) * J (Fin g) ℝ) := by
        simp only [neg_mul, mul_assoc]
    _ = -(J (Fin g) ℝ * (toR A)ᵀ) := by
        rw [h2]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc, aux_sym_5952, mul_one]

private lemma AuxNs3223.aux_decl_76 {𝔩 : Lie g} (aux_sym_2720 : auxDef_7669 𝔩) {z : AuxNs196 g ℝ} (hz : AuxNs3223 𝔩 z) :
    AuxNs3223 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
  intro A hA
  have ha := aux_eq_lem_12981 (aux_sym_2720 A hA)
  have hT : (toR A)ᵀ * zᵀ = zᵀ * (toR A)ᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hz A hA]
  have hb := aux_eq_lem_7575 (aux_sym_2720 A hA)
  calc J (Fin g) ℝ * zᵀ * J (Fin g) ℝ * toR A
      = -(J (Fin g) ℝ * ((toR A)ᵀ * zᵀ) * J (Fin g) ℝ) := by
        rw [hT]; simp only [mul_assoc, hb, mul_neg]
    _ = toR A * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := by
        rw [← mul_assoc (J (Fin g) ℝ) (toR A)ᵀ, ← neg_neg (J (Fin g) ℝ * (toR A)ᵀ), ← ha]
        simp only [mul_assoc, neg_mul, neg_neg]

private lemma aux_eq_lem_3798 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (z : AuxNs196 g ℝ) :
    (aux_sym_9137 τ)⁻¹ * zᵀ * aux_sym_9137 τ = aux_sym_822 τ * (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) * aux_sym_822 τ := by
  have hc := ((aux_lem_18853 g).1 τ hτ).1
  have hω := J_squared (Fin g) ℝ
  have hinv : (aux_sym_9137 τ)⁻¹ = -(aux_sym_822 τ * J (Fin g) ℝ) := by
    apply Matrix.inv_eq_left_inv
    calc -(aux_sym_822 τ * J (Fin g) ℝ) * aux_sym_9137 τ = aux_sym_822 τ * (J (Fin g) ℝ * J (Fin g) ℝ) * aux_sym_822 τ := by
          simp only [aux_sym_9137, neg_mul, mul_neg, neg_neg, mul_assoc]
      _ = 1 := by rw [hω, mul_neg_one, neg_mul, hc, neg_neg]
  rw [hinv]
  simp only [aux_sym_9137, neg_mul, mul_neg, neg_neg, mul_assoc]

private lemma aux_eq_lem_2999 {J u : AuxNs196 g ℝ} (aux_sym_5952 : J * J = -1) :
    J * u * J = (1 / 2 : ℝ) • (-(2 : ℝ) • u - (J * (J * u - u * J) - (J * u - u * J) * J)) := by
  have h1 : J * (J * u) = -u := by rw [← mul_assoc, aux_sym_5952, neg_one_mul]
  have h2 : u * J * J = -u := by rw [mul_assoc, aux_sym_5952, mul_neg_one]
  rw [mul_sub, sub_mul, h1, h2]
  simp only [mul_assoc]
  module

theorem aux_lem_7926 : AuxNs6806 := by
  intro g 𝔩 τ₀ z hN hz
  have hu : AuxNs3223 𝔩 (J (Fin g) ℝ * zᵀ * J (Fin g) ℝ) := AuxNs3223.aux_decl_76 hN.2.1 hz
  set u := J (Fin g) ℝ * zᵀ * J (Fin g) ℝ
  have hJ₀ := ((aux_lem_18853 g).1 τ₀ hN.1).1
  have hD : AuxNs3223 𝔩 (aux_sym_822 τ₀ * u - u * aux_sym_822 τ₀) := hu.aux_decl_39 hN
  have h_step_3639 := hD.aux_decl_39 hN
  refine ⟨fun A hA => ?_, fun τ hτ => ?_⟩
  · rw [aux_eq_lem_3798 hN.1, aux_eq_lem_2999 hJ₀]
    have h := ((hu.smul (-(2 : ℝ))).add h_step_3639.aux_sym_191).smul (1 / 2 : ℝ)
    rw [← sub_eq_add_neg] at h
    exact h A hA
  · obtain ⟨h_step_52148, hL⟩ := hτ
    have aux_sym_5952 := ((aux_lem_18853 g).1 τ h_step_52148).1
    have h_step_30175 : ∀ w, AuxNs3223 𝔩 w → aux_sym_822 τ * w - w * aux_sym_822 τ = aux_sym_822 τ₀ * w - w * aux_sym_822 τ₀ := by
      intro w hw
      have := hw.aux_lem_21089 _ hL
      rw [mul_sub, sub_mul] at this
      rw [← sub_eq_zero]
      calc aux_sym_822 τ * w - w * aux_sym_822 τ - (aux_sym_822 τ₀ * w - w * aux_sym_822 τ₀)
          = -(w * aux_sym_822 τ - w * aux_sym_822 τ₀ - (aux_sym_822 τ * w - aux_sym_822 τ₀ * w)) := by abel
        _ = 0 := by rw [this, sub_self, neg_zero]
    rw [aux_eq_lem_3798 h_step_52148, aux_eq_lem_3798 hN.1, aux_eq_lem_2999 aux_sym_5952, aux_eq_lem_2999 hJ₀, h_step_30175 u hu, h_step_30175 _ hD]

end aux_sym_9078
