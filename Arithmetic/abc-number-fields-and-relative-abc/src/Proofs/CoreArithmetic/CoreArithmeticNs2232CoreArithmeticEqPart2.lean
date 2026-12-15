import Proofs.CoreArithmetic.CoreArithmeticNs42CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs2232
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E Arithmetic2.E.CoreArithmeticNs42

theorem core_arithmetic_eq_lem_6422 : IsCoreArithmeticEqPred2190 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_1214, h_step_hyp_16690, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -, -, -, -, h_eq_hyp_8244, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T coeff_ne_zero_of_val_lem hβ hT h_step_hyp_24042
  have h_eq_hyp_3928 := h_eq_hyp_8244 S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine h_step_hyp_34918 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_eq_hyp_3928) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' h_exp_le_hyp_114
    obtain ⟨E, hE, rfl⟩ := h_step_hyp_16690 ((P : ℕ) ^ n) Z E' p α γ β χ coeff_ne_zero_of_val_lem hu h_exp_le_hyp_114
    show dist (A.primeDef_126 P y) (S.ζ P _ a) ≤ e
    rw [(S.convex_measure_prop_lem_1608 P hP).wittSubspaceDef_454 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) coeff_ne_zero_of_val_lem hu hE.1 h_step_hyp_24042]
    exact h1 E hE
  · intro h
    refine h_step_hyp_34918 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_eq_hyp_3928) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.primeDef_126 P y) (S.ζ P _ a) ≤ e := h1 _ (h_step_hyp_1214 ((P : ℕ) ^ n) Z E p α γ β χ hE coeff_ne_zero_of_val_lem hu)
    rwa [(S.convex_measure_prop_lem_1608 P hP).wittSubspaceDef_454 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) coeff_ne_zero_of_val_lem hu hE.1 h_step_hyp_24042] at h2

theorem core_arithmetic_eq_lem_6446 : IsCoreArithmeticEqPred2938 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_46282, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_hyp_34918, hAnd, -, -, -, -, h_eq_hyp_8244, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have h_eq_hyp_3928 := h_eq_hyp_8244 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine h_step_hyp_34918 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_eq_hyp_3928) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' h_exp_le_hyp_114
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := h_step_hyp_46282 ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ h_exp_le_hyp_114 hsurj hcomp
  have h_zmod_eq_hyp_14 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [h_zmod_eq_hyp_14] at h2
  show dist (A.primeDef_126 P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end Arithmetic2.E.CoreArithmeticNs42.CombinatoricsGraphNs812.CoreArithmeticNs2232
