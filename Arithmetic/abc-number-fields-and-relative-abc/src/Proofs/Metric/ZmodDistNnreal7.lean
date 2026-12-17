import Proofs.General.AuxLemmas296

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.ZmodDistNs5
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_lem_8324 : auxDef_10342 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_1034, h_step_14700, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -, -, -, -, h_step_47231, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T aux_sym_8036 hβ hT h_step_21305
  have h_step_22190 := h_step_47231 S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine h_step_30786 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_step_22190) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' h_step_42058
    obtain ⟨E, hE, rfl⟩ := h_step_14700 ((P : ℕ) ^ n) Z E' p α γ β χ aux_sym_8036 hu h_step_42058
    show dist (A.auxDef_6224 P y) (S.ζ P _ a) ≤ e
    rw [(S.aux_sym_9699 P hP).aux_sym_4519 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) aux_sym_8036 hu hE.1 h_step_21305]
    exact h1 E hE
  · intro h
    refine h_step_30786 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_step_22190) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.auxDef_6224 P y) (S.ζ P _ a) ≤ e := h1 _ (h_step_1034 ((P : ℕ) ^ n) Z E p α γ β χ hE aux_sym_8036 hu)
    rwa [(S.aux_sym_9699 P hP).aux_sym_4519 E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) aux_sym_8036 hu hE.1 h_step_21305] at h2

theorem aux_lem_8360 : auxDef_13667 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_40869, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, h_step_30786, hAnd, -, -, -, -, h_step_47231, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have h_step_22190 := h_step_47231 S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine h_step_30786 S _ _ _ _ (hAnd S m (2 * T) _ _ h h_step_22190) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' h_step_42058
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
  have hE := h_step_40869 ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ h_step_42058 hsurj hcomp
  have h_step_12015 : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [h_step_12015] at h2
  show dist (A.auxDef_6224 P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.ZmodDistNs5
