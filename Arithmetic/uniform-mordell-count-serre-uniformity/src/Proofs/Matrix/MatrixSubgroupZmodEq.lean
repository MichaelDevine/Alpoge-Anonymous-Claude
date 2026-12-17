module
public import Proofs.Matrix.MatrixZmodPrime16

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019 Matrix UpperHalfPlane
open scoped MatrixGroups ModularForm

namespace AuxNs6723

variable {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)

theorem eq_of_zmod_complex_lem_11 (φ : (Fin 3 → ZMod p) → ℂ) : aux_sym_9481 ρ 1 φ = φ := by
  funext x
  simp only [aux_sym_9481, map_one, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies]
  simp [← funext_iff, Finset.sum_ite_eq]

theorem eq_of_zmod_complex_lem_6 (g : SL(2, ZMod p)) (c : ℂ) (φ : (Fin 3 → ZMod p) → ℂ)
    (x : Fin 3 → ZMod p) : aux_sym_9481 ρ g (fun y => c * φ y) x = c * aux_sym_9481 ρ g φ x := by
  simp only [aux_sym_9481, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem eq_of_zmod_lem_168 (g : SL(2, ZMod p)) : aux_sym_9481 ρ g (fun _ => 0) = fun _ => 0 := by
  funext x
  simp [aux_sym_9481]

theorem of_zmod_complex_lem (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (g : SL(2, ZMod p)) (c : ℂ)
    (γ : SL(2, ℤ)) (x : Fin 3 → ZMod p) (τ : ℍ) :
    ((fun τ => c * aux_sym_9481 ρ g (fun y => F y τ) x) ∣[k] γ) τ =
      c * aux_sym_9481 ρ g (fun y => (F y ∣[k] γ) τ) x := by
  simp only [ModularForm.SL_slash_apply, aux_sym_9481, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ => by ring

def AuxNs5625 (k : ℤ) (F : (Fin 3 → ZMod p) → ℍ → ℂ) (c : ℂ) (γ : SL(2, ℤ)) : Prop :=
  ∀ x τ, (F x ∣[k] γ) τ =
    c * aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x

theorem AuxNs5625.mul (hm : matrixZmodPrimeDef_23) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {c d : ℂ}
    {γ δ : SL(2, ℤ)} (hγ : AuxNs5625 ρ k F c γ) (hδ : AuxNs5625 ρ k F d δ) : AuxNs5625 ρ k F (c * d) (γ * δ) := by
  intro x τ
  have h_step_55675 : F x ∣[k] γ = fun τ =>
      c * aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun y => F y τ) x :=
    funext (hγ x)
  rw [SlashAction.slash_mul, h_step_55675, of_zmod_complex_lem]
  simp only [hδ _ τ, eq_of_zmod_complex_lem_6, map_mul, hm p ρ]
  ring

theorem AuxNs5625.aux_decl_130 (hm : matrixZmodPrimeDef_23) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {γ : SL(2, ℤ)}
    (hγ : AuxNs5625 ρ k F 1 γ) : AuxNs5625 ρ k F 1 γ⁻¹ := by
  intro x τ
  have h_step_14939 : ∀ y, F y τ = aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) y := by
    intro y
    have h_step_55675 : F y ∣[k] γ = fun τ =>
        1 * aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ) (fun z => F z τ) y :=
      funext (hγ y)
    have h1 : F y = (F y ∣[k] γ) ∣[k] γ⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [congrFun h1 τ, h_step_55675, of_zmod_complex_lem, one_mul]
  rw [one_mul, show (fun y => F y τ) = aux_sym_9481 ρ (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ)
      (fun z => (F z ∣[k] γ⁻¹) τ) from funext h_step_14939, ← hm p ρ, ← map_mul, inv_mul_cancel, map_one,
    eq_of_zmod_complex_lem_11]

theorem aux_eq_lem_5869 : ModularGroup.S * ModularGroup.T * (ModularGroup.S * ModularGroup.T) *
    (ModularGroup.S * ModularGroup.T) = ModularGroup.S * ModularGroup.S := by
  decide

theorem aux_eq_lem_9260 : ModularGroup.S * ModularGroup.S * (ModularGroup.S * ModularGroup.S) = 1 := by
  decide

theorem aux_eq_lem_84 (hm : matrixZmodPrimeDef_23) {k : ℤ} {F : (Fin 3 → ZMod p) → ℍ → ℂ} {C : ℂ}
    (aux_sym_8036 : ∃ x τ, F x τ ≠ 0) (hT : AuxNs5625 ρ k F 1 ModularGroup.T) (hS : AuxNs5625 ρ k F C ModularGroup.S) :
    C = 1 := by
  obtain ⟨x₀, τ₀, h₀⟩ := aux_sym_8036
  have hST := hS.mul ρ hm hT
  have h3 := (hST.mul ρ hm hST).mul ρ hm hST
  rw [aux_eq_lem_5869] at h3
  have h2 := hS.mul ρ hm hS
  set g := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (ModularGroup.S * ModularGroup.S)
    with hg
  have hinv : ∀ φ, aux_sym_9481 ρ g (aux_sym_9481 ρ g φ) = φ := by
    intro φ
    rw [← hm p ρ, hg, ← map_mul, aux_eq_lem_9260, map_one, eq_of_zmod_complex_lem_11]
  obtain ⟨x, hx⟩ : ∃ x, aux_sym_9481 ρ g (fun y => F y τ₀) x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have e := hinv (fun y => F y τ₀)
    rw [funext hcon, eq_of_zmod_lem_168] at e
    exact h₀ (congrFun e x₀).symm
  have e : C * 1 * (C * 1) * (C * 1) = C * C := mul_right_cancel₀ hx ((h3 x τ₀).symm.trans (h2 x τ₀))
  have aux_sym_8159 : C ^ 2 * (C - 1) = 0 := by linear_combination e
  rcases mul_eq_zero.1 aux_sym_8159 with h | h
  · have hC : C = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 h
    have aux_sym_6647 : F x₀ ∣[k] ModularGroup.S = 0 := funext fun τ => by rw [hS, hC, zero_mul]; rfl
    have h_step_14939 : F x₀ = (F x₀ ∣[k] ModularGroup.S) ∣[k] ModularGroup.S⁻¹ := by
      rw [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one]
    rw [aux_sym_6647, SlashAction.zero_slash] at h_step_14939
    exact absurd (congrFun h_step_14939 τ₀) h₀
  · exact sub_eq_zero.1 h

end AuxNs6723

open AuxNs6723 in
theorem aux_lem_19564 (h : matrixZmodPrimeDef_23) : AuxNs6723 := by
  intro p _ k ρ F C aux_sym_8036 hT hS γ x τ
  have h_step_48776 : AuxNs5625 ρ k F 1 ModularGroup.T := fun x τ => by rw [hT, one_mul]
  have aux_sym_7881 : AuxNs5625 ρ k F C ModularGroup.S := hS
  obtain rfl := aux_eq_lem_84 ρ h aux_sym_8036 h_step_48776 aux_sym_7881
  have aux_sym_3246 : ∀ γ : SL(2, ℤ), AuxNs5625 ρ k F 1 γ := by
    intro γ
    have hmem : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      simp [SpecialLinearGroup.SL2Z_generators]
    induction hmem using Subgroup.closure_induction with
    | mem g hg =>
      rcases hg with rfl | rfl
      · exact aux_sym_7881
      · exact h_step_48776
    | one =>
      intro x τ
      simp [eq_of_zmod_complex_lem_11]
    | mul g g' _ _ hg hg' =>
      have aux_sym_8200 := hg.mul ρ h hg'
      rwa [one_mul] at aux_sym_8200
    | inv g _ hg => exact hg.aux_decl_130 ρ h
  rw [aux_sym_3246 γ x τ, one_mul]

end aux_sym_5167.AuxNs105.aux_sym_66
