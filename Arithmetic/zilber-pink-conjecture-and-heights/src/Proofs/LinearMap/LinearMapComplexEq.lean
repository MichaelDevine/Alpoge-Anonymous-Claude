import Mathlib
import Proofs.Derivation.DerivationMvpolyPoly28
import Proofs.Derivation.DerivationMvpolyPolyEq7
import Proofs.MvPolynomial.MvpolySubmoduleLinearMap14
import Proofs.Matrix.MatrixLinearMapComplexEq3
import Proofs.Topology.ComplexFilterDistLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.I

open scoped MatrixGroups

namespace AuxNs4069

theorem aux_eq_lem_288 (g : SL(2, ℤ)) (p q : Fin 3 → ℚ) : push g (p + q) = push g p + push g q := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem aux_eq_lem_8732 (g : SL(2, ℤ)) (t : ℚ) (p : Fin 3 → ℚ) : push g (t • p) = t • push g p := by
  ext j; fin_cases j <;> simp [push] <;> ring

theorem aux_eq_lem_15080 (g : SL(2, ℤ)) (p r : Fin 3 → ℚ) : aux_sym_1028 (push g p) (push g r) = push g (aux_sym_1028 p r) := by
  rw [aux_lem_6562, aux_eq_lem_7406, one_smul]

theorem eq_of_linear_map_lem_5 (θ : (Fin 3 → ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ))
    (h_step_42392 : ∀ p r, θ (aux_sym_1028 p r) = aux_sym_1028 (θ p) (θ r)) (g h : SL(2, ℤ))
    (e : ℚ) (he : e ≠ 0) (h0 : θ (push g ![e, 0, 0]) = push h (θ ![e, 0, 0]))
    (e' : ℚ) (aux_sym_7719 : e' ≠ 0) (h2 : θ (push g ![0, 0, e']) = push h (θ ![0, 0, e'])) :
    ∀ p, θ (push g p) = push h (θ p) := by
  have aux_sym_1264 : ∀ p q, θ (push g p) = push h (θ p) → θ (push g q) = push h (θ q) →
      θ (push g (p + q)) = push h (θ (p + q)) := by
    intro p q hp hq
    rw [aux_eq_lem_288, map_add, map_add, aux_eq_lem_288, hp, hq]
  have aux_sym_2955 : ∀ (t : ℚ) p, θ (push g p) = push h (θ p) →
      θ (push g (t • p)) = push h (θ (t • p)) := by
    intro t p hp
    rw [aux_eq_lem_8732, map_smul, map_smul, aux_eq_lem_8732, hp]
  have h_step_48332 : ∀ p r, θ (push g p) = push h (θ p) → θ (push g r) = push h (θ r) →
      θ (push g (aux_sym_1028 p r)) = push h (θ (aux_sym_1028 p r)) := by
    intro p r hp hr
    rw [← aux_eq_lem_15080, h_step_42392, hp, hr, h_step_42392, aux_eq_lem_15080]
  have aux_sym_5432 : θ (push g ![1, 0, 0]) = push h (θ ![1, 0, 0]) := by
    have := aux_sym_2955 e⁻¹ _ h0
    have aux_sym_2758 : e⁻¹ • (![e, 0, 0] : Fin 3 → ℚ) = ![1, 0, 0] := by
      ext j; fin_cases j <;> simp [he]
    rwa [aux_sym_2758] at this
  have E2 : θ (push g ![0, 0, 1]) = push h (θ ![0, 0, 1]) := by
    have := aux_sym_2955 e'⁻¹ _ h2
    have aux_sym_2758 : e'⁻¹ • (![0, 0, e'] : Fin 3 → ℚ) = ![0, 0, 1] := by
      ext j; fin_cases j <;> simp [aux_sym_7719]
    rwa [aux_sym_2758] at this
  have aux_sym_10280 : θ (push g ![0, 1, 0]) = push h (θ ![0, 1, 0]) := by
    have := aux_sym_2955 (1 / 2) _ (h_step_48332 _ _ aux_sym_5432 E2)
    rwa [aux_eq_lem_4207] at this
  exact aux_lem_14621 (fun q => θ (push g q) = push h (θ q)) aux_sym_1264 aux_sym_2955 aux_sym_5432 aux_sym_10280 E2

theorem of_complex_lem_19 {n : ℕ} (α0 : AuxStruct203 n) {α α' : ℂ → Fin n → ℂ} (h : aux_sym_8606 α0 α)
    (he : ∀ u ∈ AuxNs14, α u = α' u) : aux_sym_8606 α0 α' := by
  intro F hF
  rw [← h F hF]
  constructor
  · intro H u hu
    rw [he u hu]
    exact H u hu
  · intro H u hu
    rw [← he u hu]
    exact H u hu

theorem eq_of_complex_lem_1096 (g h : SL(2, ℤ)) {z : ℂ} (hz : z ∈ AuxNs14) : aux_sym_1354 (g * h) z = aux_sym_1354 g (aux_sym_1354 h z) := by
  let τ : UpperHalfPlane := ⟨z, hz⟩
  have hτ : (τ : ℂ) = z := rfl
  rw [← hτ, aux_sym_1422.I.complex_eq_lem_405, aux_sym_1422.I.complex_eq_lem_405, aux_sym_1422.I.complex_eq_lem_405, mul_smul]

theorem eq_of_complex_lem_532 {n : ℕ} (γ h_step_37974 : Fin n → SL(2, ℤ)) (P : AuxStruct203 n) {u : ℂ} (hu : u ∈ AuxNs14) :
    aux_sym_47 γ (complexDef_44 h_step_37974 P u) = complexDef_44 (γ * h_step_37974) P u := by
  funext k
  simp only [aux_sym_47, complexDef_44, Pi.mul_apply]
  rw [eq_of_complex_lem_1096 _ _ (aux_sym_1422.P.AuxNs1651.mem_of_complex_lem_175 P hu k)]

theorem aux_lem_31711 (h_step_37123 : auxDef_13372) : linearMapDef_94 := by
  intro n X i hi k hk _ θ h_step_42392 hθ γ hγ
  have h_step_14835 : ∀ (h_step_37974 : Fin n → SL(2, ℤ)) (P : AuxStruct203 n), Over P X.C →
      aux_sym_8606 X.α0 (complexDef_44 h_step_37974 P) →
      θ (push (γ i) (finsetDef_92 h_step_37974 P X.S0 ⟨i, hi⟩)) = push (γ k) (θ (finsetDef_92 h_step_37974 P X.S0 ⟨i, hi⟩)) := by
    intro h_step_37974 P hP hg
    have hξ := aux_lem_16478 n X h_step_37974 P hP hg
    have hg' : aux_sym_8606 X.α0 (complexDef_44 (γ * h_step_37974) P) :=
      of_complex_lem_19 _ (hγ _ hg) (fun u hu => eq_of_complex_lem_532 γ h_step_37974 P hu)
    have h_step_26704 := aux_lem_16478 n X (γ * h_step_37974) P hP hg'
    have e1 := hθ _ hξ
    have e2 := hθ _ h_step_26704
    rw [← eq_of_finset_lem_250 γ h_step_37974 P X.S0 ⟨k, hk⟩, ← eq_of_finset_lem_250 γ h_step_37974 P X.S0 ⟨i, hi⟩, e1] at e2
    exact e2.symm
  obtain ⟨⟨h_step_37974, aux_sym_918, hP1, hg1, e, he, hx1⟩, ⟨h_step_44019, aux_sym_3199, hP2, hg2, e', aux_sym_7719, hx2⟩⟩ := h_step_37123 n X i hi
  have h0 := h_step_14835 h_step_37974 aux_sym_918 hP1 hg1
  have h2 := h_step_14835 h_step_44019 aux_sym_3199 hP2 hg2
  rw [hx1] at h0
  rw [hx2] at h2
  exact eq_of_linear_map_lem_5 θ h_step_42392 (γ i) (γ k) e he.ne' h0 e' aux_sym_7719.ne' h2

end AuxNs4069

theorem aux_lem_29314 (h : auxDef_13372) : linearMapDef_94 := AuxNs4069.aux_lem_31711 h

end aux_sym_1422.I
