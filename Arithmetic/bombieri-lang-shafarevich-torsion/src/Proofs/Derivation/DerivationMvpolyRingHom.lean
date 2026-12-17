import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly65

noncomputable section

open MvPolynomial

namespace aux_sym_4033

lemma aux_sym_10416.aux_sym_1508 {n : ℕ} {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [Algebra k A] (Φ : ℂ → A →ₐ[k] ℂ)
    (D : Derivation k A A) (e u : A) (G G' : MvPolynomial (Fin n) A) (hG' : ∀ α, G'.coeff α = D (G.coeff α))
    (hD : D e = e * u) (s : ℂ) (h1 : ∀ a, HasDerivAt (fun t => Φ t a) (Φ s (D a)) s) (h3 : Φ s e ≠ 0)
    (α : Fin n →₀ ℕ) : HasDerivAt (fun t => (C (Φ t e)⁻¹ * map (Φ t : A →+* ℂ) G).coeff α)
      ((C (Φ s e)⁻¹ * map (Φ s : A →+* ℂ) (G' - C u * G)).coeff α) s := by
  have aux_sym_8282 : ∀ (ψ : A →ₐ[k] ℂ) (H : MvPolynomial (Fin n) A),
      (C (ψ e)⁻¹ * map (ψ : A →+* ℂ) H).coeff α = (ψ e)⁻¹ * ψ (H.coeff α) := fun ψ H => by
    rw [coeff_C_mul, coeff_map]
    rfl
  simp only [aux_sym_8282]
  refine (((h1 e).fun_inv h3).fun_mul (h1 (G.coeff α))).congr_deriv ?_
  rw [coeff_sub, coeff_C_mul, hG', hD, map_sub, map_mul, map_mul]
  field_simp
  ring

lemma aux_sym_10416.hom {n d : ℕ} {A : Type} [CommRing A] (f : A →+* ℂ) (a : ℂ) (G : MvPolynomial (Fin n) A)
    (hG : G.IsHomogeneous d) : (C a * map f G).IsHomogeneous d := (hG.map f).C_mul a

lemma aux_sym_10416.fin (c x P : ℝ) (hc : 0 < c) (hP : 0 < P)
    (hx : c * x ^ 2 ≤ 2 * P⁻¹ ^ 2 / (P⁻¹ ^ 2 - ‖(0 : ℂ) - 0‖ ^ 2) ^ 2) : x ≤ √(2 / c) * P := by
  have h1 : 2 * P⁻¹ ^ 2 / (P⁻¹ ^ 2 - ‖(0 : ℂ) - 0‖ ^ 2) ^ 2 = c * (2 / c * P ^ 2) := by
    rw [sub_zero, norm_zero, zero_pow two_ne_zero, sub_zero]
    field_simp
  rw [h1] at hx
  have h2 := (le_abs_self _).trans (Real.abs_le_sqrt (le_of_mul_le_mul_left hx hc))
  rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq hP.le] at h2

theorem aux_lem_28028 : derivationMvpolyMatrixDef_4 → aux_decl_37 → auxDef_5298 := by
  intro aux_sym_6682 fl n d r c θ k A ι _ _ _ _ _ y D e u G hθ hy hD hG hS
  obtain ⟨a, B, hB, hf⟩ := fl k A ι y D hy
  obtain ⟨-, -, -, -, -, -, -, -, -, h_step_42554⟩ := aux_sym_6682 n A G
  refine ⟨a, √(2 / c) * B, fun φ R he hR hb => ?_⟩
  obtain ⟨Φ, h0, hΦ⟩ := hf φ R hR hb
  have hP : 0 < B * R ^ a := mul_pos hB (pow_pos (by linarith) a)
  have hm : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (B * R ^ a)⁻¹ := Metric.mem_ball_self (inv_pos.2 hP)
  have hd := fun s hs => aux_sym_10416.aux_sym_1508 Φ D e u G (aux_decl_520 D G) (h_step_42554 k D).1 hD s (hΦ s hs).1 ((hΦ s hs).2 e u hD he)
  have h1 := hθ.aux_sym_3636 (fun t => C (Φ t e)⁻¹ * map (Φ t : A →+* ℂ) G)
    (C (Φ 0 e)⁻¹ * map (Φ 0 : A →+* ℂ) (aux_decl_520 D G - C u * G)) 0 0 (B * R ^ a)⁻¹
    (fun α s hs => (hd s hs α).differentiableAt.differentiableWithinAt)
    (fun s hs => ⟨aux_sym_10416.hom _ _ G hG, hS (Φ s) ((hΦ s hs).2 e u hD he)⟩) hm (hd 0 hm)
  subst h0
  rw [mul_assoc]
  exact aux_sym_10416.fin c _ _ hθ.pos hP h1

end aux_sym_4033
