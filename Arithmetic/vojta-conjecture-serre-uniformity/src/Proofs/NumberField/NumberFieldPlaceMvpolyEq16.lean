import Proofs.NumberField.NumberFieldPlaceMvpoly43

noncomputable section
namespace aux_sym_5167.AuxNs108
open NumberField Module aux_sym_5167.One

namespace AuxNs2511

variable {k : Type} [Field k] {d s : ℕ}


theorem sum_eq_of_matrix_lem_33 (t : k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s) :
    t • (C * v) b = fun l => ∑ b', t * C b b' * v b' l := by
  funext l
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum, mul_assoc]

theorem sum_eq_of_matrix_lem_20 {ι : Type} (C : Matrix (Fin s) (Fin s) k) (V : Matrix (Fin s) ι k) (x : ι → k) (b : Fin s)
    (l : ι) : (C * V) b l / x l = ∑ b', C b b' * (V b' l / x l) := by
  simp only [Matrix.mul_apply, Finset.sum_div, mul_div_assoc]

variable [NumberField k] {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem sum_eq_of_mvpoly_matrix_lem_3 (t : Fin d → k) (C : Matrix (Fin s) (Fin s) k) (v : Matrix (Fin s) (Fin d) k) (b : Fin s)
    (f : MvPolynomial (Fin d) ℚ) :
    auxDef_7086 t ((C * v) b) f = ∑ b', C b b' * auxDef_7086 t (v b') f := by
  simp only [auxDef_7086, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun l _ => ?_
  ring

theorem of_number_field_place_lem {L : Type} [Field L] [NumberField L] [Algebra k L] (hB : AuxNs1104) (ψ : F →ₐ[k] L)
    (W : FinitePlace L) (w : FinitePlace k) (P : FinitePlace F) (m : ℕ) (hW : AuxNs144 (algebraMap k L) W w)
    (hψ : ∀ z, W (ψ z) = P z ^ m) : auxDef_100 P w := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h0 := hψ 0
      simp [h] at h0
    · exact h
  obtain ⟨w', m', hm', hw'⟩ := (hB k F (algebraMap k F)).1 P
  have hU : AuxNs144 (algebraMap k L) W w' := ⟨m' * m, Nat.mul_pos hm' hm, fun z => by
    rw [← AlgHom.commutes ψ z, hψ, hw', pow_mul]⟩
  rw [(hB k L (algebraMap k L)).2.1 W w w' hW hU]
  exact ⟨m', hm', hw'⟩

end AuxNs2511

open AuxNs2511 in
theorem aux_lem_30665 : AuxNs2511 := by
  intro h_step_24698 hB k F L ι _ _ _ _ _ _ _ _ d s e x₀ v x V ψ aux_sym_7170 W w P m C hG h_step_21275 hW hψ h_step_27805
  obtain ⟨-, -, -, -, h_step_35866, h_step_19722⟩ := hG
  have hentry : ∀ b a, P a (AuxNs336 x₀ ((C * v) b)) ≤ Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀)) := by
    intro b a
    obtain ⟨c, hc, aux_sym_446⟩ := h_step_27805 b
    refine h_step_21275 (P a) w ((C * v) b) c e (of_number_field_place_lem hB (ψ a) W w (P a) (m a) hW (hψ a)) (fun t => ?_) hc ?_
    · obtain ⟨γ, hγ⟩ := h_step_35866 fun b' => t * C b b'
      exact ⟨γ, by rwa [sum_eq_of_matrix_lem_33]⟩
    · intro f hf aux_sym_706
      obtain ⟨l, hxl, hVl⟩ := h_step_19722 f hf aux_sym_706
      have h1 : (C * V) b l / x l = auxDef_7086 (aux_sym_10132 k d x₀) ((C * v) b) f := by
        rw [sum_eq_of_matrix_lem_20, sum_eq_of_mvpoly_matrix_lem_3]
        simp only [hVl]
      have h2 := aux_sym_446 l
      rwa [h1, hxl] at h2
  have hna : IsNonarchimedean W.val := fun y z => W.add_le y z
  refine h_step_24698 L W.val s (Matrix.of fun b a => ψ a (AuxNs336 x₀ ((C * v) b)))
    (fun a => (Real.exp (aux_sym_7170 (P a)) * min (P a x₀) (P a (1 - x₀))) ^ m a) hna fun b a => ?_
  change W (ψ a (AuxNs336 x₀ ((C * v) b))) ≤ _
  rw [hψ]
  exact pow_le_pow_left₀ (apply_nonneg _ _) (hentry b a) (m a)

end aux_sym_5167.AuxNs108
