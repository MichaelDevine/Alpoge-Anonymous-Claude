import Proofs.MvPolynomial.MvpolyPolyMatrix80
import Proofs.Polynomial.PolyMatrixComplex2

namespace AuxNs4304

open AuxNs2092.K Matrix Complex aux_sym_5167.aux_sym_6953 AuxNs2315

theorem aux_lem_26651 : auxDef_6847 := by
  intro g
  obtain ⟨N, hN⟩ := aux_ne_zero_lem_92 g one_pos
  refine ⟨4 * (N + aux_sym_5756 g + 1), by positivity, fun M hM hd => ?_⟩
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have le := Nat.le_of_dvd hM hd
  have hL : aux_sym_5756 g ≤ M := by omega
  refine ⟨fun f => ?_, fun f => ?_, fun f => ?_⟩
  · by_cases h : ∀ i, ¬ (f i).isRight
    · exact ⟨Polynomial.X, Polynomial.monic_X, fun P _ => by simp [aux_eq_zero_lem_459 h]⟩
    · push Not at h
      obtain ⟨i, hi⟩ := h
      exact det_of_finset_card_lem hL h₄ f id (by omega) (Finset.card_ne_zero.2 ⟨i, by simpa using hi⟩) rfl
        fun s c d P Q k => by rw [mul_add 4, ← mul_assoc 4 2]; exact k.aux_sym_10858 f
  · exact det_of_finset_card_lem hL h₄ (fun i => .inr (f i)) (fun t => .inl (t.elim (.inl true) .inr)) (k := 2)
      (m := g + 1) (by omega) (by omega) (by simp) fun s c d P Q k => k.aux_sym_124 f
  · obtain ⟨S, _, X, h₁, -, s, n, hn, h₂⟩ :=
      hN M (by omega) (even_iff_two_dvd.2 ((show 2 ∣ 4 by norm_num).trans h₄))
    rcases Set.eq_empty_or_nonempty {τ : Matrix (Fin g) (Fin g) ℂ | AuxNs1421 τ} with e | ⟨Ω, h₀⟩
    · exact ⟨1, Polynomial.monic_one, fun P hP => absurd hP (Set.eq_empty_iff_forall_notMem.1 e P.1)⟩
    obtain ⟨χ, hχ, ne⟩ := aux_ne_zero_lem_614 aux_lem_27458 aux_lem_12432 hM.ne' h₄ h₀
    obtain ⟨ξ, hξ, e, -⟩ := h₂ Ω h₀
    refine AuxNs1399.aux_lem_6671 hn four_ne_zero ((X.aux_lem_3652 (by unfold auxDef_4242; omega) (h₁ χ hχ)
      (by positivity) s ⟨ξ, hξ, fun c => ?_⟩ f).transfer MvPolynomial.X fun ⟨τ, c⟩ hτ => ?_)
    · rw [e, aux_eq_lem_6215 h₀.1]
      exact mul_ne_zero (exp_ne_zero _) (ne c)
    · obtain ⟨ξ, hξ, e, e'⟩ := h₂ τ hτ
      exact ⟨(ξ, c), hξ, by simp only [e']; ring, fun i => by simp only [e, MvPolynomial.aeval_X]⟩

end AuxNs4304
