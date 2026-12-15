import Proofs.MatrixLinear.ArtinGaloisNs52ConvexMeasureNs12
import Proofs.MatrixLinear.ArtinGaloisNs52PolynomialRingsLe

namespace Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52

open CoreArithmeticNs3662 IntermediateField Module
open scoped NNReal

theorem artin_galois_eq_lem_994 : IsMatrixLinearEqPred36 := by
  intro hP hD hH hI hM hV hT F M _ _ _ _ _ r x hx
  obtain ⟨I, L⟩ := hI F M r x hx
  obtain ⟨X, mvpoly_poly_eq_lem_126, core_arithmetic_eq_lem_17984⟩ := hM F M _ x hx
  have ex : ∀ φ, ∃ A : Finset M, φ ∈ Cone F → MatrixLinearNs2662 F A ∧ core_arithmetic_eq_lem_154 id A = φ := fun φ => by
    by_cases h : φ ∈ Cone F (M := M)
    exacts [h.imp fun _ e _ => e, ⟨∅, fun e => absurd e h⟩]
  choose rep hr using ex
  have cone : ComplexAnalyticNs (Cone F (M := M)) (EffectiveForm F) :=
    ⟨by
      rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
      obtain ⟨S, s, -, e⟩ := hP M A B
      exact ⟨S, a.mono s, e⟩, by
      rintro _ ⟨A, -, rfl⟩
      exact EffectiveForm.matrix_linear_mem_lem_2 (log_le_lem_442 _ _), EffectiveForm.matrix_linear_mem_lem_2 le_rfl, fun _ a _ b => EffectiveForm.add a b⟩
  have inter : Inter (Cone F (M := M)) (EffectiveForm F) fun A => (I (rep ∘ A) : ℝ) :=
    { cone with
      symm := fun σ A => congrArg _ (L.symm σ (rep ∘ A))
      pos := fun A h => Nat.cast_pos.2 (L.pos _ fun j => (hr _ (h j)).1)
      add := fun A h B b B' b' => by
        obtain ⟨η, γ, e, -, c⟩ := L.polynomial_rings_mem_of_has_deriv_deriv_lem (rep ∘ A) fun j => (hr _ (h j)).1
        have s := cone.mvpoly_poly_deriv_exists_lem_52 B b B' b'
        simp only [Fin.comp_cons]
        rw [c _ (hr _ s).1, c _ (hr _ b).1, c _ (hr _ b').1,
          (hH F M η e).1 (rep B) (rep B') _ (by rw [(hr _ s).2, (hr _ b).2, (hr _ b').2]), mul_add]
      mono := fun A h B b B' b' d => by
        obtain ⟨η, γ, e, g, c⟩ := L.polynomial_rings_mem_of_has_deriv_deriv_lem (rep ∘ A) fun j => (hr _ (h j)).1
        simp only [Fin.comp_cons]
        rw [c _ (hr _ b).1, c _ (hr _ b').1]
        exact mul_le_mul_of_nonneg_left ((hH F M η e).2 _ _ (by rwa [(hr _ b).2, (hr _ b').2])) g.le }
  have diag : ∀ A : Valuation M ℝ≥0 → ℝ, rep ∘ (Fin.cons A fun _ => A : Fin (r + 1) → _) = fun _ => rep A :=
    fun A => funext fun j => Fin.cases rfl (fun _ => rfl) j
  refine ⟨_, core_arithmetic_eq_lem_154 id X, ⟨hT _ _ _ r _ inter, ⟨X, mvpoly_poly_eq_lem_126, rfl⟩, ?_, fun A a B b θ t0 t1 n₀ => ?_⟩, fun φ h => ?_⟩
  · rintro _ ⟨A, a, rfl⟩ _ ⟨B, -, rfl⟩
    exact hD F M A B a
  · simp only [diag] at t1 ⊢
    rw [Fin.comp_cons] at t1
    obtain ⟨n, hn, e, A', a', e', H⟩ := hV F M r I L X _ _ mvpoly_poly_eq_lem_126 core_arithmetic_eq_lem_17984 (hr _ a).1 (hr _ b).1 θ t0 t1 n₀
    rw [(hr _ a).2, (hr _ b).2] at e e'
    exact ⟨n, hn, e, _, ⟨A', a', rfl⟩, e', H _ (hr _ ⟨A', a', rfl⟩).1 (hr _ ⟨A', a', rfl⟩).2⟩
  · obtain ⟨η, γ, e, g, c⟩ := L.polynomial_rings_mem_of_has_deriv_deriv_lem (fun _ => rep φ) fun _ => (hr _ h).1
    refine ⟨η, γ, e, g, fun B b => ?_⟩
    have s := hr _ ⟨B, b, rfl⟩
    simp only [Fin.comp_cons]
    refine (c _ s.1).trans (congrArg _ (le_antisymm ((hH F M η e).2 _ _ ?_) ((hH F M η e).2 _ _ ?_))) <;>
    · rw [s.2, sub_self]
      exact cone.zero

end Arithmetic2.ArtinGaloisNs214.ArtinGaloisNs52
