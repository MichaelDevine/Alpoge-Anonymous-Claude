import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrimePart2

section

noncomputable section

namespace ExplicitBounds.ArtinGaloisNs3096

open _root_.MvPolynomial

variable {γ ι Φ : Type} (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ))

private def MatrixLinearNs2056 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : Prop :=
  ∃ (N : ℕ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), ∀ (S : Type) [CommRing S] (c : γ → S)
    (x : ι → S) (Θ : S) (v : Φ → S), (∀ f, mvpolyPolyDef_56 c x dl * v f = mvpolyPolyDef_1012 c x Θ
        (el f)) →
      mvpolyPolyDef_56 c x dl ^ N * aeval (mvpolyPolyDef_278 c x Θ v) g = mvpolyPolyDef_1012 c x Θ a

private theorem poly_eq_lem_144 (n : ℤ) : MatrixLinearNs2056 dl el (C n) :=
  ⟨0, Polynomial.C (C n), fun _ _ _ _ _ _ _ => by
    rw [mvpolyPolyDef_1012, Polynomial.eval₂_C]; simp [mvpolyPolyDef_56]⟩

private theorem mvpoly_poly_abs_eq_lem_54 (n : (γ ⊕ ι) ⊕ Option Φ) : MatrixLinearNs2056 dl el (X n) := by
  rcases n with m | _ | f
  · exact ⟨0, Polynomial.C (X m),
      fun _ _ _ _ _ _ _ => by simp [mvpolyPolyDef_278, mvpolyPolyDef_1012, mvpolyPolyDef_56]⟩
  · exact ⟨0, Polynomial.X, fun _ _ _ _ _ _ _ => by simp [mvpolyPolyDef_278, mvpolyPolyDef_1012]⟩
  · exact ⟨1, el f, fun _ _ _ _ _ _ core_arithmetic_eq_lem_15176 => by simpa [mvpolyPolyDef_278] using core_arithmetic_eq_lem_15176 f⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_852 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : MatrixLinearNs2056 dl el g)
    (hh : MatrixLinearNs2056 dl el h) : MatrixLinearNs2056 dl el (g + h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, Polynomial.C (dl ^ M) * a + Polynomial.C (dl ^ N) * b, fun S _ c x Θ v core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 := ha S c x Θ v core_arithmetic_eq_lem_15176
  have h2 := hb S c x Θ v core_arithmetic_eq_lem_15176
  simp only [mvpolyPolyDef_1012, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, map_pow, map_add] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_278 {g h : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ} (hg : MatrixLinearNs2056 dl el g)
    (hh : MatrixLinearNs2056 dl el h) : MatrixLinearNs2056 dl el (g * h) := by
  obtain ⟨N, a, ha⟩ := hg
  obtain ⟨M, b, hb⟩ := hh
  refine ⟨N + M, a * b, fun S _ c x Θ v core_arithmetic_eq_lem_15176 => ?_⟩
  have h1 := ha S c x Θ v core_arithmetic_eq_lem_15176
  have h2 := hb S c x Θ v core_arithmetic_eq_lem_15176
  simp only [mvpolyPolyDef_1012, Polynomial.eval₂_mul, map_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  ring

private theorem mvpoly_poly_eq_zero_lem_6 (g : MvPolynomial ((γ ⊕ ι) ⊕ Option Φ) ℤ) : MatrixLinearNs2056 dl el g :=
  g.induction_on (poly_eq_lem_144 dl el) (fun _ _ => polynomial_rings_prop_of_mvpoly_poly_lem_852 dl el)
    fun _ n hp => polynomial_rings_prop_of_mvpoly_poly_lem_278 dl el hp (mvpoly_poly_abs_eq_lem_54 dl el n)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_176 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hW : mvpolyPolyDef_1012 c x Θ W = 0) :
    mvpolyPolyDef_1012 c x Θ (a %ₘ W) = mvpolyPolyDef_1012 c x Θ a := by
  conv_rhs => rw [← Polynomial.modByMonic_add_div a W]
  simp only [mvpolyPolyDef_1012, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hW ⊢
  rw [hW, zero_mul, add_zero]

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_50 {S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (r : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (hr : ∀ k, mvpolyPolyDef_56 c x (r.coeff k) = 0) :
    mvpolyPolyDef_1012 c x Θ r = 0 := by
  have mvpoly_poly_coeff_eq_lem_106 : r.map (mvpolyPolyDef_56 c x) = 0 := Polynomial.ext fun k => by simp [hr k]
  rw [mvpolyPolyDef_1012, ← Polynomial.eval_map, mvpoly_poly_coeff_eq_lem_106, Polynomial.eval_zero]

theorem polynomial_rings_eq_lem_5468 : IsMvpolyPolyEqZeroPred8 := by
  intro K S γ ι Φ _ _ dl W el c x ϑ v c' x' Θ v' hW artin_galois_exists_of_submodule_matrix_lem val_fld_2606 core_arithmetic_eq_lem_15176 hrel hunit hΘ hv' g hg
  rw [primePrimeDef, RingHom.mem_ker] at hg
  obtain ⟨N, a, ha⟩ := mvpoly_poly_eq_zero_lem_6 dl el g
  have hK := ha K c x ϑ v core_arithmetic_eq_lem_15176
  rw [hg, mul_zero, ← polynomial_rings_eq_of_mvpoly_poly_lem_176 c x ϑ a W val_fld_2606] at hK
  have h_step_hyp_40776 := artin_galois_exists_of_submodule_matrix_lem (a %ₘ W) (Polynomial.degree_modByMonic_lt a hW) hK.symm
  have hr := polynomial_rings_eq_zero_of_mvpoly_poly_lem_50 c' x' Θ _ fun k => hrel _ (h_step_hyp_40776 k)
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_176 c' x' Θ a W hΘ, ← ha S c' x' Θ v' hv'] at hr
  exact (hunit.pow N).mul_right_eq_zero.mp hr

end ExplicitBounds.ArtinGaloisNs3096
