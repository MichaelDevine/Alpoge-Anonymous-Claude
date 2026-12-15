import Mathlib
import Proofs.ArtinGalois.CNatDegAbs
import Proofs.MatrixLinear.MatrixLinearNs1378CoreArithmeticNs180

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.C

namespace AbelianHeightsNs78

theorem polynomial_rings_ne_lem_46 (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixLinearIffPred114) {n : ℕ} {x : Fin n → ℂ} {i k : Fin n} (h : IsMvpolyPolyIdealExistsPred180 x i k) :
    IsArtinGaloisExistsPred210 x i k ∨ (i ≠ k ∧ IsArtinGaloisExistsPred210 x i i ∧ IsArtinGaloisExistsPred210 x k k) := by
  unfold IsMvpolyPolyIdealExistsPred180 at h
  by_cases hik : i = k
  · left
    unfold IsArtinGaloisExistsPred210
    rw [if_pos hik] at h ⊢
    exact h
  · rw [if_neg hik] at h
    obtain ⟨N, hN⟩ := h
    by_cases hc : IsCM (x i)
    · right
      refine ⟨hik, ?_, ?_⟩
      · unfold IsArtinGaloisExistsPred210
        rw [if_pos rfl]
        exact hc
      · unfold IsArtinGaloisExistsPred210
        rw [if_pos rfl]
        exact (matrix_eq_zero_lem_168 N _ _ hN).1 hc
    · left
      unfold IsArtinGaloisExistsPred210
      rw [if_neg hik]
      exact ⟨hc, N, hN⟩

def hasDerivDef_8 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K))
    (t : Fin n × Fin n × Fin n × Fin n) : Set (Fin n → ℂ) :=
  {x | x ∈ mvpolyPolyDef_1024 p ∧ s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2) ∧ IsArtinGaloisExistsPred210 x t.1 t.2.1 ∧
    IsArtinGaloisExistsPred210 x t.2.2.1 t.2.2.2}

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1054 {K : Type} [Field K] [Algebra K ℂ] {n : ℕ}
    {p : Ideal (MvPolynomial (Fin n) K)} (h : IsMvpolyPolyPropPred74 p) (T : Finset (Fin n)) :
    IsMvpolyPolyPropPred132 T p :=
  ⟨fun i _ c hc => h.1 i c hc, fun i _ k _ N hik => h.2 i k N hik⟩

theorem abs_ne_lem_34 {n : ℕ} {a b : Fin n} (h : a ≠ b) : s(a, a) ≠ s(b, b) := by
  intro he
  rw [Sym2.eq_iff] at he
  rcases he with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h h1

end AbelianHeightsNs78

open AbelianHeightsNs78 in
theorem polynomial_rings_eq_lem_1334 (hC : IsPolynomialRingsLePred174) (matrix_eq_zero_lem_168 : PolynomialRingsNs360.J.IsMatrixLinearIffPred114) : IsArtinGaloisEqPred1824 := by
  intro A B hA hU K _ _ _ n p hp hdim h_le_hyp_12420
  have hfin : ∀ t : Fin n × Fin n × Fin n × Fin n, (hasDerivDef_8 p t).Finite := by
    intro t
    by_cases coeff_ne_zero_of_val_lem : s(t.1, t.2.1) ≠ s(t.2.2.1, t.2.2.2)
    · exact (hC A B hA hU K n p hp (le_of_eq hdim) t.1 t.2.1 t.2.2.1 t.2.2.2 coeff_ne_zero_of_val_lem
        (polynomial_rings_prop_of_mvpoly_poly_lem_1054 h_le_hyp_12420 _)).subset (fun x hx => ⟨hx.1, hx.2.2.1, hx.2.2.2⟩)
    · exact Set.finite_empty.subset (fun x hx => (coeff_ne_zero_of_val_lem hx.2.1).elim)
  refine (Set.finite_iUnion hfin).subset ?_
  rintro x ⟨hx, i, k, i', k', coeff_ne_zero_of_val_lem, h1, h2⟩
  rw [Set.mem_iUnion]
  rcases polynomial_rings_ne_lem_46 matrix_eq_zero_lem_168 h1 with g1 | ⟨hik, ga, gb⟩
  · rcases polynomial_rings_ne_lem_46 matrix_eq_zero_lem_168 h2 with g2 | ⟨hik', core_arithmetic_mem_lem_514, gb'⟩
    · exact ⟨(i, k, i', k'), hx, coeff_ne_zero_of_val_lem, g1, g2⟩
    · exact ⟨(i', i', k', k'), hx, abs_ne_lem_34 hik', core_arithmetic_mem_lem_514, gb'⟩
  · exact ⟨(i, i, k, k), hx, abs_ne_lem_34 hik, ga, gb⟩

theorem polynomial_rings_eq_lem_5582 : IsArtinGaloisEqPred738 := fun hC matrix_eq_zero_lem_168 => polynomial_rings_eq_lem_1334 hC matrix_eq_zero_lem_168

theorem polynomial_rings_eq_lem_3128 (hC : IsPolynomialRingsLePred174) : IsArtinGaloisEqPred1824 := polynomial_rings_eq_lem_1334 hC PolynomialRingsNs360.J.matrix_linear_eq_lem_7946

end PolynomialRingsNs360.C
