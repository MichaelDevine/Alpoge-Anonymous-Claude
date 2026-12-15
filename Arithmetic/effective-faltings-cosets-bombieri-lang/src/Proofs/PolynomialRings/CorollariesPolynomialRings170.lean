module
public import Proofs.AbelianHeights.CorollariesAbelianHeights592

@[expose] public section

noncomputable section

namespace Corollaries

open MvPolynomial CombinatoricsGraphPointsNs

def polynomialRingsDef_170 : CombinatoricsGraphPointsNs ℚ 2 where
  form := ![X 0 ^ 2 + X 1 ^ 2, X 1 ^ 2]
  homogeneous := by
    intro e
    fin_cases e
    · exact (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
    · exact isHomogeneous_X_pow 1 2
  val_fld_5852 := by
    intro x h
    have h0 := h 0
    have h1 := h 1
    simp at h0 h1
    funext e
    fin_cases e
    · simpa [h1] using h0
    · simpa using h1

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d)

theorem polynomial_rings_eq_lem_5664 (i : ℕ) (x : Fin 2 → AlgebraicClosure F) :
    (fun e => aeval x (f.mvpolyPolyMvpolyDef_16 i e)) = f.abelianHeightsDef_250^[i] x := by
  induction i with
  | zero => funext e; simp [mvpolyPolyMvpolyDef_16]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext e
    simp only [mvpolyPolyMvpolyDef_16, abelianHeightsDef_250, aeval_bind₁]

theorem polynomial_rings_ne_zero_lem_478 (i : ℕ) {x : Fin 2 → AlgebraicClosure F} (hx : x ≠ 0) :
    f.abelianHeightsDef_250^[i] x ≠ 0 := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fun h => ih (f.val_fld_5852 _ fun e => congrFun h e)

theorem abs_eq_lem_294 (i : ℕ) (e : Fin 2) : (f.mvpolyPolyMvpolyDef_16 i e).IsHomogeneous (d ^ i) := by
  induction i generalizing e with
  | zero => simpa [mvpolyPolyMvpolyDef_16] using isHomogeneous_X F e
  | succ i ih =>
    have := (f.homogeneous e).aeval (f.mvpolyPolyMvpolyDef_16 i) ih
    simpa [mvpolyPolyMvpolyDef_16, pow_succ, aeval_eq_bind₁] using this

theorem abelian_heights_eq_lem_876 {A : Type*} [CommRing A] [Algebra F A] (G : MvPolynomial (Fin 2) F) (a : A) :
    Polynomial.aeval a (polynomial_rings_eq_of_mvpoly_poly_lem_1040 G) = aeval ![a, 1] G := by
  have h : (fun e => Polynomial.aeval a ((![Polynomial.X, 1] : Fin 2 → Polynomial F) e)) =
      ![a, 1] := by
    ext e; fin_cases e <;> simp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_1040, ← AlgHom.comp_apply, comp_aeval, h]

theorem mvpoly_poly_eq_lem_2026 (G : MvPolynomial (Fin 2) F) (a : F) : (polynomial_rings_eq_of_mvpoly_poly_lem_1040 G).eval a = eval ![a, 1] G := by
  rw [← Polynomial.coe_aeval_eq_eval, abelian_heights_eq_lem_876]
  rfl

theorem mvpoly_poly_eq_lem_864 {K : Type*} [CommRing K] {G : MvPolynomial (Fin 2) K} {m : ℕ}
    (hG : G.IsHomogeneous m) (c : K) (x : Fin 2 → K) : eval (c • x) G = c ^ m * eval x G := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' : s 0 + s 1 = m := by
    have := hG (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, ← hs', pow_add]
  ring

namespace CombinatoricsGraphPointsNs

theorem polynomial_rings_ne_zero_lem_194 {x : Fin 2 → F} (hx : x ≠ 0) : f.apply x ≠ 0 := by
  intro h
  have h0 := f.val_fld_5852 (algebraMap F (AlgebraicClosure F) ∘ x) fun e => by
    rw [MvPolynomial.aeval_algebraMap_apply]
    simpa [apply] using congrArg (algebraMap F (AlgebraicClosure F)) (congrFun h e)
  exact hx (funext fun e => (algebraMap F (AlgebraicClosure F)).injective (by
    simpa using congrFun h0 e))

theorem abs_ne_zero_lem_134 {x : Fin 2 → F} (hx : x ≠ 0) (k : ℕ) : f.apply^[k] x ≠ 0 := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact f.polynomial_rings_ne_zero_lem_194 ih

theorem polynomial_rings_eq_lem_5564 (c : F) (x : Fin 2 → F) (k : ℕ) :
    f.apply^[k] (c • x) = c ^ d ^ k • f.apply^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext e
    simp only [apply, Pi.smul_apply, smul_eq_mul, mvpoly_poly_eq_lem_864 (f.homogeneous e),
      pow_succ, pow_mul]

end CombinatoricsGraphPointsNs

theorem coprime_prop_lem_24 (β : F) (i : ℕ) :
    IsCoprime (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β i)) (polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyMvpolyDef_16 i 1)) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed
    (K := AlgebraicClosure F) _ _ _).2 ?_
  intro a
  by_contra h
  push Not at h
  obtain ⟨h0, h1⟩ := h
  rw [abelian_heights_eq_lem_876] at h0 h1
  have coeff_ne_zero_of_val_lem : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  apply polynomial_rings_ne_zero_lem_478 f i coeff_ne_zero_of_val_lem
  rw [← polynomial_rings_eq_lem_5664]
  funext e
  fin_cases e
  · simpa [mvpolyPolyDef_956, h1] using h0
  · simpa using h1

end Corollaries
