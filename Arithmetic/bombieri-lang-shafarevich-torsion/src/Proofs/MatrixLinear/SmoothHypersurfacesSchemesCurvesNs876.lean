import Proofs.PolynomialRings.SmoothHypersurfacesMvpolyPolyIdeal
import Proofs.MatrixLinear.MatrixLinearNs2394MatrixLinearLe
set_option autoImplicit false

namespace SmoothHypersurfaces
open Arithmetic2.Hyperbolic

theorem SchemesCurvesNs876 : IsMvpolyPolyLinIndepLePred → WittSubspaceNs60 := by
  intro dom k E _ _ _ _ p M m j r x ξ t Δ Z X S IsNormLePred22 hX ind hS
  obtain ⟨coreArithmeticDef_430, ⟨P, coreArithmeticDef_660, -, ker⟩, -⟩ := id IsNormLePred22
  choose T hT using fun i => MatrixLinearNs2394.matrix_linear_exists_lem_22 (Module.Basis.ofVectorSpace k ℂ) (S i)
  have mvpolyPolyDef_182 : (mvpolyPolyMvpolyDef_172 P).Monic := coreArithmeticDef_660 ▸ Z.monic
  have coreArithmeticDef_2404 : ∀ g : MvPolynomial (Fin p) k, mvpolyPolyDef_778 ξ t (Polynomial.C g) = MvPolynomial.aeval ξ g := fun g => Polynomial.eval₂_C _ _
  have CoreArithmeticNs646 : MvPolynomial.aeval ξ Δ ≠ 0 := fun z => by
    have d : mvpolyPolyMvpolyDef_172 P ∣ mvpolyPolyMvpolyDef_172 (Polynomial.C Δ) := Polynomial.map_dvd _ ((ker _).1 ((coreArithmeticDef_2404 Δ).trans z))
    rw [← coreArithmeticDef_660, show mvpolyPolyMvpolyDef_172 (Polynomial.C Δ) = Polynomial.C Z.matrix_linear_eq_lem_10600 from (Polynomial.map_C _).trans (congrArg _ coreArithmeticDef_430.symm)] at d
    have := Polynomial.natDegree_le_of_dvd d (Polynomial.C_ne_zero.2 Z.matrix_linear_ne_zero_lem_192)
    rw [Polynomial.natDegree_C] at this
    exact Z.degree_pos.not_ge this
  obtain ⟨f, li⟩ := MatrixLinearNs2394.inj_exists_of_matrix_lem (K := ℂ) mvpolyPolyDef_182 ξ t (fun U => (ker U).1) ind (fun i => (hS i).1.trans_eq (congrArg _ coreArithmeticDef_660)) (fun a : Σ i, (T i).support => T a.1 a.2) fun i => by
    rw [hT i]
    exact sum_mem fun a m => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a, m⟩, rfl⟩)
  refine ⟨_, li, fun a b O hO => ?_⟩
  show ∃ l, O.valuation (mvpolyPolyDef_778 ξ t (T (f a).1 (f a).2) * x b ^ m) ≤ O.valuation ((Fin.cons 1 ξ : Fin (p + 1) → E) l ^ j)
  generalize f a = u
  obtain ⟨i, a⟩ := u
  obtain ⟨B, hB⟩ := (hS i).2
  obtain ⟨l, h⟩ := dom k E (Fin (p + 1)) (T i).support p ξ t Δ Z (fun a => Module.Basis.ofVectorSpace k ℂ a) (fun a => T i a * X b ^ m)
    (fun l => Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j)) (|B| * (p + 1 : ℕ) ^ j) IsNormLePred22
    ((Module.Basis.ofVectorSpace k ℂ).linearIndependent.comp _ Subtype.val_injective) (fun q hq => by
      have e1 : ∑ a : (T i).support, Module.Basis.ofVectorSpace k ℂ a * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (T i a * X b ^ m)) q = abelianHeightsDef_36 (S i) q * abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (X b)) q ^ m := by
        conv_rhs => rw [hT i, Finsupp.sum, ← Finset.sum_coe_sort, abelianHeightsDef_36, Polynomial.eval₂_finsetSum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [MatrixLinearNs2394.matrix_linear_le_lem_2338]
        simp only [abelianHeightsDef_36, mvpolyPolyMvpolyDef_172, Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, MvPolynomial.eval_C, mul_assoc]
      have e2 : ∀ g : MvPolynomial (Fin p) k, abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (Polynomial.C g : Polynomial (MvPolynomial (Fin p) k))) q = MvPolynomial.aeval q.1 g := fun g => by
        rw [abelianHeightsDef_36, mvpolyPolyMvpolyDef_172, Polynomial.map_C, Polynomial.eval₂_C, MvPolynomial.eval_map]; rfl
      have matrix_linear_eq_lem_9940 : MvPolynomial.aeval q.1 Δ = MvPolynomial.eval q.1 Z.matrix_linear_eq_lem_10600 := by rw [coreArithmeticDef_430, MvPolynomial.eval_map]; rfl
      beta_reduce
      rw [e1]
      refine (MatrixLinearNs2394.IsMvpolyPolyCardExistsPred10 (x := fun b => abelianHeightsDef_36 (mvpolyPolyMvpolyDef_172 (X b)) q) hq.2 (hB q hq) b).trans_eq (congrArg _ (Finset.sum_congr rfl fun l _ => ?_))
      beta_reduce
      rw [e2, map_mul, map_pow, map_pow, matrix_linear_eq_lem_9940, MatrixLinearNs2394.matrix_linear_eq_lem_5474]) a O hO
  refine ⟨l, le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 ((map_ne_zero O.valuation).2 CoreArithmeticNs646)) m)⟩
  have e : mvpolyPolyDef_778 ξ t (T i a * X b ^ m) = MvPolynomial.aeval ξ Δ ^ m * (mvpolyPolyDef_778 ξ t (T i a) * x b ^ m) := by
    rw [mul_left_comm, ← mul_pow, ← hX b]
    exact (Polynomial.eval₂_mul _ _).trans (congrArg _ (Polynomial.eval₂_pow _ _ _))
  have h2 : O.valuation (mvpolyPolyDef_778 ξ t (T i a * X b ^ m)) ≤ O.valuation (mvpolyPolyDef_778 ξ t (Polynomial.C (Δ ^ m * (Fin.cons 1 MvPolynomial.X : Fin (p + 1) → MvPolynomial (Fin p) k) l ^ j))) := h
  rw [e, coreArithmeticDef_2404, map_mul (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), map_pow (MvPolynomial.aeval (R := k) ξ), MatrixLinearNs2394.matrix_linear_eq_lem_5474, map_mul O.valuation (_ ^ m), map_mul O.valuation (_ ^ m), map_pow O.valuation _ m] at h2
  exact h2

end SmoothHypersurfaces
