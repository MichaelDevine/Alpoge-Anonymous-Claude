import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.MatrixLinear.ProjectiveVarietiesMatrixLinearEqPart8
import Proofs.MatrixLinear.MatrixLinearNs648Ext
import Proofs.MatrixLinear.MatrixLinearNs2652Lift
set_option autoImplicit false

open MvPolynomial

namespace ProjectiveVarieties.E
open MatrixLinearNs2652

theorem polynomial_rings_eq_lem_5168 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsInjExistsPred18 := fun o _ N n d a b e e' A L J _ _ _ ι Z G i IsConvexMeasureExistsPred82 _ => by
  refine ⟨fun ⟨P, P', q, h⟩ k _ _ φ => ?_, fun γ nN ⟨c1, c2⟩ => ?_⟩
  · let _ := ι.toAlgebra
    obtain ⟨ψ, hψ⟩ := MatrixLinearNs648.ext (B := integralClosure A L) (fun x y u => i (congrArg Subtype.val u)) φ
    exact matrix_linear_eq_zero_of_matrix_sum_lem q (fun m => ⟨(h m).1, fun j => ⟨int IsConvexMeasureExistsPred82 ((h m).2 j).1, int IsConvexMeasureExistsPred82 ((h m).2 j).2⟩⟩) ψ hψ
  have tensorPower : ∀ {k : Type} [Field k] (φ : A →+* k) {x : Fin N → k} {l : Fin N} (m : ℕ), x l ≠ 0 →
      eval₂ φ x (X l ^ m : CombinatoricsGraphNs8 N A) ≠ 0 := fun φ x l m h => by
    rw [eval₂_pow, eval₂_X]
    exact pow_ne_zero m h
  have matrix_linear_le_lem_2338 : IdealStruct78 (N - (n + 1)) G := fun k _ φ x on => by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
    obtain ⟨h, h1, m, -, h2⟩ := (c2 l).1
    choose h₀ e₀ using fun u => lift IsConvexMeasureExistsPred82 (h1 u).1.2
    have z := on.2 _ (ideal_prime_eq_zero_lem i IsConvexMeasureExistsPred82 h2 (H₀ := G) (f₀ := X l ^ m - ∑ u, h₀ u * mvpolyPolyMvpolyDef G u.1 u.2) (fun _ => rfl)
      (by simp only [map_sub, map_pow, map_X, map_sum, map_mul, e₀, matrix_det_deriv_eq_zero_lem]))
    rw [eval₂_sub, sub_eq_zero, eval₂_sum] at z
    obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (z ▸ tensorPower φ m hl)
    exact ⟨u.1, u.2, h₀ u, fun j => ideal_prime_eq_zero_lem i IsConvexMeasureExistsPred82 ((h1 u).2 j) (fun _ => rfl) (by rw [map_mul, e₀]; rfl), hu⟩
  choose γ₀ e₀ using fun l S => lift IsConvexMeasureExistsPred82 (c1 l S).2.2
  refine ⟨matrix_linear_le_lem_2338, γ₀, e₀, (o.val_fld_4662 N n a b e' A J G γ₀ matrix_linear_le_lem_2338 nN fun l S => IsHomogeneous.of_map i
    ((e₀ l S).symm ▸ (c1 l S).1)).2 fun k _ φ x on => ?_⟩
  obtain ⟨l, hl⟩ := Function.ne_iff.1 on.1
  refine ⟨by_contra fun z => ?_, fun s κ μ l₁ l₂ S S' => ?_⟩
  · obtain ⟨m, -, h⟩ := (c2 l).2.1
    refine tensorPower φ m hl (matrix_det_eq_lem_252 (H := Sum.elim G fun u : Fin N × _ => γ₀ u.1 u.2) ?_ _ (ideal_prime_eq_zero_lem i IsConvexMeasureExistsPred82 h ?_ (by rw [map_pow, map_X])))
    · rintro (j | u)
      · exact on.2 _ (Ideal.subset_span ⟨j, rfl⟩)
      · exact by_contra fun w => z ⟨u.1, u.2, w⟩
    · rintro (j | u)
      exacts [rfl, e₀ _ _]
  · obtain ⟨m, -, h⟩ := (c2 l).2.2 s κ μ l₁ l₂ S S'
    have z := on.2 _ (ideal_prime_eq_zero_lem i IsConvexMeasureExistsPred82 h (H₀ := G) (f₀ := X l ^ m * rel e' γ₀ (G ∘ s) κ μ l₁ l₂ S S') (fun _ => rfl) (by
      rw [map_mul, map_pow, map_X, MatrixLinearNs1954.matrix_linear_eq_lem_116 o.cramer]
      simp only [e₀]
      rfl))
    rw [eval₂_mul] at z
    exact (mul_eq_zero.1 z).resolve_left (tensorPower φ m hl)

end ProjectiveVarieties.E
