import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906Part2

section

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
open PolynomialRingsNs1930.AbelianHeightsNs338

namespace CoreArithmeticNs2590
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem polynomial_rings_prop_of_mvpoly_poly_lem_858 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem matrix_linear_eq_lem_3638 {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    mvpolyPolyMvpolyDef (M.map f) τ i l = f (mvpolyPolyMvpolyDef M τ i l) :=
  polynomial_rings_prop_of_mvpoly_poly_lem_858 f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : ComplexAnalyticNs64 σ s s' r)
  (z : WittSubspaceNs788 (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem matrix_lt_lem_110 : κ.forms (z.map f) = (κ.forms z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [ComplexAnalyticNs64.forms, WittSubspaceNs788.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem core_arithmetic_eq_lem_15486 (i : Fin (s + r + 1)) : κ.wittSubspaceDef_14 (z.map f) i = f (κ.wittSubspaceDef_14 z i) := by
  unfold ComplexAnalyticNs64.wittSubspaceDef_14
  rw [matrix_lt_lem_110, polynomial_rings_prop_of_mvpoly_poly_lem_858]

omit [Fintype σ] [DecidableEq σ] in
theorem polynomial_rings_prop_lem_1152 : κ.ArtinGaloisStruct12 (z.map f) = f (κ.ArtinGaloisStruct12 z) := by
  unfold ComplexAnalyticNs64.ArtinGaloisStruct12
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_eq_lem_446 (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem matrix_eq_lem_582 (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [WittSubspaceNs788.map]

end CoreArithmeticNs2590

open CoreArithmeticNs2590 in
theorem abs_lt_lem_194 : CoreArithmeticNs2590 := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨core_arithmetic_eq_lem_15486 f κ z, polynomial_rings_prop_lem_1152 f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [ComplexAnalyticNs64.wittSubspaceDef_20, matrix_eq_lem_446, core_arithmetic_eq_lem_15486, polynomial_rings_prop_lem_1152, matrix_lt_lem_110, matrix_linear_eq_lem_3638, matrix_eq_lem_582, polynomial_rings_prop_of_mvpoly_poly_lem_858,
          apply_ite f, map_ofNat]
  · simp [ComplexAnalyticNs64.wittSubspaceDef_534, matrix_eq_lem_446, core_arithmetic_eq_lem_15486, map_prod]

end ExplicitBounds.PolynomialRingsNs1930.PolynomialRingsNs52
