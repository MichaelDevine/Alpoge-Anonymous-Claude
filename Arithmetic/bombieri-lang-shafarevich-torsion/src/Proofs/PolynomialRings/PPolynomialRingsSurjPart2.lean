import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.ArtinGalois.PAbelianHeights16Part2
import Proofs.PolynomialRings.PolynomialRingsNs1214PolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1214MvpolyPolySupp
set_option autoImplicit false

namespace MatrixLinearNs2554.P
end MatrixLinearNs2554.P
namespace CoreArithmeticNs1970.P
open MatrixLinearNs2554 MatrixLinearNs2554.P
variable [MatrixLinearNs16]
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs MatrixLinearNs2160 PolynomialRingsNs1172 Arithmetic2.V.EffectiveForm Sum
open Fintype (card)

theorem PolynomialRingsNs388.polynomial_rings_prop_of_surj_lem {σ τ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} {t' : τ → K} (g : τ → σ) (s : g.Surjective) (l : e ≤ e')
    (h : ∀ a, t' a = t (g a)) : Exceptional e t → Exceptional e' t' := fun ⟨H, a, b, c⟩ =>
  ⟨rename (Function.surjInv s) H, (map_ne_zero_iff _ (rename_injective _ (Function.injective_surjInv s))).2 a,
    (matrixLinearDef_486 τ τ e e' _ 0).1 l ((matrixLinearDef_486 σ τ e 0 H 0).2.2.2.2.2.2.2.2.2.1 b _), by
      rw [aeval_rename, ← c]
      exact congrArg (aeval · H) (_root_.funext fun i => (h _).trans (congrArg t (Function.surjInv_eq s i)))⟩
theorem PolynomialRingsNs388.matrix_linear_le_lem_2338 {M κ δ l : ℕ} {D : PolynomialRingsNs2078 M κ δ} {z : MatrixLinearStruct196 M} (h : z ∈ D.P l) {c : PolynomialRingsStruct12} (n : (c : ArtinGaloisStruct462) ≠ 0) : (c : ArtinGaloisStruct462) • z ∈ D.P l :=
  ⟨smul_ne_zero n h.1, MatrixLinearNs2160.ArtinGaloisNs2846.ideal_eq_zero_lem_14 D.hom h.2.1 _, fun j => (h.2.2.1 j).elim fun q e => ⟨c * q, by rw [Pi.smul_apply, e]; rfl⟩, D.polynomial_rings_eq_lem_1114 n h.2.2.2⟩
attribute [local irreducible] T in
theorem abs_eq_lem_1508 : CoreArithmeticNs2920 := fun M κ δ k j G U D R _ _ e le => by
  refine ⟨⟨Fin.elim0, Fin.elim0, (·.elim0), mt (PolynomialRingsNs388.polynomial_rings_prop_of_surj_lem inl (by rintro (a | p); exacts [⟨a, rfl⟩, p.1.elim0]) le fun _ => rfl) R.gen⟩,
    fun l x ⟨c, y, hy, ne⟩ => ?_⟩
  have witt_subspace_eq_lem_336 := Fintype.card_le_of_embedding R.S
  have core_arithmetic_exists_lem_182 := Fintype.card_le_of_embedding R.e
  have matrix_linear_ne_zero_lem_334 := R.le
  simp only [Fintype.card_fin, add_le_add_iff_right] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
  have core_arithmetic_exists_lem_1208 := Nat.mul_le_mul_left l core_arithmetic_exists_lem_182
  obtain ⟨Γ, d, matrixLinearDef_936, g1, g2, coreArithmeticDef_2204⟩ := not_not.1 (mt (B.PolynomialRingsNs1214.mvpoly_poly_eq_lem (ν := κ) (Y := {x | ¬ _}) B.PolynomialRingsNs1214.mvpolyPolySuppDef_10 ne (k := e + k + (l + 1) * M) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, add_mul]; omega)) fun ⟨x, m, h⟩ => m h)
  obtain ⟨matrix_linear_le_lem_2040, d', polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400⟩ := R.off
  refine ⟨R.Δ * rename R.e (map (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) Γ), ⟨fun m => (D.prime.mem_or_mem m).elim matrix_linear_le_lem_2040 fun m =>
    matrixLinearDef_936 ((map_eq_zero_iff _ (map_injective _ (RingHom.injective _))).1 (R.ind _ m)), d' + d,
      tensorLiouvilleDef_134 1 12 ((Le.coreArithmeticDef_56 (core_arithmetic_le_lem_5026 12)).add (.coreArithmeticDef_56 g2)), core_arithmetic_le_lem_1400.mul (g1.map _).rename_isHomogeneous⟩, fun z m n => ?_⟩
  choose r hr using m.2.2.1
  obtain rfl : z = algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462 ∘ r := _root_.funext hr
  rw [map_mul, mul_ne_zero_iff, eval_rename, Function.comp_assoc, ← map_eval, map_ne_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)] at n
  obtain ⟨abelianHeightsDef_526, ex⟩ := not_not.1 fun m => coreArithmeticDef_2204 (r ∘ R.e) m n.2
  replace abelianHeightsDef_526 : r (R.e 0) ≠ 0 := abelianHeightsDef_526
  have i0 : (((r (R.e 0))⁻¹ : PolynomialRingsStruct12) : ArtinGaloisStruct462) ≠ 0 := (map_ne_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).2 (inv_ne_zero abelianHeightsDef_526)
  have e1 : (fun l => ((r l / r (R.e 0) : PolynomialRingsStruct12) : ArtinGaloisStruct462)) = (((r (R.e 0))⁻¹ : PolynomialRingsStruct12) : ArtinGaloisStruct462) • (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462 ∘ r) :=
    _root_.funext fun l => congrArg Subtype.val (div_eq_inv_mul _ _)
  refine ⟨Fin.snoc c (r (R.e 0)), Fin.snoc y fun l => r l / r (R.e 0), fun i => ?_, mt (PolynomialRingsNs388.polynomial_rings_prop_of_surj_lem
    (Sum.elim (fun a => inr (.last l, a)) (Sum.map id fun p => (p.1.castSucc, p.2))) ?_ le_rfl ?_) ex⟩
  · induction i using Fin.lastCases with
    | cast i => simpa only [Fin.snoc_castSucc] using hy i
    | last =>
      simp only [Fin.snoc_last, e1]
      exact ⟨(map_ne_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).2 abelianHeightsDef_526, (smul_inv_smul₀ ((map_ne_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).2 abelianHeightsDef_526) _).symm, PolynomialRingsNs388.matrix_linear_le_lem_2338 m i0,
        div_self abelianHeightsDef_526, (B.PolynomialRingsNs1214.polynomial_rings_eq_of_mvpoly_poly_lem_856 core_arithmetic_le_lem_1400 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ i0) n.1)⟩
  · rintro (a | ⟨i, a⟩)
    · exact ⟨inr (inl a), rfl⟩
    exact i.lastCases ⟨inl a, rfl⟩ fun i => ⟨inr (inr (i, a)), rfl⟩
  rintro (a | a | ⟨i, a⟩) <;> simp [primeDef_258]

end CoreArithmeticNs1970.P
