import Proofs.PolynomialRings.EffectiveFormFinrankLePred56
import Proofs.PolynomialRings.PolynomialRingsNs918PolynomialRingsEq
import Proofs.CoreArithmetic.CoreArithmeticNs3418MatrixDetLe
set_option autoImplicit false

namespace SmoothHypersurfaces.EffectiveForm.CoreArithmeticNs3418
open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918
variable (K : ArtinGaloisNs206) {Γ : CoreArithmeticNs2664} {p : Γ.α → ℕ}
include K
theorem core_arithmetic_eq_lem_90 {F : Γ.α → ℂ} (h : WittSubspaceNs282 Γ F) : WittSubspaceNs282 Γ fun a => (F a)⁻¹ := by
  have f : WittSubspaceNs282 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => F z.1 := mvpolyPolyIdealDef_116 K (IsMvpolyPolyLtPred22 K Γ fun _ => Unit) h
  have s : WittSubspaceNs282 (Γ.polynomialRingsDef_562 fun _ => Unit) fun z => z.2 () := (core_arithmetic_eq_lem_4396 K (artin_galois_eq_zero_lem K Γ fun _ => Unit) (supp_coeff_eq_lem_16 _ ()) :)
  exact polynomial_rings_eq_lem_78 (polynomial_rings_iff_lem_110 K (eq K (core_arithmetic_le_lem_90 K f s) (lin_indep_iff_of_mvpoly_poly_lem K _)) (matrix_linear_eq_lem_6810 K (eq K f (absDef_12 K _)) (eq K s (absDef_12 K _)))) fun z => core_arithmetic_iff_lem_206 (z.2 ()) (F z.1)
theorem core_arithmetic_eq_lem_300 {F G : Γ.α → ℂ} (h : WittSubspaceNs282 Γ F) (h' : WittSubspaceNs282 Γ G) : WittSubspaceNs282 Γ fun a => F a / G a := polynomial_rings_eq_lem_5966 (core_arithmetic_le_lem_90 K h (core_arithmetic_eq_lem_90 K h')) fun a => div_eq_mul_inv (F a) (G a)
theorem matrix_det_eq_lem_2 {n : Γ.α → ℕ} (h : PolynomialRingsNs1072 Γ n) : WittSubspaceNs282 Γ fun a => ((n a : ℤ) : ℂ) := K.core_arithmetic_eq_lem_20320.2.1 Γ (fun a => (n a : ℤ)) (K.num.1 Γ n n h h).2.2.1
theorem matrix_det_eq_lem_252 (hp : PolynomialRingsNs1072 Γ p) {u : ∀ a, Fin (p a) → ℂ} (h : IsPolynomialRingsEqPred490 Γ u) : WittSubspaceNs282 Γ fun a => (Matrix.vandermonde (u a)).det := by
  have w := polynomial_rings_eq_lem_68 K Γ fun a => Fin (p a) × Fin (p a)
  obtain ⟨d1, d2⟩ := ((K.core_arithmetic_eq_lem_18274 (Γ.primeDef_258 fun a => Fin (p a) × Fin (p a)) (fun z => Fin (p z.1)) (fun z => Fin (p z.1)) fun _ => 0).2.2.2.2.1 fun z => z.2).1
    (polynomial_rings_eq_lem_96 K Γ fun a => Fin (p a) × Fin (p a))
  have a1 : WittSubspaceNs282 (Γ.primeDef_258 fun a => Fin (p a) × Fin (p a)) fun z => u z.1 z.2.2 - u z.1 z.2.1 := (mvpoly_poly_ideal_mem_lem_34 K (polynomial_rings_eq_lem_1446 K w h d2) (polynomial_rings_eq_lem_1446 K w h d1) :)
  have a2 : PolynomialRingsNs1076 (Γ.primeDef_258 fun a => Fin (p a) × Fin (p a)) fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2 := (norm_le_lem_1184 K (polynomial_rings_eq_lem_2428 K (polynomial_rings_eq_lem_3844 K d1) (supp_coeff_eq_lem_16 _ 1)) (polynomial_rings_eq_lem_3844 K d2) :)
  have a3 : WittSubspaceNs282 (Γ.primeDef_258 fun a => Fin (p a) × Fin (p a)) fun z => if (z.2.1 : ℕ) + 1 ≤ z.2.2 then u z.1 z.2.2 - u z.1 z.2.1 else 1 :=
    (K.core_arithmetic_eq_lem_20320.1 _ _ _ a1 (lin_indep_iff_of_mvpoly_poly_lem K _)).2.2.2.2.2 (fun z => (z.2.1 : ℕ) + 1 ≤ z.2.2) a2
  exact polynomial_rings_eq_lem_5966 (card_abs_prod_le_lem K (mvpolyPolyIdealDef_200 K (artinGaloisDef_1050 K hp) (artinGaloisDef_1050 K hp)) a3) fun a => matrix_det_le_of_prod_lem_2 (u a)
theorem det (hp : PolynomialRingsNs1072 Γ p) {M : ∀ a, Fin (p a) × Fin (p a) → ℂ} (h : IsPolynomialRingsEqPred490 Γ M) : WittSubspaceNs282 Γ fun a => (Matrix.of fun i j => M a (i, j)).det := by
  have w := polynomial_rings_eq_lem_68 K Γ fun a => Fin (p a) → Fin (p a)
  have w' := polynomial_rings_eq_lem_68 K (Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have i := polynomial_rings_eq_lem_96 K (Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) fun s => Fin (p s.1)
  have d : PolynomialRingsNs280 ((Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)).primeDef_258 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1)) fun r => r.1.2 r.2 :=
    (K.core_arithmetic_eq_lem_18274 ((Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)).primeDef_258 fun s => Fin (p s.1)) (fun r => Fin (p r.1.1)) (fun r => Fin (p r.1.1)) fun r => p r.1.1).2.2.2.2.2.1
      (fun r => r.1.2) (fun r => r.2) (coeffDef_22 K w' (polynomial_rings_eq_lem_96 K Γ fun a => Fin (p a) → Fin (p a)) :) i
  have d' : PolynomialRingsNs280 ((Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)).primeDef_258 fun s => Fin (p s.1)) (ι := fun r => Fin (p r.1.1) × Fin (p r.1.1)) fun r => (r.2, r.1.2 r.2) := coeffDef_30 K i d
  have m : ArtinGaloisNs82 Γ ((Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)).primeDef_258 fun s => Fin (p s.1)) fun r => r.1.1 := polynomial_rings_eq_of_matrix_lem_166 K w w'
  have hp' : PolynomialRingsNs1072 (Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) fun s => p s.1 := (coeffDef_22 K w hp :)
  have p0 := polynomial_rings_eq_lem_1446 K m h (v := fun r => (r.2, r.1.2 r.2)) d'
  have a1 : WittSubspaceNs282 (Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) fun s => ∏ j, M s.1 (j, s.2 j) := (card_abs_prod_le_lem K (artinGaloisDef_1050 K hp') p0 :)
  have a2 : WittSubspaceNs282 (Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) fun s => (Matrix.vandermonde fun j => (((s.2 j : ℕ) : ℤ) : ℂ)).det :=
    matrix_det_eq_lem_252 K (Γ := Γ.primeDef_258 fun a => Fin (p a) → Fin (p a)) (p := fun s => p s.1) hp' (u := fun s j => (((s.2 j : ℕ) : ℤ) : ℂ)) (matrix_det_eq_lem_2 K (polynomial_rings_eq_lem_3844 K d) :)
  have a3 : WittSubspaceNs282 Γ fun a => (Matrix.vandermonde fun j : Fin (p a) => (((j : ℕ) : ℤ) : ℂ)).det :=
    matrix_det_eq_lem_252 K hp (u := fun a j => (((j : ℕ) : ℤ) : ℂ)) (matrix_det_eq_lem_2 K (polynomial_rings_eq_lem_3844 K (polynomial_rings_eq_lem_96 K Γ fun a => Fin (p a))) :)
  have t : SchemesCurvesNs588 Γ fun a => Fin (p a) → Fin (p a) := ((K.core_arithmetic_eq_lem_18274 Γ (fun a => Fin (p a)) (fun a => Fin (p a)) p).2.2.1 (artinGaloisDef_1050 K hp)).2.1 hp
  exact polynomial_rings_eq_lem_5966 (core_arithmetic_eq_lem_300 K (matrix_linear_le_lem_2338 K t (core_arithmetic_le_lem_90 K a1 a2)) a3) fun a => matrix_det_sum_eq_lem (M a)
end SmoothHypersurfaces.EffectiveForm.CoreArithmeticNs3418

open PolynomialRingsNs1080.MatrixLinearNs1998 PolynomialRingsNs1080.PolynomialRingsNs918 in
theorem SmoothHypersurfaces.EffectiveForm.det_eq_lem_332 : ArtinGaloisNs206 → SmoothHypersurfaces.EffectiveForm.IsFinrankLePred56 := fun K =>
  ⟨fun _ _ _ h h' => ⟨polynomial_rings_iff_lem_110 K h h', IsSubmoduleAbsExistsPred2 K h h'⟩, fun _ _ _ h h' => ⟨CoreArithmeticNs3418.core_arithmetic_eq_lem_90 K h, CoreArithmeticNs3418.core_arithmetic_eq_lem_300 K h h'⟩,
    fun _ _ _ _ t => ⟨fun _ h => (PolynomialRingsStruct354 K t h :), fun _ h => (norm_exists_lem_136 K t h :)⟩, fun _ _ _ hp h => CoreArithmeticNs3418.det K hp h⟩
