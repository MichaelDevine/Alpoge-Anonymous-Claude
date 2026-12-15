import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.ArtinGalois.WMatrixLinearEq

set_option autoImplicit false
namespace UniformPoints2.MatrixLinearNs1022.W
open Set
open UniformPoints2.W (AbelianHeightsNs314 E AbelianHeightsNs490 CoreArithmeticNs1002)
theorem mvpoly_poly_card_mem_lem_8 (s : ℕ) : 2 ^ (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) + (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) * (s ^ 4 + 1 + (s ^ 4 + 1)) ≤ E (100 ^ 1) s := by
  have t : AbelianHeightsNs314 7 3 s (s ^ 4 + 1) := .computable_eq_lem_30 (.pow .coreArithmeticDef_56 .abelian_heights_le_lem_14)
  have n : AbelianHeightsNs314 7 7 s (s + s * (s * ((s ^ 4 + 1) * (s ^ 4 + 1)))) := .add (.coreArithmeticDef_56 le_rfl) (.mul (.coreArithmeticDef_56 le_rfl) (.mul (.coreArithmeticDef_56 le_rfl) (.mul t t)))
  exact AbelianHeightsNs314.mono (j := 9) (.add (.pow .abelian_heights_le_lem_14 n) (.mul n (AbelianHeightsNs314.add t t).mono))
theorem core_arithmetic_eq_lem_9850 (val_iff_lem_160 : UniformBounds.IsMatrixLinearExistsPred558) (core_arithmetic_eq_lem_24382 : UniformPoints2.W.IsProdLePred8) (matrix_linear_ne_zero_lem_208 : UniformPoints2.W.IsPolynomialRingsExistsPred174) : UniformPoints2.W.IsPolynomialRingsExistsPred40 := by
  refine ⟨_, mvpoly_poly_card_mem_lem_8, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ ξ top cs x1 rel IsNormLePred22
  obtain ⟨μ, _, w, val_fld_852, r1, r2, matrix_linear_le_lem_238⟩ := convexMeasureDef_26 (n := s ^ 4) ξ
  replace val_fld_852 := val_fld_852.trans_le (Nat.add_le_add cs (Nat.mul_le_mul cs (Nat.mul_le_mul_right _ cs)))
  obtain ⟨x, e, matrix_linear_le_lem_1950, ch⟩ := prods_2 w
  have d := core_arithmetic_eq_lem_24382 k K
  have d1 : ∀ a, AbelianHeightsNs490 k ξ 1 ![ξ a] := ((d ι ι ξ ξ 1 1).2.1 ((d ι ι ξ ξ 1 1).1 (subset_insert _ _))).2.1
  have d2 : ∀ a p, AbelianHeightsNs490 k ξ (p * 1) ![ξ a ^ p] := fun a => ((d ι ι ξ ξ 1 1).2.2.2 _ _ (d1 a) (d1 a)).2.2.2
  have d3 : ∀ i, AbelianHeightsNs490 k ξ (s ^ 4 + 1 + (s ^ 4 + 1)) ![w i] := fun i => by
    rcases matrix_linear_le_lem_238 i with ⟨a, h⟩ | ⟨a, b, p, l, q, l', h⟩ <;> rw [h]
    · exact ((d ι (Fin 1) ξ _ 1 _).2.1 (d1 a)).1 (by omega)
    · exact ((d ι (Fin 1) ξ _ _ _).2.1 ((d ι ι ξ ξ _ _).2.2.2 _ _ (d2 a p) (d2 b q)).2.1).1 (by omega)
  have core_arithmetic_le_lem_3474 := ((d ι (Finset μ) ξ _ _ 1).2.1 ((d ι μ ξ w _ 0).2.2.1 d3).2).2.2 _ x ((d (Finset μ) _ _ x 0 0).1 (e.le.trans (subset_insert _ _)))
  refine ⟨_, le_add_right (Nat.pow_le_pow_right two_pos val_fld_852), x, r1.trans matrix_linear_le_lem_1950, ((d ι _ ξ x _ _).2.1 core_arithmetic_le_lem_3474).1 ((mul_one _).trans_le (le_add_left (Nat.mul_le_mul_right _ val_fld_852))),
    fun m g h => matrix_linear_ne_zero_lem_208 k K fg σ z D polynomial_rings_iff_lem_218 ι ξ top s m g x1 rel IsNormLePred22 fun O u y i artin_galois_exists_lem_586 c => ?_⟩
  obtain ⟨b, matrix_linear_eq_lem_4104, IsCoreArithmeticLePred324, hb⟩ := ch O
  have artinGaloisDef_1218 := (val_iff_lem_160 k K fg σ O u i artin_galois_exists_lem_586).2.1
  rcases c with ⟨c1, c2, matrix_linear_eq_lem_12938⟩ | c
  · choose J matrix_eq_zero_lem_168 using fun a => hb (y a) (r1 (c2 (mem_range_self a))) (matrix_linear_eq_lem_12938.1 a)
    obtain rfl : (fun a => x (J a) / x b) = y := funext matrix_eq_zero_lem_168
    exact h O b J ⟨⟨matrix_linear_eq_lem_4104, IsCoreArithmeticLePred324, u, i, artin_galois_exists_lem_586, fun j n => hb _ (r1 (c1 j n)) (artinGaloisDef_1218 j)⟩, .inl matrix_linear_eq_lem_12938⟩
  · have zmodZmodDef_172 : ∀ j, u j ∈ range w := fun j => by
      obtain ⟨a, a', p, l, q, l', h⟩ := c j
      exact h ▸ r2 a a' p l q l'
    choose J matrix_eq_zero_lem_168 using fun a => hb (u a) (zmodZmodDef_172 a) (artinGaloisDef_1218 a)
    obtain rfl : (fun a => x (J a) / x b) = u := funext matrix_eq_zero_lem_168
    exact h O b J ⟨⟨matrix_linear_eq_lem_4104, IsCoreArithmeticLePred324, _, i, artin_galois_exists_lem_586, fun j _ => ⟨J j, rfl⟩⟩, .inr ⟨range_subset_iff.2 fun j => matrix_linear_le_lem_1950 (zmodZmodDef_172 j), i, artin_galois_exists_lem_586⟩⟩
end UniformPoints2.MatrixLinearNs1022.W
