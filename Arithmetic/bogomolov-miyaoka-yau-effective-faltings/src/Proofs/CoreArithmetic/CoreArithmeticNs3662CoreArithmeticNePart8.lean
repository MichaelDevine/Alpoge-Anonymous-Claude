import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem core_arithmetic_ne_lem_92 (hC : ArtinGaloisStruct412) (P : Place k F) {z : F}
    (hz : P.nat_deg_exists_lem z = 1) (c : k) : z ≠ algebraMap k F c := by
  intro hc
  by_cases h0 : c = 0
  · rw [hc, h0, map_zero, P.artin_galois_eq_zero_lem_4] at hz
    exact absurd hz (by norm_num)
  · rw [hc, hC k F P c h0] at hz
    exact absurd hz (by norm_num)

private theorem core_arithmetic_prop_lem_2844 (hX : SumStruct90) (hR : ArtinGaloisStruct296) (P : Place k F) {t : F}
    (ht : P.nat_deg_exists_lem t = 1) (D : Derivation k F F) (hD : D t = 1) {f : F} (hf : P.suppSumProdDef 0 f) :
    P.suppSumProdDef 0 (D f) := by
  have h := (hX k F P t (D.restrictScalars ℤ) 0 ht (fun c => by simp)).1
  have h1 : (D.restrictScalars ℤ) t ∈ P.R := by
    rw [Derivation.restrictScalars_apply, hD]
    exact P.R.one_mem
  exact (hR k F P _).mp (h.mpr h1 f ((hR k F P f).mpr hf))

private theorem core_arithmetic_eq_lem_8162 (hX : SumStruct90) (hO : ArtinGaloisStruct190) (hM : ArtinGaloisStruct316)
    (hE : IsLinearRecurrenceLtPred6) (hC : ArtinGaloisStruct412) (hR : ArtinGaloisStruct296) (Φ : Frame k F) (P : Place k F) {z t : F}
    (hz : P.nat_deg_exists_lem z = 1) (ht : P.nat_deg_exists_lem t = 1) : P.nat_deg_exists_lem (Φ.D z) = P.nat_deg_exists_lem (Φ.D t) := by
  obtain ⟨PolynomialRingsNs280, h_step_hyp_24056⟩ := hE k F t (core_arithmetic_ne_lem_92 hC P ht)
  obtain ⟨CombinatoricsGraphNs140, hDz⟩ := hE k F z (core_arithmetic_ne_lem_92 hC P hz)
  have hΦ : Φ.D z = Φ.D t * PolynomialRingsNs280 z := by
    conv_lhs => rw [hO k F PolynomialRingsNs280 Φ.D t h_step_hyp_24056]
    rw [Derivation.smul_apply, smul_eq_mul]
  have mvpoly_poly_tot_deg_le_lem_206 : PolynomialRingsNs280 z * CombinatoricsGraphNs140 t = 1 := by
    have h := congrArg (fun d : Derivation k F F => d t) (hO k F CombinatoricsGraphNs140 PolynomialRingsNs280 z hDz)
    simp only [Derivation.smul_apply, smul_eq_mul] at h
    rw [← h, h_step_hyp_24056]
  have h_step_hyp_21172 : PolynomialRingsNs280 z ≠ 0 := left_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206
  have matrix_linear_exists_lem_1318 : CombinatoricsGraphNs140 t ≠ 0 := right_ne_zero_of_mul_eq_one mvpoly_poly_tot_deg_le_lem_206
  have h_ne_zero_hyp_186 : P.suppSumProdDef 0 (PolynomialRingsNs280 z) :=
    core_arithmetic_prop_lem_2844 hX hR P ht PolynomialRingsNs280 h_step_hyp_24056 (Or.inr (by rw [hz]; norm_num))
  have hgt : P.suppSumProdDef 0 (CombinatoricsGraphNs140 t) :=
    core_arithmetic_prop_lem_2844 hX hR P hz CombinatoricsGraphNs140 hDz (Or.inr (by rw [ht]; norm_num))
  have hsum : P.nat_deg_exists_lem (PolynomialRingsNs280 z) + P.nat_deg_exists_lem (CombinatoricsGraphNs140 t) = 0 := by
    rw [← hM k F P _ _ h_step_hyp_21172 matrix_linear_exists_lem_1318, mvpoly_poly_tot_deg_le_lem_206, P.artin_galois_eq_zero_lem_10 hM]
  have h1 := (P.matrix_linear_iff_lem_570 h_step_hyp_21172).mp h_ne_zero_hyp_186
  have h2 := (P.matrix_linear_iff_lem_570 matrix_linear_exists_lem_1318).mp hgt
  have hD0 : Φ.D t ≠ 0 := Φ.matrix_linear_ne_zero_lem_434 hC hE hO P ht
  rw [hΦ, hM k F P _ _ hD0 h_step_hyp_21172]
  omega

theorem core_arithmetic_eq_lem_12846 : IsArtinGaloisEqPred444 := by
  intro hX _ hO hM hP hF hE _ hC hR k F _ _ _ _ Φ P z hz
  unfold Frame.K
  rw [SchemesCurvesNs8.matrix_linear_eq_of_supp_lem_20 _ (hF k F Φ)]
  rw [core_arithmetic_eq_lem_8162 hX hO hM hE hC hR Φ P (P.matrix_linear_exists_lem_1188 hP) hz]

end Arithmetic2.CoreArithmeticNs3662
