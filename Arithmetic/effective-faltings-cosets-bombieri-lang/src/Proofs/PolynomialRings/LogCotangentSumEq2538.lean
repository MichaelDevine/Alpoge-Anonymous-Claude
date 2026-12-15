module
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836
public import Proofs.ArtinGalois.ArtinGaloisNs700PolynomialRingsMem
public import Proofs.SchemesCurves.ArtinGaloisNs700SumSumStruct2
public import Proofs.ArtinGalois.ArtinGaloisNs700ArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial

namespace ArtinGaloisNs700

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem sum_eq_lem_2538 (ω : PolynomialRingsNs1216 ρ) {E C L : Type} [Field E] [Field C] [Field L] [Algebra k C]
    [Algebra E C] [Algebra k L] [Algebra C L] [Algebra E L] [IsScalarTower k C L] [IsScalarTower E C L]
    {p : ℕ} (lam : Fin p → Fin ω.g → E) (o : Fin (r + 1)) (z : Fin (r + 1) → L) (D : L → L) (i : Fin p) :
    ∑ l, aeval z (∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)) * D (z l) =
      ∑ a, lam i a • ω.value_2 a o z D := by
  simp only [PolynomialRingsNs1216.value_2, map_sum, map_smul, aeval_map_algebraMap, Finset.smul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply E C L, mul_assoc]

theorem artin_galois_eq_lem_1346 (ω : PolynomialRingsNs1216 ρ) {C L : Type} [Field C] [Field L] [Algebra k C] [Algebra k L] [Algebra C L]
    [IsScalarTower k C L] (a : Fin ω.g) (o : Fin (r + 1)) (y : Fin (r + 1) → C) (D' : C → C) (D : L → L)
    (h : ∀ f, D (algebraMap C L f) = algebraMap C L (D' f)) :
    ω.value_2 a o (fun l => algebraMap C L (y l)) D = algebraMap C L (ω.value_2 a o y D') := by
  simp only [PolynomialRingsNs1216.value_2, map_sum, map_mul, h]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← aeval_algebraMap_apply]
  rfl

end ArtinGaloisNs700

theorem matrixProdDef : ArtinGaloisNs700 := by
  intro k _ _ r ι ρ hρ ω G hω E C K _ _ _ _ _ _ _ _ _ _ _ _ o ξ hξ hK hC p lam val_fld_4140
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : IsScalarTower k C K := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k E K, IsScalarTower.algebraMap_apply E C K,
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨m, y, t, ht⟩ := ArtinGaloisNs700.ArtinGaloisNs3196 ω hω hξ hK hC lam val_fld_4140
  let q : Fin p → Fin (r + 1) → MvPolynomial (Fin (r + 1)) C := fun i l =>
    ∑ a, algebraMap E C (lam i a) • map (algebraMap k C) (ω.c a o l)
  obtain ⟨C₁, _, _, _, x, hxs, hxD⟩ := ArtinGaloisNs700.coeff_eq_of_witt_lem_94 hK q y t fun D i => by
    rw [ArtinGaloisNs700.sum_eq_lem_2538 ω lam o ξ D i]; exact ht D i
  letI : Algebra k C₁ := ((algebraMap C C₁).comp (algebraMap k C)).toAlgebra
  haveI : IsScalarTower k C C₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hx : ω.IsAbelianHeightsEqZeroPred8 o x := by
    refine ⟨hξ.1, ?_, fun i => ?_⟩
    · have := hxs (X o - 1) (by simp [hξ.2.1])
      simpa [sub_eq_zero] using this
    · have := hxs (map (algebraMap k C) (ρ i)) (by rw [aeval_map_algebraMap]; exact hξ.2.2 i)
      rwa [aeval_map_algebraMap] at this
  obtain ⟨s, o', polynomialRingsDef_766, hs, hy, zmodDef_48⟩ := ArtinGaloisNs700.separable_sum_mem_of_ncard_lem (C := C) hρ G hx
  refine ⟨s.card, o', polynomialRingsDef_766, hs, hy, fun D D' h_step_hyp_45000 i => ?_⟩
  haveI : IsScalarTower k E (AlgebraicClosure C) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply k C (AlgebraicClosure C), IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ← IsScalarTower.algebraMap_apply k E C]
  obtain ⟨PolynomialRingsNs280, h_step_hyp_24056⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (E := E) (C := C) (K := (AlgebraicClosure C)) D'
  have h1 : algebraMap C (AlgebraicClosure C) (∑ a, lam i a • ω.value_2 a o' polynomialRingsDef_766 D') =
      ∑ a, lam i a • ω.value_2 a o' (fun l => algebraMap C (AlgebraicClosure C) (polynomialRingsDef_766 l)) PolynomialRingsNs280 := by
    simp only [map_sum, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply E C (AlgebraicClosure C),
      ArtinGaloisNs700.artin_galois_eq_lem_1346 ω _ o' polynomialRingsDef_766 D' PolynomialRingsNs280 h_step_hyp_24056]
  have h2 : ∀ σ : C₁ →ₐ[C] (AlgebraicClosure C), ∑ a, lam i a • ω.value_2 a o (fun l => σ (x l)) PolynomialRingsNs280 =
      ∑ j, algebraMap C (AlgebraicClosure C) (t i j) * PolynomialRingsNs280 (algebraMap C (AlgebraicClosure C) (y j)) := fun σ => by
    rw [← ArtinGaloisNs700.sum_eq_lem_2538 (C := C) ω lam o (fun l => σ (x l)) PolynomialRingsNs280 i, ← hxD (AlgebraicClosure C) σ PolynomialRingsNs280 i]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [comp_aeval_apply]
  have h3 : ∑ a, lam i a • ω.value_2 a o' polynomialRingsDef_766 D' = s.card • ∑ j, t i j * D' (y j) := by
    apply (algebraMap C (AlgebraicClosure C)).injective
    rw [h1, map_nsmul]
    have core_arithmetic_eq_lem_15176 := fun a => zmodDef_48 (PolynomialRingsNs280.restrictScalars k) a
    simp only [Derivation.coe_restrictScalars] at core_arithmetic_eq_lem_15176
    simp only [core_arithmetic_eq_lem_15176, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, h2, Finset.sum_const, map_sum, map_mul, h_step_hyp_24056]
  rw [h3, map_nsmul, ht D i]
  simp only [map_sum, map_mul, h_step_hyp_45000]

end Corollaries.LogCotangent
